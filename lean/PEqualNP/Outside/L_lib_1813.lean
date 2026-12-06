import PEqualNP.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Card

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

namespace PEqualNP.Outside.L_lib_1813

-- =========================================================================
-- SECTION 1: Circuit evaluation, monotonicity, and gate-appending helpers
-- =========================================================================

private def runGates (gs : List Gate) (init : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]) init

private lemma runGates_length (gs : List Gate) (init : List Bool) :
    (runGates gs init).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp [runGates]
  | cons g gs ih =>
    dsimp only [runGates] at ih ⊢
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]; simp; omega

private lemma runGates_append (gs1 gs2 : List Gate) (init : List Bool) :
    runGates (gs1 ++ gs2) init = runGates gs2 (runGates gs1 init) := by
  dsimp only [runGates]; exact List.foldl_append

private lemma runGates_initial_getD (gs : List Gate) (init : List Bool) (k : Nat) (hk : k < init.length) :
    (runGates gs init).getD k false = init.getD k false := by
  induction gs generalizing init with
  | nil => rfl
  | cons g gs ih =>
    dsimp only [runGates] at ih ⊢
    simp only [List.foldl_cons]
    rw [ih (init ++ [_]) (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private lemma wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.size :=
  runGates_length C.gates x

private lemma wires_input_getD (C : Circuit) (x : List Bool) (k : Nat) (hk : k < x.length) :
    (C.wires x).getD k false = x.getD k false :=
  runGates_initial_getD C.gates x k hk

private lemma wires_gate_getD (C : Circuit) (n : Nat) (hB : ReadsBack n C)
    (x : List Bool) (hx : x.length = n) (j : Nat) (hj : j < C.size) :
    (C.wires x).getD (n + j) false =
    (C.gates[j]'hj).op.eval ((C.gates[j]'hj).inputs.map (fun i => (C.wires x).getD i false)) := by
  have hsp : C.gates = C.gates.take j ++ [C.gates[j]'hj] ++ C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    have h2 : C.gates.drop j = C.gates[j]'hj :: C.gates.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [h2] at h1; simpa [List.append_assoc] using h1.symm
  have hcw : C.wires x = runGates (C.gates.drop (j + 1)) (runGates [C.gates[j]'hj] (runGates (C.gates.take j) x)) := by
    change runGates C.gates x = _
    conv_lhs => rw [hsp]
    rw [runGates_append, runGates_append]
  have hlen_pre : (runGates (C.gates.take j) x).length = n + j := by
    dsimp only [Circuit.size] at hj; rw [runGates_length, hx, List.length_take, Nat.min_eq_left (le_of_lt hj)]
  have hstep : runGates [C.gates[j]'hj] (runGates (C.gates.take j) x) =
      runGates (C.gates.take j) x ++
      [(C.gates[j]'hj).op.eval ((C.gates[j]'hj).inputs.map (fun i => (runGates (C.gates.take j) x).getD i false))] := by
    simp [runGates]
  have hpre_i : ∀ i < n + j, (C.wires x).getD i false = (runGates (C.gates.take j) x).getD i false := by
    intro i hi_lt
    rw [hcw, runGates_initial_getD (C.gates.drop (j + 1)) _ i (by rw [hstep]; simp [hlen_pre]; omega),
        hstep, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    rfl
  conv_lhs => rw [hcw]
  rw [runGates_initial_getD (C.gates.drop (j + 1)) _ (n + j) (by rw [hstep]; simp [hlen_pre])]
  rw [hstep]
  have hget : ∀ (L : List Bool) (v : Bool) (idx : Nat), idx = L.length → (L ++ [v]).getD idx false = v :=
    fun L v idx h => by subst h; simp [List.getD_eq_getElem?_getD]
  rw [hget _ _ (n + j) hlen_pre.symm]
  congr 1
  refine List.map_congr_left (fun i hi => ?_)
  have hi_lt : i < n + j := by
    have := hB j hj i
    have hgd : gateAt C j = C.gates[j]'hj := by
      simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rw [hgd] at this; exact this hi
  exact (hpre_i i hi_lt).symm


private lemma wires_monotone (C : Circuit) (n : Nat) (hM : Monotone2 C) (hB : ReadsBack n C)
    (x y : List Bool) (hx : x.length = n) (hy : y.length = n)
    (hle : ∀ i < n, x.getD i false = true → y.getD i false = true) :
    ∀ j < n + C.size, (C.wires x).getD j false = true → (C.wires y).getD j false = true := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj hxt
    by_cases hjn : j < n
    · rw [wires_input_getD C x j (by omega)] at hxt
      rw [wires_input_getD C y j (by omega)]
      exact hle j hjn hxt
    · have hjg : j - n < C.size := by omega
      have hjeq : j = n + (j - n) := by omega
      rw [hjeq] at hxt ⊢
      rw [wires_gate_getD C n hB x hx (j - n) hjg] at hxt
      rw [wires_gate_getD C n hB y hy (j - n) hjg]
      let gate := C.gates[j - n]'hjg
      have hgate_mem : gate ∈ C.gates := List.getElem_mem hjg
      have hMg := hM gate hgate_mem
      have hrb : ∀ idx ∈ gate.inputs, idx < n + (j - n) := by
        intro idx hidx
        have := hB (j - n) hjg idx
        have hgd : gateAt C (j - n) = gate := by
          dsimp only [gateAt, gate]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjg]
        rw [hgd] at this
        exact this hidx
      change gate.op.eval (gate.inputs.map (fun idx => (C.wires x).getD idx false)) = true at hxt
      change gate.op.eval (gate.inputs.map (fun idx => (C.wires y).getD idx false)) = true
      rcases hMg.1 with hop | hop
      · rw [hop] at hxt ⊢
        simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq] at hxt ⊢
        rintro b ⟨idx, hidx, rfl⟩
        have hidx_lt := hrb idx hidx
        exact ih idx (by omega) (by omega) (hxt _ ⟨idx, hidx, rfl⟩)
      · rw [hop] at hxt ⊢
        simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at hxt ⊢
        rcases hxt with ⟨_, ⟨idx, hidx, rfl⟩, htrue⟩
        have hidx_lt := hrb idx hidx
        exact ⟨_, ⟨idx, hidx, rfl⟩, ih idx (by omega) (by omega) htrue⟩

private lemma addOneGate_props (n : Nat) (gs : List Gate) (op : GateOp) (a b : Nat)
    (hop : op = GateOp.and ∨ op = GateOp.or)
    (hM : Monotone2 ⟨gs, 0⟩) (hB : ReadsBack n ⟨gs, 0⟩)
    (ha : a < n + gs.length) (hb : b < n + gs.length) :
    let gs1 := gs ++ [⟨op, [a, b]⟩]
    Monotone2 ⟨gs1, 0⟩ ∧ ReadsBack n ⟨gs1, 0⟩ ∧
    (∀ x : List Bool, x.length = n → ∀ w < n + gs.length,
      (runGates gs1 x).getD w false = (runGates gs x).getD w false) ∧
    (∀ x : List Bool, x.length = n →
      (runGates gs1 x).getD (n + gs.length) false =
        match op with
        | GateOp.and => (runGates gs x).getD a false && (runGates gs x).getD b false
        | _ => (runGates gs x).getD a false || (runGates gs x).getD b false) := by
  let gs1 := gs ++ [⟨op, [a, b]⟩]
  have hM1 : Monotone2 ⟨gs1, 0⟩ := by
    intro g hg; simp only [gs1, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact hM g hg
    · rcases hop with rfl | rfl <;> exact ⟨by simp, by simp⟩
  have hB1 : ReadsBack n ⟨gs1, 0⟩ := by
    intro j hj idx hidx
    have hj' : j < gs.length + 1 := by simpa [gs1] using hj
    by_cases hjlt : j < gs.length
    · have hgd : gateAt ⟨gs1, 0⟩ j = gateAt ⟨gs, 0⟩ j := by
        dsimp only [gateAt, gs1]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt]
      rw [hgd] at hidx; exact hB j hjlt idx hidx
    · have hjeq : j = gs.length := by omega
      subst hjeq
      have hgd : gateAt ⟨gs1, 0⟩ gs.length = ⟨op, [a, b]⟩ := by
        dsimp only [gateAt, gs1]
        simp [List.getD_eq_getElem?_getD]
      rw [hgd] at hidx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hidx
      rcases hidx with rfl | rfl <;> assumption
  refine ⟨hM1, hB1, ?_, ?_⟩
  · intro x hx w hw
    have hstep : runGates gs1 x = runGates gs x ++ [op.eval ([a, b].map (fun idx => (runGates gs x).getD idx false))] := by
      simp [gs1, runGates_append, runGates]
    have hlen : (runGates gs x).length = n + gs.length := by rw [runGates_length, hx]
    rw [hstep]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : w < (runGates gs x).length)]
  · intro x hx
    have hstep : runGates gs1 x = runGates gs x ++ [op.eval ([a, b].map (fun idx => (runGates gs x).getD idx false))] := by
      simp [gs1, runGates_append, runGates]
    have hlen : (runGates gs x).length = n + gs.length := by rw [runGates_length, hx]
    rw [hstep]
    have hget : (runGates gs x ++ [op.eval ([a, b].map (fun idx => (runGates gs x).getD idx false))]).getD (n + gs.length) false =
        op.eval ([a, b].map (fun idx => (runGates gs x).getD idx false)) := by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega)]
      simp [hlen]
    rw [hget]
    rcases hop with rfl | rfl <;> simp [GateOp.eval]

private def addFold (op : GateOp) (n : Nat) : List Gate → Nat → List Nat → List Gate × Nat
  | gs, acc, [] => (gs, acc)
  | gs, acc, w :: ws =>
    let out := n + gs.length
    addFold op n (gs ++ [⟨op, [acc, w]⟩]) out ws

private lemma addFold_ext (op : GateOp) (n : Nat) (gs : List Gate) (acc : Nat) (ws : List Nat) :
    ∃ rest, (addFold op n gs acc ws).1 = gs ++ rest := by
  induction ws generalizing gs acc with
  | nil => exact ⟨[], by simp [addFold]⟩
  | cons w ws ih =>
    rcases ih (gs ++ [⟨op, [acc, w]⟩]) (n + gs.length) with ⟨rest, hrest⟩
    exact ⟨⟨op, [acc, w]⟩ :: rest, by simpa [addFold, List.append_assoc] using hrest⟩

private lemma addFold_props (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (n : Nat)
    (gs : List Gate) (acc : Nat) (ws : List Nat)
    (hM : Monotone2 ⟨gs, 0⟩) (hB : ReadsBack n ⟨gs, 0⟩)
    (hacc : acc < n + gs.length) (hws : ∀ w ∈ ws, w < n + gs.length) :
    let res := addFold op n gs acc ws
    Monotone2 ⟨res.1, 0⟩ ∧ ReadsBack n ⟨res.1, 0⟩ ∧ res.2 < n + res.1.length ∧
    ∀ x : List Bool, x.length = n →
      (runGates res.1 x).getD res.2 false =
        match op with
        | GateOp.and => (runGates gs x).getD acc false && ws.all (fun w => (runGates gs x).getD w false)
        | _ => (runGates gs x).getD acc false || ws.any (fun w => (runGates gs x).getD w false) := by
  induction ws generalizing gs acc with
  | nil =>
    refine ⟨hM, hB, hacc, fun x _ => ?_⟩
    rcases hop with rfl | rfl <;> simp [addFold]
  | cons w ws ih =>
    rcases addOneGate_props n gs op acc w hop hM hB hacc (hws w (List.mem_cons_self ..)) with
      ⟨hM1, hB1, hpres1, hev1⟩
    let gs1 := gs ++ [⟨op, [acc, w]⟩]
    let out1 := n + gs.length
    have hout1_lt : out1 < n + gs1.length := by simp [out1, gs1]
    have hws1 : ∀ u ∈ ws, u < n + gs1.length := fun u hu => by
      have := hws u (List.mem_cons_of_mem w hu); simp [gs1]; omega
    rcases ih gs1 out1 hM1 hB1 hout1_lt hws1 with ⟨hMr, hBr, houtr, hevr⟩
    refine ⟨hMr, hBr, houtr, fun x hx => ?_⟩
    dsimp only [addFold]
    rw [hevr x hx, hev1 x hx]
    rcases hop with rfl | rfl
    · simp only [List.all_cons, Bool.and_assoc]
      congr 1; congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      constructor <;> intro hall u hu
      · rw [← hpres1 x hx u (hws u (List.mem_cons_of_mem w hu))]; exact hall u hu
      · rw [hpres1 x hx u (hws u (List.mem_cons_of_mem w hu))]; exact hall u hu
    · simp only [List.any_cons, Bool.or_assoc]
      congr 1; congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      constructor <;> rintro ⟨u, hu, hval⟩ <;> refine ⟨u, hu, ?_⟩
      · rwa [← hpres1 x hx u (hws u (List.mem_cons_of_mem w hu))]
      · rwa [hpres1 x hx u (hws u (List.mem_cons_of_mem w hu))]

-- =========================================================================
-- SECTION 2: Complete graph definitions and basic boolean identities
-- =========================================================================

private abbrev KSt (n : Nat) := Finset (Fin n)

private def kEdges (n : Nat) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter fun e => e.1 < e.2

private def kBit {n : Nat} (i : Fin n) (x : KSt n) : Bool := decide (i ∈ x)
private def kNeg {n : Nat} (i : Fin n) (x : KSt n) : Bool := !(kBit i x)
private def kSame {n : Nat} (e : Fin n × Fin n) (x : KSt n) : Bool := kBit e.1 x == kBit e.2 x
private def kXor {n : Nat} (e : Fin n × Fin n) (x : KSt n) : Bool := !(kSame e x)
private def kNN {n : Nat} (e : Fin n × Fin n) (x : KSt n) : Bool := kNeg e.1 x && kNeg e.2 x
private def kBN {n : Nat} (e : Fin n × Fin n) (x : KSt n) : Bool := kBit e.1 x && kNeg e.2 x
private def kNB {n : Nat} (e : Fin n × Fin n) (x : KSt n) : Bool := kNeg e.1 x && kBit e.2 x
private def kDiff {n : Nat} (i j : Fin n) (x : KSt n) : Bool := kBit i x && kNeg j x

private def kRaw (n : Nat) : Finset (KSt n → Bool) :=
  ({fun _ => false, fun _ => true} : Finset (KSt n → Bool)) ∪ Finset.univ.image (@kBit n) ∪
    (kEdges n).image (@kSame n) ∪ (kEdges n).image (fun e x => !(kSame e x))

private def kNeed (n : Nat) : Finset (KSt n → Bool) :=
  Finset.univ.image (@kNeg n) ∪ (kEdges n).image (@kNN n) ∪
    (kEdges n).image (@kBN n) ∪ (kEdges n).image (@kNB n)

private lemma bool_nn_eq_neg_left (a b : Bool) : (!a && !b) = (!a && (a == b)) := by
  cases a <;> cases b <;> rfl

private lemma bool_bn_eq_bit_xor (a b : Bool) : (a && !b) = (a && !(a == b)) := by
  cases a <;> cases b <;> rfl

private lemma bool_nb_eq_bit_xor (a b : Bool) : (!a && b) = (b && !(a == b)) := by
  cases a <;> cases b <;> rfl

private lemma monotone_dnf_on_A {n : Nat} (A : Finset (KSt n)) (L : List (KSt n → Bool))
    (h0L : (fun _ => false) ∈ L) (h1L : (fun _ => true) ∈ L)
    (hmono : ∀ f ∈ kNeed n, ∀ x ∈ A, ∀ y ∈ A,
      (∀ g ∈ L, g x = true → g y = true) → f x = true → f y = true) :
    ∃ C : Circuit,
      Monotone2 C ∧ ReadsBack L.length C ∧ C.output < L.length + C.size ∧
      ∀ f ∈ kNeed n, ∃ j < L.length + C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x := by
  classical
  rcases List.mem_iff_getElem.mp h0L with ⟨i0, hi0, h0eq⟩
  rcases List.mem_iff_getElem.mp h1L with ⟨i1, hi1, h1eq⟩
  have hev0 : ∀ gs x, (runGates gs (L.map (fun g => g x))).getD i0 false = false := fun gs x => by
    rw [runGates_initial_getD gs _ i0 (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi0, h0eq]
  have hev1 : ∀ gs x, (runGates gs (L.map (fun g => g x))).getD i1 false = true := fun gs x => by
    rw [runGates_initial_getD gs _ i1 (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, h1eq]
  -- For a single function f ∈ kNeed n, append its DNF over A!
  have hsingle : ∀ (f : KSt n → Bool), f ∈ kNeed n → ∀ (gs : List Gate),
      Monotone2 ⟨gs, 0⟩ → ReadsBack L.length ⟨gs, 0⟩ →
      ∃ (gs' : List Gate) (out : Nat),
        (∃ rest, gs' = gs ++ rest) ∧ Monotone2 ⟨gs', 0⟩ ∧ ReadsBack L.length ⟨gs', 0⟩ ∧
        out < L.length + gs'.length ∧
        ∀ x ∈ A, (runGates gs' (L.map (fun g => g x))).getD out false = f x := by
    intro f hf gs hM hB
    let posA : List (KSt n) := (A.filter (fun a => f a = true)).toList
    -- Build one AND-term for each a ∈ posA!
    have hterms : ∀ (as : List (KSt n)) (gs0 : List Gate),
        Monotone2 ⟨gs0, 0⟩ → ReadsBack L.length ⟨gs0, 0⟩ →
        ∃ (gs1 : List Gate) (ws : List Nat),
          (∃ rest, gs1 = gs0 ++ rest) ∧ Monotone2 ⟨gs1, 0⟩ ∧ ReadsBack L.length ⟨gs1, 0⟩ ∧
          (∀ w ∈ ws, w < L.length + gs1.length) ∧
          ∀ x : KSt n, ws.any (fun w => (runGates gs1 (L.map (fun g => g x))).getD w false) =
            as.any (fun a => (List.finRange L.length).all (fun idx =>
              if (L[idx.val]'idx.isLt) a = true then (L[idx.val]'idx.isLt) x else true)) := by
      intro as
      induction as with
      | nil =>
        intro gs0 hM0 hB0
        exact ⟨gs0, [], ⟨[], by simp⟩, hM0, hB0, fun _ h => by simp at h, fun _ => rfl⟩
      | cons a as ih =>
        intro gs0 hM0 hB0
        let litIdx : List Nat := ((List.finRange L.length).filter (fun idx => (L[idx.val]'idx.isLt) a)).map Fin.val
        have hlit_lt : ∀ w ∈ litIdx, w < L.length + gs0.length := by
          intro w hw; simp only [litIdx, List.mem_map, List.mem_filter] at hw
          rcases hw with ⟨idx, _, rfl⟩; omega
        let r1 := addFold GateOp.and L.length gs0 i1 litIdx
        rcases addFold_ext GateOp.and L.length gs0 i1 litIdx with ⟨rest1, hrest1⟩
        rcases addFold_props GateOp.and (Or.inl rfl) L.length gs0 i1 litIdx hM0 hB0 (by omega) hlit_lt with
          ⟨hM1, hB1, hout1, hev_r1⟩
        rcases ih r1.1 hM1 hB1 with ⟨gs2, ws2, ⟨rest2, hrest2⟩, hM2, hB2, hws2, hev2⟩
        refine ⟨gs2, r1.2 :: ws2, ⟨rest1 ++ rest2, by rw [hrest2, hrest1, List.append_assoc]⟩,
          hM2, hB2, fun w hw => ?_, fun x => ?_⟩
        · simp only [List.mem_cons] at hw
          rcases hw with rfl | hw
          · rw [hrest2, List.length_append]; exact Nat.lt_of_lt_of_le hout1 (Nat.add_le_add_left (Nat.le_add_right _ _) _)
          · exact hws2 w hw
        · simp only [List.any_cons]
          congr 1
          · rw [hrest2, runGates_append, runGates_initial_getD rest2 _ r1.2 (by rw [runGates_length, List.length_map]; exact hout1)]
            rw [hev_r1 _ (by simp), hev1 gs0 x, Bool.true_and]
            apply Bool.eq_iff_iff.mpr
            simp only [litIdx, List.all_map, List.all_eq_true, List.mem_filter, List.mem_finRange, true_and,
              Function.comp_apply]
            constructor
            · intro hall idx
              split_ifs with ha
              · have h1 := hall idx ha
                rw [runGates_initial_getD gs0 _ idx.val (by rw [List.length_map]; exact idx.isLt)] at h1
                simpa [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem idx.isLt] using h1
              · trivial
            · intro hall idx ha
              have h1 := hall idx
              rw [if_pos ha] at h1
              rw [runGates_initial_getD gs0 _ idx.val (by rw [List.length_map]; exact idx.isLt)]
              simpa [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem idx.isLt] using h1
          · exact hev2 x
    rcases hterms posA gs hM hB with ⟨gs1, ws, ⟨rest1, hrest1⟩, hM1, hB1, hws, hev_ws⟩
    let r2 := addFold GateOp.or L.length gs1 i0 ws
    rcases addFold_ext GateOp.or L.length gs1 i0 ws with ⟨rest2, hrest2⟩
    rcases addFold_props GateOp.or (Or.inr rfl) L.length gs1 i0 ws hM1 hB1 (by omega) hws with
      ⟨hM2, hB2, hout2, hev_r2⟩
    refine ⟨r2.1, r2.2, ⟨rest1 ++ rest2, by rw [hrest2, hrest1, List.append_assoc]⟩,
      hM2, hB2, hout2, fun x hxA => ?_⟩
    rw [hev_r2 _ (by simp), hev0 gs1 x, Bool.false_or, hev_ws x]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.all_eq_true, List.mem_finRange, true_and, posA,
      Finset.mem_toList, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨haA, hfa⟩, hall⟩
      refine hmono f hf a haA x hxA (fun g hg hga => ?_) hfa
      rcases List.mem_iff_getElem.mp hg with ⟨idx, hidx, rfl⟩
      have h1 := hall ⟨idx, hidx⟩
      dsimp only at h1
      rw [if_pos hga] at h1
      simpa using h1
    · intro hfx
      refine ⟨x, ⟨hxA, hfx⟩, fun idx => ?_⟩
      split_ifs with h <;> simp [h]
  -- Fold hsingle over all functions in (kNeed n).toList!
  have hfold : ∀ (fs : List (KSt n → Bool)), (∀ f ∈ fs, f ∈ kNeed n) →
      ∃ gs : List Gate, Monotone2 ⟨gs, 0⟩ ∧ ReadsBack L.length ⟨gs, 0⟩ ∧
        ∀ f ∈ fs, ∃ j < L.length + gs.length,
          ∀ x ∈ A, (runGates gs (L.map (fun g => g x))).getD j false = f x := by
    intro fs
    induction fs with
    | nil =>
      intro _
      exact ⟨[], fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩
    | cons f fs ih =>
      intro hfs
      rcases ih (fun g hg => hfs g (List.mem_cons_of_mem f hg)) with ⟨gs, hM, hB, hcov⟩
      rcases hsingle f (hfs f (List.mem_cons_self ..)) gs hM hB with
        ⟨gs', out, ⟨rest, hrest⟩, hM', hB', hout, hevf⟩
      refine ⟨gs', hM', hB', fun g hg => ?_⟩
      simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact ⟨out, hout, hevf⟩
      · rcases hcov g hg with ⟨j, hj, hfj⟩
        refine ⟨j, by rw [hrest, List.length_append]; omega, fun x hxA => ?_⟩
        rw [hrest, runGates_append, runGates_initial_getD rest _ j (by rw [runGates_length, List.length_map]; exact hj)]
        exact hfj x hxA
  rcases hfold (kNeed n).toList (fun f hf => Finset.mem_toList.mp hf) with ⟨gs, hM, hB, hcov⟩
  refine ⟨⟨gs, 0⟩, hM, hB, by simp [Circuit.size]; omega, fun f hf => hcov f (Finset.mem_toList.mpr hf)⟩

private lemma circuit_swap_inputs {n : Nat} (A : Finset (KSt n)) (p : Nat)
    (L1 L2 : List (KSt n → Bool)) (heq : ∀ g, g ∈ L1 ↔ g ∈ L2) :
    (∃ C : Circuit,
      Monotone2 C ∧ ReadsBack L1.length C ∧ C.output < L1.length + C.size ∧ C.size ≤ p ∧
      ∀ f ∈ kNeed n, ∃ j < L1.length + C.size,
        ∀ x ∈ A, (C.wires (L1.map (fun g => g x))).getD j false = f x) →
    (∃ C : Circuit,
      Monotone2 C ∧ ReadsBack L2.length C ∧ C.output < L2.length + C.size ∧ C.size ≤ p ∧
      ∀ f ∈ kNeed n, ∃ j < L2.length + C.size,
        ∀ x ∈ A, (C.wires (L2.map (fun g => g x))).getD j false = f x) := by
  classical
  rintro ⟨C, hM, hB, hout, hsz, hcov⟩
  have hmap_in : ∀ (i : Nat) (hi : i < L1.length), ∃ (j : Nat) (hj : j < L2.length), L2[j]'hj = L1[i]'hi := by
    intro i hi
    have hmem : L1[i]'hi ∈ L2 := (heq _).mp (List.getElem_mem hi)
    rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hjeq⟩
    exact ⟨j, hj, hjeq⟩
  let remap : Nat → Nat := fun w =>
    if hw : w < L1.length then (hmap_in w hw).choose else L2.length + (w - L1.length)
  let gs' : List Gate := C.gates.map (fun g => ⟨g.op, g.inputs.map remap⟩)
  let C' : Circuit := ⟨gs', remap C.output⟩
  have hC'sz : C'.size = C.size := by simp [C', gs', Circuit.size]
  have hremap_lt : ∀ w m, w < L1.length + m → remap w < L2.length + m := by
    intro w m hw; dsimp only [remap]
    split_ifs with h1
    · have := (hmap_in w h1).choose_spec.choose; omega
    · omega
  have hM' : Monotone2 C' := by
    intro g hg; simp only [C', gs', List.mem_map] at hg
    rcases hg with ⟨g0, hg0, rfl⟩
    exact ⟨(hM g0 hg0).1, by simp [(hM g0 hg0).2]⟩
  have hB' : ReadsBack L2.length C' := by
    intro j hj idx hidx
    have hjC : j < C.gates.length := by simpa [C', gs'] using hj
    have hgd' : gateAt C' j = ⟨(C.gates[j]'hjC).op, (C.gates[j]'hjC).inputs.map remap⟩ := by
      dsimp only [gateAt, C', gs']
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjC]
    rw [hgd'] at hidx
    rcases List.mem_map.mp hidx with ⟨w, hw, rfl⟩
    have hgd : gateAt C j = C.gates[j]'hjC := by
      dsimp only [gateAt]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjC]
    have hwlt : w < L1.length + j := by
      have := hB j hjC w; rw [hgd] at this; exact this hw
    exact hremap_lt w j hwlt
  have hev_remap : ∀ (x : KSt n) (w : Nat), w < L1.length + C.size →
      (C'.wires (L2.map (fun g => g x))).getD (remap w) false =
      (C.wires (L1.map (fun g => g x))).getD w false := by
    intro x w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw
      by_cases hw1 : w < L1.length
      · dsimp only [remap]; rw [dif_pos hw1]
        let j := (hmap_in w hw1).choose
        have hj : j < L2.length := (hmap_in w hw1).choose_spec.choose
        have hjeq : L2[j]'hj = L1[w]'hw1 := (hmap_in w hw1).choose_spec.choose_spec
        rw [wires_input_getD C' _ j (by simp; exact hj),
            wires_input_getD C _ w (by simp; exact hw1)]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
          List.getElem?_eq_getElem hw1, Option.map_some, Option.getD_some, hjeq]
      · dsimp only [remap]; rw [dif_neg hw1]
        let j := w - L1.length
        have hjC : j < C.size := by omega
        have hjC' : j < C'.size := by omega
        have hweq : L1.length + j = w := by omega
        rw [wires_gate_getD C' L2.length hB' _ (by simp) j hjC']
        conv_rhs => rw [← hweq, wires_gate_getD C L1.length hB _ (by simp) j hjC]
        have hge' : C'.gates[j]'hjC' = ⟨(C.gates[j]'hjC).op, (C.gates[j]'hjC).inputs.map remap⟩ :=
          List.getElem_map (f := fun g : Gate => (⟨g.op, g.inputs.map remap⟩ : Gate))
        rw [hge']; dsimp only; rw [List.map_map]
        congr 1
        refine List.map_congr_left (fun u hu => ?_)
        have hgd : gateAt C j = C.gates[j]'hjC := by
          dsimp only [gateAt]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjC]
        have hult : u < L1.length + j := by have := hB j hjC u; rw [hgd] at this; exact this hu
        exact ih u (by omega) (by omega)
  refine ⟨C', hM', hB', by rw [hC'sz]; exact hremap_lt C.output C.size hout, by rw [hC'sz]; exact hsz, fun f hf => ?_⟩
  rcases hcov f hf with ⟨j, hj, hfj⟩
  exact ⟨remap j, by rw [hC'sz]; exact hremap_lt j C.size hj, fun x hxA => by rw [hev_remap x j hj, hfj x hxA]⟩


-- =========================================================================
-- SECTION 3: Circuit consequences of keeps A on K_n
-- =========================================================================

private lemma keeps_implies_empty_and_univ {n : Nat} (hn : 2 ≤ n) (A : Finset (KSt n))
    (hkeeps : ∀ (S : KSt n) (p : Nat) (L : List (KSt n → Bool)),
      (∀ g, g ∈ L ↔ g ∈ kRaw n ∪ S.image (@kNeg n)) →
      ((∃ C : Circuit, Monotone2 C ∧ ReadsBack L.length C ∧ C.output < L.length + C.size ∧
        C.size ≤ p ∧ ∀ f ∈ kNeed n, ∃ j < L.length + C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      ((∀ j : Fin 1, ∃ i ∈ S, (fun _ : Fin n => (0 : Fin 1)) i = j) ∧ n + 3 * (kEdges n).card - S.card ≤ p))) :
    (∅ : KSt n) ∈ A ∧ (Finset.univ : KSt n) ∈ A := by
  classical
  by_contra hnot
  let L : List (KSt n → Bool) := (kRaw n).toList
  have hL_mem : ∀ g, g ∈ L ↔ g ∈ kRaw n ∪ (∅ : KSt n).image (@kNeg n) := by
    intro g; simp [L]
  have hf0 : (fun _ : KSt n => false) ∈ L := by
    rw [Finset.mem_toList]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))
  have hf1 : (fun _ : KSt n => true) ∈ L := by
    rw [Finset.mem_toList]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  have hmono : ∀ f ∈ kNeed n, ∀ x ∈ A, ∀ y ∈ A,
      (∀ g ∈ L, g x = true → g y = true) → f x = true → f y = true := by
    intro f _ x hxA y hyA hle hfx
    by_cases hxy : x = y
    · rwa [← hxy]
    · exfalso
      have hsub : x ⊆ y := by
        intro i hi
        have hbi : kBit i ∈ L := by
          rw [Finset.mem_toList]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
        have h1 := hle (kBit i) hbi (by simp [kBit, hi])
        simpa [kBit] using h1
      have hex : ∃ i : Fin n, i ∉ x ∧ i ∈ y := by
        by_contra hall; push Not at hall
        apply hxy; ext i
        constructor
        · exact fun hi => hsub hi
        · intro hiy; by_contra hix; exact (hall i hix) hiy
      rcases hex with ⟨i, hix, hiy⟩
      have hall_x : ∀ j : Fin n, j ∉ x := by
        intro j hjx
        have hji : j ≠ i := fun h => hix (h ▸ hjx)
        have hjy : j ∈ y := hsub hjx
        by_cases hlt : i < j
        · have he : (i, j) ∈ kEdges n := by simp [kEdges, hlt]
          have hgx : kXor (i, j) ∈ L := by
            rw [Finset.mem_toList]
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j), he, rfl⟩)
          have h1 := hle (kXor (i, j)) hgx (by simp [kXor, kSame, kBit, hix, hjx])
          simp [kXor, kSame, kBit, hiy, hjy] at h1
        · have hlt' : j < i := lt_of_le_of_ne (le_of_not_gt hlt) hji
          have he : (j, i) ∈ kEdges n := by simp [kEdges, hlt']
          have hgx : kXor (j, i) ∈ L := by
            rw [Finset.mem_toList]
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, i), he, rfl⟩)
          have h1 := hle (kXor (j, i)) hgx (by simp [kXor, kSame, kBit, hix, hjx])
          simp [kXor, kSame, kBit, hiy, hjy] at h1
      have hall_y : ∀ j : Fin n, j ∈ y := by
        intro j
        by_contra hjy
        have hji : j ≠ i := fun h => hjy (h ▸ hiy)
        have hjx : j ∉ x := hall_x j
        by_cases hlt : i < j
        · have he : (i, j) ∈ kEdges n := by simp [kEdges, hlt]
          have hgs : kSame (i, j) ∈ L := by
            rw [Finset.mem_toList]
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j), he, rfl⟩))
          have h1 := hle (kSame (i, j)) hgs (by simp [kSame, kBit, hix, hjx])
          simp [kSame, kBit, hiy, hjy] at h1
        · have hlt' : j < i := lt_of_le_of_ne (le_of_not_gt hlt) hji
          have he : (j, i) ∈ kEdges n := by simp [kEdges, hlt']
          have hgs : kSame (j, i) ∈ L := by
            rw [Finset.mem_toList]
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, i), he, rfl⟩))
          have h1 := hle (kSame (j, i)) hgs (by simp [kSame, kBit, hix, hjx])
          simp [kSame, kBit, hiy, hjy] at h1
      have hx0 : x = ∅ := Finset.eq_empty_iff_forall_notMem.mpr hall_x
      have hy1 : y = Finset.univ := Finset.eq_univ_iff_forall.mpr hall_y
      exact hnot ⟨hx0 ▸ hxA, hy1 ▸ hyA⟩
  rcases monotone_dnf_on_A A L hf0 hf1 hmono with ⟨C, hM, hB, hout, hcov⟩
  have hbad := (hkeeps ∅ C.size L hL_mem).mp ⟨C, hM, hB, hout, le_refl _, hcov⟩
  rcases hbad.1 0 with ⟨i, hi, _⟩
  exact Finset.notMem_empty i hi

private lemma keeps_implies_kDiff_distinct {n : Nat} (hn : 2 ≤ n) (A : Finset (KSt n))
    (hkeeps : ∀ (S : KSt n) (p : Nat) (L : List (KSt n → Bool)),
      (∀ g, g ∈ L ↔ g ∈ kRaw n ∪ S.image (@kNeg n)) →
      ((∃ C : Circuit, Monotone2 C ∧ ReadsBack L.length C ∧ C.output < L.length + C.size ∧
        C.size ≤ p ∧ ∀ f ∈ kNeed n, ∃ j < L.length + C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      ((∀ j : Fin 1, ∃ i ∈ S, (fun _ : Fin n => (0 : Fin 1)) i = j) ∧ n + 3 * (kEdges n).card - S.card ≤ p))) :
    (∀ i j : Fin n, i ≠ j → ∃ x ∈ A, kDiff i j x = true) ∧
    (∀ i1 j1 i2 j2 : Fin n, i1 ≠ j1 → i2 ≠ j2 → (i1, j1) ≠ (i2, j2) →
      ∃ x ∈ A, kDiff i1 j1 x ≠ kDiff i2 j2 x) := by
  classical
  let S : KSt n := Finset.univ
  let L : List (KSt n → Bool) := (kRaw n ∪ S.image (@kNeg n)).toList
  have hL_mem : ∀ g, g ∈ L ↔ g ∈ kRaw n ∪ S.image (@kNeg n) := fun g => Finset.mem_toList
  have hidx_of : ∀ g : KSt n → Bool, g ∈ kRaw n ∪ S.image (@kNeg n) →
      ∃ i < L.length, ∀ x : KSt n, (L.map (fun f => f x)).getD i false = g x := by
    intro g hg
    rcases List.mem_iff_getElem.mp ((hL_mem g).mpr hg) with ⟨i, hi, hgi⟩
    refine ⟨i, hi, fun x => ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some, hgi]
  have hL_pos : 0 < L.length := by
    rcases hidx_of (fun _ => false) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_insert_self _ _))))) with ⟨i, hi, _⟩
    omega
  -- Index all 3*|E| non-neg need functions by Q := {e // e ∈ kEdges n} × Fin 3
  let Q := (kEdges n) ×ˢ (Finset.univ : Finset (Fin 3))
  let eFn : (Fin n × Fin n) × Fin 3 → (KSt n → Bool) := fun q =>
    match q.2.val with
    | 0 => kNN q.1
    | 1 => kBN q.1
    | _ => kNB q.1
  have heGate : ∀ q ∈ Q, ∃ a b : Nat, a < L.length ∧ b < L.length ∧
      ∀ x : KSt n, ((L.map (fun f => f x)).getD a false && (L.map (fun f => f x)).getD b false) = eFn q x := by
    rintro ⟨e, m⟩ hq
    have he : e ∈ kEdges n := (Finset.mem_product.mp hq).1
    fin_cases m
    · rcases hidx_of (kNeg e.1) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.1, Finset.mem_univ _, rfl⟩)) with ⟨a, ha, hfa⟩
      rcases hidx_of (kSame e) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)))) with ⟨b, hb, hfb⟩
      exact ⟨a, b, ha, hb, fun x => by rw [hfa, hfb]; exact (bool_nn_eq_neg_left _ _).symm⟩
    · rcases hidx_of (kBit e.1) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.1, Finset.mem_univ _, rfl⟩))))) with ⟨a, ha, hfa⟩
      rcases hidx_of (kXor e) (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩))) with ⟨b, hb, hfb⟩
      exact ⟨a, b, ha, hb, fun x => by rw [hfa, hfb]; exact (bool_bn_eq_bit_xor _ _).symm⟩
    · rcases hidx_of (kBit e.2) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.2, Finset.mem_univ _, rfl⟩))))) with ⟨a, ha, hfa⟩
      rcases hidx_of (kXor e) (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩))) with ⟨b, hb, hfb⟩
      exact ⟨a, b, ha, hb, fun x => by rw [hfa, hfb]; exact (bool_nb_eq_bit_xor _ _).symm⟩
  -- Helper: skipping any one q0 ∈ Q contradicts keeps A!
  have hskip_absurd : ∀ (q0 : (Fin n × Fin n) × Fin 3), q0 ∈ Q →
      ((∃ g ∈ kRaw n ∪ S.image (@kNeg n), ∀ x ∈ A, eFn q0 x = g x) ∨
       (∃ q1 ∈ Q, q1 ≠ q0 ∧ ∀ x ∈ A, eFn q0 x = eFn q1 x)) → False := by
    intro q0 hq0 hred
    let remQ : List ((Fin n × Fin n) × Fin 3) := (Q.erase q0).toList
    have hrem_mem : ∀ q, q ∈ remQ ↔ q ∈ Q ∧ q ≠ q0 := by
      intro q; simp [remQ, and_comm]
    have hrem_len : remQ.length = 3 * (kEdges n).card - 1 := by
      rw [Finset.length_toList, Finset.card_erase_of_mem hq0]
      dsimp only [Q]
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      omega
    have hE_pos : 0 < (kEdges n).card := by
      refine Finset.card_pos.mpr ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
      simp only [kEdges, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      omega
    let mkG : ((Fin n × Fin n) × Fin 3) → Gate := fun q =>
      if hq : q ∈ Q then ⟨GateOp.and, [(heGate q hq).choose, (heGate q hq).choose_spec.choose]⟩
      else ⟨GateOp.and, [0, 0]⟩
    let gs : List Gate := remQ.map mkG
    let C : Circuit := ⟨gs, 0⟩
    have hCsz : C.size = 3 * (kEdges n).card - 1 := by simp [C, Circuit.size, gs, hrem_len]
    have hM : Monotone2 C := by
      intro g hg; simp only [C, gs, List.mem_map] at hg
      rcases hg with ⟨q, _, rfl⟩
      dsimp only [mkG]; split_ifs <;> exact ⟨Or.inl rfl, by simp⟩
    have hB : ReadsBack L.length C := by
      intro j hj w hw
      have hj' : j < remQ.length := by simpa [C, gs] using hj
      have hgd : gateAt C j = mkG (remQ[j]'hj') := by
        dsimp only [gateAt, C, gs]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
      rw [hgd] at hw
      have hq : remQ[j]'hj' ∈ Q := ((hrem_mem _).mp (List.getElem_mem hj')).1
      dsimp only [mkG] at hw; rw [dif_pos hq] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact Nat.lt_of_lt_of_le (heGate _ hq).choose_spec.choose_spec.1 (Nat.le_add_right _ _)
      · exact Nat.lt_of_lt_of_le (heGate _ hq).choose_spec.choose_spec.2.1 (Nat.le_add_right _ _)
    have hcov_rem : ∀ q ∈ remQ, ∃ j < L.length + C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = eFn q x := by
      intro q hq_rem
      rcases List.mem_iff_getElem.mp hq_rem with ⟨idx, hidx, hqeq⟩
      have hjC : idx < C.size := by simp [C, Circuit.size, gs]; exact hidx
      have hqQ : q ∈ Q := ((hrem_mem q).mp hq_rem).1
      refine ⟨L.length + idx, by omega, fun x _ => ?_⟩
      rw [wires_gate_getD C L.length hB (L.map (fun g => g x)) (by simp) idx hjC]
      have hge : C.gates[idx]'hjC = mkG q := by
        change (remQ.map mkG)[idx]'(by rw [List.length_map]; exact hidx) = mkG q
        rw [List.getElem_map, hqeq]
      rw [hge]; dsimp only [mkG]; rw [dif_pos hqQ]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
      rw [wires_input_getD C _ _ (by rw [List.length_map]; exact (heGate q hqQ).choose_spec.choose_spec.1),
          wires_input_getD C _ _ (by rw [List.length_map]; exact (heGate q hqQ).choose_spec.choose_spec.2.1),
          (heGate q hqQ).choose_spec.choose_spec.2.2 x]
    have hcov_q : ∀ q ∈ Q, ∃ j < L.length + C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = eFn q x := by
      intro q hqQ
      by_cases hqq0 : q = q0
      · subst hqq0
        rcases hred with ⟨g, hg, hEq⟩ | ⟨q1, hq1Q, hne1, hEq⟩
        · rcases hidx_of g hg with ⟨j, hj, hgj⟩
          refine ⟨j, by omega, fun x hxA => ?_⟩
          rw [wires_input_getD C _ j (by rw [List.length_map]; exact hj), hgj x, hEq x hxA]
        · rcases hcov_rem q1 ((hrem_mem q1).mpr ⟨hq1Q, hne1⟩) with ⟨j, hj, hfj⟩
          exact ⟨j, hj, fun x hxA => (hfj x hxA).trans (hEq x hxA).symm⟩
      · exact hcov_rem q ((hrem_mem q).mpr ⟨hqQ, hqq0⟩)
    have hcov : ∀ f ∈ kNeed n, ∃ j < L.length + C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x := by
      intro f hf
      simp only [kNeed, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
      rcases hf with ((⟨i, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
      · rcases hidx_of (kNeg i) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)) with ⟨j, hj, hfj⟩
        exact ⟨j, by omega, fun x _ => by rw [wires_input_getD C _ j (by rw [List.length_map]; exact hj), hfj x]⟩
      · exact hcov_q (e, ⟨0, by omega⟩) (Finset.mem_product.mpr ⟨he, Finset.mem_univ _⟩)
      · exact hcov_q (e, ⟨1, by omega⟩) (Finset.mem_product.mpr ⟨he, Finset.mem_univ _⟩)
      · exact hcov_q (e, ⟨2, by omega⟩) (Finset.mem_product.mpr ⟨he, Finset.mem_univ _⟩)
    have hbad := (hkeeps S (3 * (kEdges n).card - 1) L hL_mem).mp
      ⟨C, hM, hB, by dsimp [C]; omega, le_of_eq hCsz, hcov⟩
    have hScard : S.card = n := by simp [S]
    rw [hScard] at hbad; omega
  -- Map every ordered pair (i, j) with i ≠ j to a unique q ∈ Q with eFn q = kDiff i j
  let pairQ : Fin n → Fin n → (Fin n × Fin n) × Fin 3 := fun i j =>
    if i < j then ((i, j), ⟨1, by omega⟩) else ((j, i), ⟨2, by omega⟩)
  have hpairQ_mem : ∀ i j : Fin n, i ≠ j → pairQ i j ∈ Q := by
    intro i j hij
    dsimp only [pairQ]
    split_ifs with hlt
    · exact Finset.mem_product.mpr ⟨by simp [kEdges, hlt], Finset.mem_univ _⟩
    · have hlt' : j < i := lt_of_le_of_ne (le_of_not_gt hlt) hij.symm
      exact Finset.mem_product.mpr ⟨by simp [kEdges, hlt'], Finset.mem_univ _⟩
  have hpairQ_eq : ∀ i j : Fin n, eFn (pairQ i j) = kDiff i j := by
    intro i j
    dsimp only [pairQ]
    split_ifs <;> funext x <;> simp [eFn, kBN, kNB, kDiff, Bool.and_comm]
  have hpairQ_inj : ∀ i1 j1 i2 j2 : Fin n, i1 ≠ j1 → i2 ≠ j2 →
      pairQ i1 j1 = pairQ i2 j2 → (i1, j1) = (i2, j2) := by
    intro i1 j1 i2 j2 h1 h2 hEq
    dsimp only [pairQ] at hEq
    split_ifs at hEq with c1 c2 c2
    · simp only [Prod.mk.injEq] at hEq; exact Prod.ext hEq.1.1 hEq.1.2
    · have := congrArg (fun p : (Fin n × Fin n) × Fin 3 => p.2.val) hEq; simp at this
    · have := congrArg (fun p : (Fin n × Fin n) × Fin 3 => p.2.val) hEq; simp at this
    · simp only [Prod.mk.injEq] at hEq; exact Prod.ext hEq.1.2 hEq.1.1
  constructor
  · intro i j hij
    by_contra hall; push Not at hall
    have hfalse : ∀ x ∈ A, eFn (pairQ i j) x = (fun _ : KSt n => false) x := by
      intro x hxA; rw [hpairQ_eq]; exact Bool.eq_false_iff.mpr (hall x hxA)
    have hf0_in : (fun _ : KSt n => false) ∈ kRaw n ∪ S.image (@kNeg n) :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))))
    exact hskip_absurd (pairQ i j) (hpairQ_mem i j hij) (Or.inl ⟨_, hf0_in, hfalse⟩)
  · intro i1 j1 i2 j2 h1 h2 hne
    by_contra hall; push Not at hall
    have hqne : pairQ i2 j2 ≠ pairQ i1 j1 := fun h => hne (hpairQ_inj i1 j1 i2 j2 h1 h2 h.symm)
    have heq : ∀ x ∈ A, eFn (pairQ i1 j1) x = eFn (pairQ i2 j2) x := by
      intro x hxA; rw [hpairQ_eq, hpairQ_eq]; exact hall x hxA
    exact hskip_absurd (pairQ i1 j1) (hpairQ_mem i1 j1 h1) (Or.inr ⟨pairQ i2 j2, hpairQ_mem i2 j2 h2, hqne, heq⟩)

-- =========================================================================
-- SECTION 4: Complement-pairing + coordinate splitting + Cauchy-Schwarz!
-- =========================================================================

private lemma nat_cauchy_schwarz {α : Type} [Fintype α] (f : α → Nat) :
    (∑ x : α, f x) ^ 2 ≤ Fintype.card α * ∑ x : α, (f x) ^ 2 := by
  have h : (0 : ℤ) ≤ ∑ x : α, ∑ y : α, ((f x : ℤ) - (f y : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexp : ∑ x : α, ∑ y : α, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
      2 * (Fintype.card α : ℤ) * (∑ x : α, (f x : ℤ) ^ 2) - 2 * (∑ x : α, (f x : ℤ)) ^ 2 := by
    have h1 : ∀ x y : α, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
        (f x : ℤ) ^ 2 + (f y : ℤ) ^ 2 - 2 * ((f x : ℤ) * (f y : ℤ)) := fun x y => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have h2 : (∑ x : α, (f x : ℤ)) ^ 2 ≤ (Fintype.card α : ℤ) * ∑ x : α, (f x : ℤ) ^ 2 := by linarith
  exact_mod_cast h2

private lemma clique_splitting_main {n : Nat} (hn : 2 ≤ n) (A U : Finset (KSt n))
    (hU : ∀ x, x ∈ U ↔ x ∈ A ∧ xᶜ ∉ A)
    (hkeeps_raw : ∀ (S : KSt n) (p : Nat) (L : List (KSt n → Bool)),
      (∀ g, g ∈ L ↔ g ∈ kRaw n ∨ ∃ v ∈ S, kNeg v = g) →
      ((∃ C : Circuit, Monotone2 C ∧ ReadsBack L.length C ∧ C.output < L.length + C.size ∧
        C.size ≤ p ∧ ∀ f ∈ kNeed n, ∃ j < L.length + C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      ((∀ j : Fin 1, ∃ i ∈ S, (fun _ : Fin n => (0 : Fin 1)) i = j) ∧ n + 3 * (kEdges n).card - S.card ≤ p))) :
    (∀ a b : Nat, 2 * (a + b) + 2 = A.card + U.card → n ^ 2 ≤ 2 ^ a * (n + 3 ^ b - 1)) ∧
    (n = 16 → 14 ≤ A.card + U.card) ∧ (n = 32 → 18 ≤ A.card + U.card) := by
  classical
  let u := U.card
  have hu_eq : U = A.filter (fun x => xᶜ ∉ A) := by
    ext x; rw [hU, Finset.mem_filter]
  have hkeeps : ∀ (S : KSt n) (p : Nat) (L : List (KSt n → Bool)),
      (∀ g, g ∈ L ↔ g ∈ kRaw n ∪ S.image (@kNeg n)) →
      ((∃ C : Circuit, Monotone2 C ∧ ReadsBack L.length C ∧ C.output < L.length + C.size ∧
        C.size ≤ p ∧ ∀ f ∈ kNeed n, ∃ j < L.length + C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      ((∀ j : Fin 1, ∃ i ∈ S, (fun _ : Fin n => (0 : Fin 1)) i = j) ∧ n + 3 * (kEdges n).card - S.card ≤ p)) := by
    intro S p L hL
    apply hkeeps_raw S p L
    intro g; rw [hL, Finset.mem_union, Finset.mem_image]
  rcases keeps_implies_empty_and_univ hn A hkeeps with ⟨hempty_A, huniv_A⟩
  rcases keeps_implies_kDiff_distinct hn A hkeeps with ⟨hdiff_nz, hdiff_ne⟩
  -- Complement closure A' = A ∪ A.image compl
  let A' : Finset (KSt n) := A ∪ A.image compl
  have hA_sub_A' : A ⊆ A' := Finset.subset_union_left
  have hA'_compl : ∀ x, x ∈ A' ↔ xᶜ ∈ A' := by
    intro x
    simp only [A', Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (hx | ⟨y, hy, rfl⟩)
      · right; exact ⟨x, hx, rfl⟩
      · left; rwa [compl_compl]
    · rintro (hx | ⟨y, hy, hyx⟩)
      · right; exact ⟨xᶜ, hx, compl_compl x⟩
      · left; have h1 := congrArg compl hyx; rw [compl_compl, compl_compl] at h1; rwa [← h1]
  have hA'_card : A'.card = A.card + u := by
    have hun : A' = A ∪ (A.image compl \ A) := by
      ext x; simp only [A', Finset.mem_union, Finset.mem_sdiff]; tauto
    have hdisj : Disjoint A (A.image compl \ A) := Finset.disjoint_sdiff
    rw [hun, Finset.card_union_of_disjoint hdisj]
    congr 1
    dsimp only [u]; rw [hu_eq]
    symm
    refine Finset.card_bij (fun x _ => xᶜ) (fun x hx => ?_) (fun x1 _ x2 _ h => by simpa using congrArg compl h) (fun y hy => ?_)
    · simp only [Finset.mem_filter] at hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨x, hx.1, rfl⟩, hx.2⟩
    · simp only [Finset.mem_sdiff, Finset.mem_image] at hy
      rcases hy.1 with ⟨x, hxA, rfl⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨hxA, hy.2⟩, rfl⟩
  let B' : Finset (KSt n) := A' \ {∅, Finset.univ}
  have hempty_ne_univ : (∅ : KSt n) ≠ Finset.univ := by
    intro hEq
    have h0 : (⟨0, by omega⟩ : Fin n) ∈ (∅ : KSt n) := hEq ▸ Finset.mem_univ _
    exact Finset.notMem_empty _ h0
  have hB'_card : B'.card + 2 = A.card + u := by
    have hsub : ({∅, Finset.univ} : Finset (KSt n)) ⊆ A' := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl; exact hA_sub_A' hempty_A; exact hA_sub_A' huniv_A
    have hp2 : ({∅, Finset.univ} : Finset (KSt n)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hempty_ne_univ]), Finset.card_singleton]
    have hs := Finset.card_sdiff_add_card_eq_card hsub
    rw [hp2, hA'_card] at hs; exact hs
  let v0 : Fin n := ⟨0, by omega⟩
  let P : Finset (KSt n) := B'.filter (fun x => v0 ∈ x)
  have hP_card : 2 * P.card = B'.card := by
    have hdisj : Disjoint P (B' \ P) := Finset.disjoint_sdiff
    have hun : P ∪ (B' \ P) = B' := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hbij : P.card = (B' \ P).card := by
      refine Finset.card_bij (fun x _ => xᶜ) (fun x hx => ?_) (fun x1 _ x2 _ h => by simpa using congrArg compl h) (fun y hy => ?_)
      · simp only [P, Finset.mem_filter] at hx
        simp only [Finset.mem_sdiff, P, Finset.mem_filter, not_and]
        have hxB := hx.1
        simp only [B', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hxB
        refine ⟨Finset.mem_sdiff.mpr ⟨(hA'_compl x).mp hxB.1, ?_⟩, fun _ hv => (Finset.mem_compl.mp hv) hx.2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hxB.2.2 (by simpa using congrArg compl h), fun h => hxB.2.1 (by simpa using congrArg compl h)⟩
      · simp only [Finset.mem_sdiff, P, Finset.mem_filter, not_and] at hy
        have hyB := hy.1
        have hv0n : v0 ∉ y := hy.2 hyB
        simp only [B', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hyB
        refine ⟨yᶜ, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(hA'_compl y).mp hyB.1, ?_⟩, Finset.mem_compl.mpr hv0n⟩, compl_compl y⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hyB.2.2 (by simpa using congrArg compl h), fun h => hyB.2.1 (by simpa using congrArg compl h)⟩
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hun, ← hbij] at hsum; omega
  have hmain_bound : ∀ a b : Nat, 2 * (a + b) + 2 = A.card + u → n ^ 2 ≤ 2 ^ a * (n + 3 ^ b - 1) := by
    intro a b hab
    have hPab : P.card = a + b := by omega
    rcases Finset.exists_subset_card_eq (by omega : a ≤ P.card) with ⟨Pa, hPa_sub, hPa_card⟩
    let Pb : Finset (KSt n) := P \ Pa
    have hPb_card : Pb.card = b := by
      have hs := Finset.card_sdiff_add_card_eq_card hPa_sub
      dsimp only [Pb]; omega
    -- Map vertices to their a-bit profile on Pa
    let pi : Fin n → ({x : KSt n // x ∈ Pa} → Bool) := fun i x => kBit i x.1
    let C : ({x : KSt n // x ∈ Pa} → Bool) → Finset (Fin n) := fun w => Finset.univ.filter (fun i => pi i = w)
    have hsum_C : (∑ w : {x : KSt n // x ∈ Pa} → Bool, (C w).card) = n := by
      have h1 := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin n)))
        (t := (Finset.univ : Finset ({x : KSt n // x ∈ Pa} → Bool))) (g := pi)
      simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    -- Intra-bucket ordered distinct pairs
    let Intra : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ pi p.1 = pi p.2)
    have hIntra_eq : Intra.card = ∑ w : {x : KSt n // x ∈ Pa} → Bool, (C w).card * ((C w).card - 1) := by
      have hbi : Intra = Finset.univ.biUnion (fun w : {x : KSt n // x ∈ Pa} → Bool =>
          ((C w) ×ˢ (C w)).filter (fun p => p.1 ≠ p.2)) := by
        ext ⟨i, j⟩
        simp only [Intra, C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_product]
        constructor
        · rintro ⟨hij, hpi⟩; exact ⟨pi i, ⟨rfl, hpi.symm⟩, hij⟩
        · rintro ⟨w, ⟨h1, h2⟩, hij⟩; exact ⟨hij, h1.trans h2.symm⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun w _ => ?_
        have hdiag : ((C w) ×ˢ (C w)).filter (fun p => p.1 ≠ p.2) = ((C w) ×ˢ (C w)) \ (C w).diag := by
          ext ⟨i, j⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_diag]
          constructor
          · rintro ⟨⟨hi, hj⟩, hne⟩; exact ⟨⟨hi, hj⟩, fun h => hne h.2⟩
          · rintro ⟨⟨hi, hj⟩, hnd⟩; exact ⟨⟨hi, hj⟩, fun heq => hnd ⟨hi, heq⟩⟩
        rw [hdiag]
        have hsub : (C w).diag ⊆ (C w) ×ˢ (C w) := fun ⟨i, j⟩ h => by
          simp only [Finset.mem_diag] at h
          exact Finset.mem_product.mpr ⟨h.1, h.2 ▸ h.1⟩
        have hcs := Finset.card_sdiff_add_card_eq_card hsub
        have hdiag_card : (C w).diag.card = (C w).card := by
          symm
          refine Finset.card_bij (fun i _ => (i, i))
            (fun i hi => Finset.mem_diag.mpr ⟨hi, rfl⟩)
            (fun _ _ _ _ h => (Prod.mk.inj h).1)
            (fun p hp => by rcases Finset.mem_diag.mp hp with ⟨h1, h2⟩; exact ⟨p.1, h1, Prod.ext rfl h2⟩)
        rw [Finset.card_product, hdiag_card] at hcs
        have hmul : (C w).card * (C w).card = (C w).card * ((C w).card - 1) + (C w).card := by
          cases (C w).card with
          | zero => simp
          | succ m => simp [Nat.mul_succ]
        omega
      · intro w1 _ w2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro ⟨i, j⟩ h1 h2
        simp only [C, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.1.1.symm.trans h2.1.1)
    -- Every z ∈ A lies in {∅, univ}, or x / xᶜ for some x ∈ Pa, or x / xᶜ for some x ∈ Pb!
    have hA_decomp : ∀ z ∈ A, z = ∅ ∨ z = Finset.univ ∨
        (∃ x ∈ Pa, z = x ∨ z = xᶜ) ∨ (∃ x ∈ Pb, z = x ∨ z = xᶜ) := by
      intro z hzA
      by_cases hz0 : z = ∅
      · exact Or.inl hz0
      · by_cases hz1 : z = Finset.univ
        · exact Or.inr (Or.inl hz1)
        · have hzB' : z ∈ B' := Finset.mem_sdiff.mpr ⟨hA_sub_A' hzA, by simp [hz0, hz1]⟩
          by_cases hv0 : v0 ∈ z
          · have hzP : z ∈ P := Finset.mem_filter.mpr ⟨hzB', hv0⟩
            by_cases hzPa : z ∈ Pa
            · exact Or.inr (Or.inr (Or.inl ⟨z, hzPa, Or.inl rfl⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨z, Finset.mem_sdiff.mpr ⟨hzP, hzPa⟩, Or.inl rfl⟩))
          · have hzcB' : zᶜ ∈ B' := by
              refine Finset.mem_sdiff.mpr ⟨(hA'_compl z).mp (hA_sub_A' hzA), ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hz1 (by simpa using congrArg compl h), fun h => hz0 (by simpa using congrArg compl h)⟩
            have hzcP : zᶜ ∈ P := Finset.mem_filter.mpr ⟨hzcB', Finset.mem_compl.mpr hv0⟩
            by_cases hzcPa : zᶜ ∈ Pa
            · exact Or.inr (Or.inr (Or.inl ⟨zᶜ, hzcPa, Or.inr (compl_compl z).symm⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨zᶜ, Finset.mem_sdiff.mpr ⟨hzcP, hzcPa⟩, Or.inr (compl_compl z).symm⟩))
    -- Ternary profile Φ on Pb
    let Phi : Fin n × Fin n → ({x : KSt n // x ∈ Pb} → Fin 3) := fun p x =>
      if p.1 ∈ x.1 ∧ p.2 ∉ x.1 then ⟨1, by omega⟩
      else if p.1 ∉ x.1 ∧ p.2 ∈ x.1 then ⟨2, by omega⟩
      else ⟨0, by omega⟩
    let zero3 : {x : KSt n // x ∈ Pb} → Fin 3 := fun _ => ⟨0, by omega⟩
    have hPhi_eq_kDiff : ∀ (p q : Fin n × Fin n) (x : {x : KSt n // x ∈ Pb}),
        Phi p x = Phi q x → kDiff p.1 p.2 x.1 = kDiff q.1 q.2 x.1 ∧ kDiff p.1 p.2 x.1ᶜ = kDiff q.1 q.2 x.1ᶜ := by
      intro ⟨i1, j1⟩ ⟨i2, j2⟩ x hEq
      dsimp only [Phi] at hEq
      dsimp only [kDiff, kBit, kNeg]
      by_cases a1 : i1 ∈ x.1 <;> by_cases b1 : j1 ∈ x.1 <;>
      by_cases a2 : i2 ∈ x.1 <;> by_cases b2 : j2 ∈ x.1 <;>
        simp [a1, b1, a2, b2, Finset.mem_compl] at hEq ⊢
    have hPhi_zero_kDiff : ∀ (p : Fin n × Fin n) (x : {x : KSt n // x ∈ Pb}),
        Phi p x = ⟨0, by omega⟩ → kDiff p.1 p.2 x.1 = false ∧ kDiff p.1 p.2 x.1ᶜ = false := by
      intro ⟨i1, j1⟩ x hEq
      dsimp only [Phi] at hEq
      dsimp only [kDiff, kBit, kNeg]
      by_cases a1 : i1 ∈ x.1 <;> by_cases b1 : j1 ∈ x.1 <;>
        simp [a1, b1, Finset.mem_compl] at hEq ⊢
    have hkDiff_Pa_false : ∀ (p : Fin n × Fin n), pi p.1 = pi p.2 → ∀ x ∈ Pa,
        kDiff p.1 p.2 x = false ∧ kDiff p.1 p.2 xᶜ = false := by
      intro ⟨i, j⟩ hpi x hxPa
      have hbit : kBit i x = kBit j x := congrFun hpi ⟨x, hxPa⟩
      have hiff : i ∈ x ↔ j ∈ x := by simpa [kBit] using hbit
      dsimp only [kDiff, kBit, kNeg]
      by_cases hi : i ∈ x
      · have hj : j ∈ x := hiff.mp hi
        simp [hi, hj, Finset.mem_compl]
      · have hj : j ∉ x := fun h => hi (hiff.mpr h)
        simp [hi, hj, Finset.mem_compl]
    have hPhi_ne_zero : ∀ p ∈ Intra, Phi p ≠ zero3 := by
      intro ⟨i, j⟩ hp h0
      simp only [Intra, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hdiff_nz i j hp.1 with ⟨z, hzA, htrue⟩
      rcases hA_decomp z hzA with hz | hz | ⟨x, hxPa, hz | hz⟩ | ⟨x, hxPb, hz | hz⟩
      · rw [hz] at htrue; simp [kDiff, kBit, kNeg] at htrue
      · rw [hz] at htrue; simp [kDiff, kBit, kNeg] at htrue
      · rw [hz, (hkDiff_Pa_false (i, j) hp.2 x hxPa).1] at htrue; exact Bool.false_ne_true htrue
      · rw [hz, (hkDiff_Pa_false (i, j) hp.2 x hxPa).2] at htrue; exact Bool.false_ne_true htrue
      · rw [hz, (hPhi_zero_kDiff (i, j) ⟨x, hxPb⟩ (congrFun h0 ⟨x, hxPb⟩)).1] at htrue; exact Bool.false_ne_true htrue
      · rw [hz, (hPhi_zero_kDiff (i, j) ⟨x, hxPb⟩ (congrFun h0 ⟨x, hxPb⟩)).2] at htrue; exact Bool.false_ne_true htrue
    have hPhi_inj : Set.InjOn Phi Intra := by
      intro ⟨i1, j1⟩ hp1 ⟨i2, j2⟩ hp2 hEq
      simp only [Finset.mem_coe, Intra, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      by_contra hne
      rcases hdiff_ne i1 j1 i2 j2 hp1.1 hp2.1 hne with ⟨z, hzA, hdiff⟩
      rcases hA_decomp z hzA with hz | hz | ⟨x, hxPa, hz | hz⟩ | ⟨x, hxPb, hz | hz⟩
      · rw [hz] at hdiff; simp [kDiff, kBit, kNeg] at hdiff
      · rw [hz] at hdiff; simp [kDiff, kBit, kNeg] at hdiff
      · rw [hz, (hkDiff_Pa_false (i1, j1) hp1.2 x hxPa).1, (hkDiff_Pa_false (i2, j2) hp2.2 x hxPa).1] at hdiff; exact hdiff rfl
      · rw [hz, (hkDiff_Pa_false (i1, j1) hp1.2 x hxPa).2, (hkDiff_Pa_false (i2, j2) hp2.2 x hxPa).2] at hdiff; exact hdiff rfl
      · rw [hz] at hdiff; exact hdiff (hPhi_eq_kDiff (i1, j1) (i2, j2) ⟨x, hxPb⟩ (congrFun hEq ⟨x, hxPb⟩)).1
      · rw [hz] at hdiff; exact hdiff (hPhi_eq_kDiff (i1, j1) (i2, j2) ⟨x, hxPb⟩ (congrFun hEq ⟨x, hxPb⟩)).2
    have hIntra_le : Intra.card ≤ 3 ^ b - 1 := by
      have hsub : Intra.image Phi ⊆ Finset.univ.erase zero3 := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
        exact Finset.mem_erase.mpr ⟨hPhi_ne_zero p hp, Finset.mem_univ _⟩
      have h1 : Intra.card = (Intra.image Phi).card := (Finset.card_image_of_injOn hPhi_inj).symm
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_coe, hPb_card] at h2
      omega
    -- Cauchy-Schwarz!
    have hCS := nat_cauchy_schwarz (fun w : {x : KSt n // x ∈ Pa} → Bool => (C w).card)
    rw [hsum_C, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hPa_card] at hCS
    have hsq_sum : (∑ w : {x : KSt n // x ∈ Pa} → Bool, (C w).card ^ 2) = n + Intra.card := by
      have h1 : (∑ w : {x : KSt n // x ∈ Pa} → Bool, (C w).card ^ 2) =
          (∑ w : {x : KSt n // x ∈ Pa} → Bool, (C w).card) + Intra.card := by
        rw [hIntra_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        cases (C w).card with
        | zero => simp
        | succ m => simp [sq, Nat.mul_succ]; omega
      rw [hsum_C] at h1
      exact h1
    rw [hsq_sum] at hCS
    have h3pos : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by omega)
    have hle_rhs : n + Intra.card ≤ n + 3 ^ b - 1 := by omega
    exact le_trans hCS (Nat.mul_le_mul_left (2 ^ a) hle_rhs)
  refine ⟨hmain_bound, ?_, ?_⟩
  · intro hn16
    subst hn16
    by_contra hlt
    have hPle : P.card ≤ 5 := by omega
    interval_cases hP : P.card
    · have h := hmain_bound 0 0 (by omega); norm_num at h
    · have h := hmain_bound 1 0 (by omega); norm_num at h
    · have h := hmain_bound 2 0 (by omega); norm_num at h
    · have h := hmain_bound 3 0 (by omega); norm_num at h
    · have h := hmain_bound 2 2 (by omega); norm_num at h
    · have h := hmain_bound 3 2 (by omega); norm_num at h
  · intro hn32
    subst hn32
    by_contra hlt
    have hPle : P.card ≤ 7 := by omega
    interval_cases hP : P.card
    · have h := hmain_bound 0 0 (by omega); norm_num at h
    · have h := hmain_bound 1 0 (by omega); norm_num at h
    · have h := hmain_bound 2 0 (by omega); norm_num at h
    · have h := hmain_bound 3 0 (by omega); norm_num at h
    · have h := hmain_bound 4 0 (by omega); norm_num at h
    · have h := hmain_bound 3 2 (by omega); norm_num at h
    · have h := hmain_bound 3 3 (by omega); norm_num at h
    · have h := hmain_bound 4 3 (by omega); norm_num at h

end PEqualNP.Outside.L_lib_1813

theorem PEqualNP.Outside.L_lib_1813 :
    ∀ (n : Nat), 2 ≤ n →
      let E := (Finset.univ : Finset (Fin n × Fin n)).filter fun e => e.1 < e.2
      let color : Fin n → Fin 1 := fun _ => 0
      letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
      let W := Finset (Fin n)
      let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
      let neg := fun (i : Fin n) (x : W) => !(bit i x)
      let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
      let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
        E.image same ∪ E.image (fun e x => !(same e x))
      let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
        E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
      let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
        let L := (raw ∪ S.image neg).toList
        (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
          C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
            ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
        (∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p
      ∀ A : Finset W, keeps A →
        let u := (A.filter (fun x => xᶜ ∉ A)).card
        (∀ a b : Nat, 2*(a+b)+2 = A.card+u → n^2 ≤ 2^a*(n+3^b-1)) ∧
        (n=16 → 14 ≤ A.card+u) ∧ (n=32 → 18 ≤ A.card+u) := by
  intro n hn E color
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  intro W bit neg same raw need keeps A hAkeeps u
  have hconv_E : E = PEqualNP.Outside.L_lib_1813.kEdges n := by
    ext e; simp only [E, PEqualNP.Outside.L_lib_1813.kEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  have hconv_bit : bit = @PEqualNP.Outside.L_lib_1813.kBit n := by
    funext i x; dsimp only [bit, PEqualNP.Outside.L_lib_1813.kBit]; congr 1
  have hconv_neg : neg = @PEqualNP.Outside.L_lib_1813.kNeg n := by
    funext i x; dsimp only [neg, PEqualNP.Outside.L_lib_1813.kNeg]; rw [hconv_bit]
  have hconv_same : same = @PEqualNP.Outside.L_lib_1813.kSame n := by
    funext e x
    dsimp only [same, PEqualNP.Outside.L_lib_1813.kSame]
    rw [hconv_bit]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
  have hconv_raw : raw = PEqualNP.Outside.L_lib_1813.kRaw n := by
    ext f
    simp only [raw, PEqualNP.Outside.L_lib_1813.kRaw, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, hconv_E, hconv_bit, hconv_same]
    rfl
  have hconv_need : need = PEqualNP.Outside.L_lib_1813.kNeed n := by
    ext f
    simp only [need, PEqualNP.Outside.L_lib_1813.kNeed, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, hconv_E, hconv_bit, hconv_neg]
    rfl
  have hL_iff : ∀ (S : W) (g : W → Bool),
      g ∈ (raw ∪ S.image neg).toList ↔
      g ∈ PEqualNP.Outside.L_lib_1813.kRaw n ∨ ∃ v ∈ S, PEqualNP.Outside.L_lib_1813.kNeg v = g := by
    intro S g
    rw [Finset.mem_toList]
    simp only [Finset.mem_union, Finset.mem_image, hconv_raw, hconv_neg]
  have hAk : ∀ (S : PEqualNP.Outside.L_lib_1813.KSt n) (p : Nat) (L : List (PEqualNP.Outside.L_lib_1813.KSt n → Bool)),
      (∀ g, g ∈ L ↔ g ∈ PEqualNP.Outside.L_lib_1813.kRaw n ∨ ∃ v ∈ S, PEqualNP.Outside.L_lib_1813.kNeg v = g) →
      ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length + C.size ∧ C.size ≤ p ∧
        ∀ f ∈ PEqualNP.Outside.L_lib_1813.kNeed n, ∃ j < L.length + C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      ((∀ j : Fin 1, ∃ i ∈ S, (fun _ : Fin n => (0 : Fin 1)) i = j) ∧
        n + 3 * (PEqualNP.Outside.L_lib_1813.kEdges n).card - S.card ≤ p)) := by
    intro S p L hL
    let L0 := (raw ∪ S.image neg).toList
    have h0 := hAkeeps S p
    dsimp only [color] at h0
    rw [hconv_need, hconv_E] at h0
    constructor
    · intro hC
      exact h0.mp (PEqualNP.Outside.L_lib_1813.circuit_swap_inputs A p L L0
        (fun g => (hL g).trans (hL_iff S g).symm) hC)
    · intro hR
      exact PEqualNP.Outside.L_lib_1813.circuit_swap_inputs A p L0 L
        (fun g => (hL_iff S g).trans (hL g).symm) (h0.mpr hR)
  exact PEqualNP.Outside.L_lib_1813.clique_splitting_main hn A (A.filter (fun x => xᶜ ∉ A))
    (fun x => by
      simp only [Finset.mem_filter]
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun h => h2 ?_⟩
      · convert h using 1; ext v; simp only [Finset.mem_compl]
      · convert h using 1; ext v; simp only [Finset.mem_compl]) hAk
