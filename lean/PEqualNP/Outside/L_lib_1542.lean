import PEqualNP.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Card

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

namespace PEqualNP.Outside.L_lib_1542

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
-- SECTION 2: P_4 definitions and Fin k × Fin 13 indexing
-- =========================================================================

private abbrev Vtx (k : Nat) := Fin (4 * k)
private abbrev St (k : Nat) := Finset (Vtx k)

private def pEdges (k : Nat) : Finset (Vtx k × Vtx k) :=
  Finset.univ.filter (fun e => e.1.val / 4 = e.2.val / 4 ∧ e.2.val = e.1.val + 1)

private def pBit {k : Nat} (v : Vtx k) (x : St k) : Bool := decide (v ∈ x)
private def pNeg {k : Nat} (v : Vtx k) (x : St k) : Bool := !(pBit v x)
private def pSame {k : Nat} (e : Vtx k × Vtx k) (x : St k) : Bool := pBit e.1 x == pBit e.2 x
private def pXor {k : Nat} (e : Vtx k × Vtx k) (x : St k) : Bool := !(pSame e x)
private def pNN {k : Nat} (e : Vtx k × Vtx k) (x : St k) : Bool := pNeg e.1 x && pNeg e.2 x
private def pBN {k : Nat} (e : Vtx k × Vtx k) (x : St k) : Bool := pBit e.1 x && pNeg e.2 x
private def pNB {k : Nat} (e : Vtx k × Vtx k) (x : St k) : Bool := pNeg e.1 x && pBit e.2 x

private def pRaw (k : Nat) : Finset (St k → Bool) :=
  {fun _ => false, fun _ => true} ∪ Finset.univ.image (@pBit k) ∪
  (pEdges k).image (@pSame k) ∪ (pEdges k).image (@pXor k)

private def pNeed (k : Nat) : Finset (St k → Bool) :=
  Finset.univ.image (@pNeg k) ∪ (pEdges k).image (@pNN k) ∪
  (pEdges k).image (@pBN k) ∪ (pEdges k).image (@pNB k)

private def mkV {k : Nat} (h : Fin k) (r : Fin 4) : Vtx k :=
  ⟨4 * h.val + r.val, by omega⟩

private def mkE {k : Nat} (h : Fin k) (r : Fin 3) : Vtx k × Vtx k :=
  (⟨4 * h.val + r.val, by omega⟩, ⟨4 * h.val + r.val + 1, by omega⟩)

private lemma mkE_mem_pEdges {k : Nat} (h : Fin k) (r : Fin 3) : mkE h r ∈ pEdges k := by
  simp only [pEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  change (4 * h.val + r.val) / 4 = (4 * h.val + r.val + 1) / 4 ∧ 4 * h.val + r.val + 1 = 4 * h.val + r.val + 1
  have hr := r.isLt
  omega

private lemma mem_pEdges_exists {k : Nat} {e : Vtx k × Vtx k} (he : e ∈ pEdges k) :
    ∃ (h : Fin k) (r : Fin 3), e = mkE h r := by
  simp only [pEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  refine ⟨⟨e.1.val / 4, by omega⟩, ⟨e.1.val % 4, by omega⟩, ?_⟩
  exact Prod.ext (Fin.ext (by dsimp [mkE]; omega)) (Fin.ext (by dsimp [mkE]; omega))

private def needFn {k : Nat} (p : Fin k × Fin 13) : St k → Bool :=
  match p.2.val with
  | 0 => pNeg (mkV p.1 ⟨0, by omega⟩)
  | 1 => pNeg (mkV p.1 ⟨1, by omega⟩)
  | 2 => pNeg (mkV p.1 ⟨2, by omega⟩)
  | 3 => pNeg (mkV p.1 ⟨3, by omega⟩)
  | 4 => pNN (mkE p.1 ⟨0, by omega⟩)
  | 5 => pNN (mkE p.1 ⟨1, by omega⟩)
  | 6 => pNN (mkE p.1 ⟨2, by omega⟩)
  | 7 => pBN (mkE p.1 ⟨0, by omega⟩)
  | 8 => pBN (mkE p.1 ⟨1, by omega⟩)
  | 9 => pBN (mkE p.1 ⟨2, by omega⟩)
  | 10 => pNB (mkE p.1 ⟨0, by omega⟩)
  | 11 => pNB (mkE p.1 ⟨1, by omega⟩)
  | _ => pNB (mkE p.1 ⟨2, by omega⟩)

private lemma needFn_mem {k : Nat} (p : Fin k × Fin 13) : needFn p ∈ pNeed k := by
  rcases p with ⟨h, m⟩
  fin_cases m <;> simp only [needFn, pNeed, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  · left; left; left; exact ⟨mkV h ⟨0, by omega⟩, rfl⟩
  · left; left; left; exact ⟨mkV h ⟨1, by omega⟩, rfl⟩
  · left; left; left; exact ⟨mkV h ⟨2, by omega⟩, rfl⟩
  · left; left; left; exact ⟨mkV h ⟨3, by omega⟩, rfl⟩
  · left; left; right; exact ⟨mkE h ⟨0, by omega⟩, mkE_mem_pEdges _ _, rfl⟩
  · left; left; right; exact ⟨mkE h ⟨1, by omega⟩, mkE_mem_pEdges _ _, rfl⟩
  · left; left; right; exact ⟨mkE h ⟨2, by omega⟩, mkE_mem_pEdges _ _, rfl⟩
  · left; right; exact ⟨mkE h ⟨0, by omega⟩, mkE_mem_pEdges _ _, rfl⟩
  · left; right; exact ⟨mkE h ⟨1, by omega⟩, mkE_mem_pEdges _ _, rfl⟩
  · left; right; exact ⟨mkE h ⟨2, by omega⟩, mkE_mem_pEdges _ _, rfl⟩
  · right; exact ⟨mkE h ⟨0, by omega⟩, mkE_mem_pEdges _ _, rfl⟩
  · right; exact ⟨mkE h ⟨1, by omega⟩, mkE_mem_pEdges _ _, rfl⟩
  · right; exact ⟨mkE h ⟨2, by omega⟩, mkE_mem_pEdges _ _, rfl⟩

private lemma pNeed_mem_exists {k : Nat} {f : St k → Bool} (hf : f ∈ pNeed k) :
    ∃ p : Fin k × Fin 13, needFn p = f := by
  simp only [pNeed, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
  rcases hf with ((⟨v, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
  · have hlt : v.val / 4 < k := by omega
    have hmod : v.val % 4 < 4 := by omega
    let h : Fin k := ⟨v.val / 4, hlt⟩
    have hm4 : v.val % 4 = 0 ∨ v.val % 4 = 1 ∨ v.val % 4 = 2 ∨ v.val % 4 = 3 := by omega
    rcases hm4 with hm | hm | hm | hm
    · exact ⟨(h, ⟨0, by decide⟩), by have hv : mkV h ⟨0, by decide⟩ = v := Fin.ext (by dsimp [mkV, h]; omega); change pNeg (mkV h ⟨0, by decide⟩) = pNeg v; rw [hv]⟩
    · exact ⟨(h, ⟨1, by decide⟩), by have hv : mkV h ⟨1, by decide⟩ = v := Fin.ext (by dsimp [mkV, h]; omega); change pNeg (mkV h ⟨1, by decide⟩) = pNeg v; rw [hv]⟩
    · exact ⟨(h, ⟨2, by decide⟩), by have hv : mkV h ⟨2, by decide⟩ = v := Fin.ext (by dsimp [mkV, h]; omega); change pNeg (mkV h ⟨2, by decide⟩) = pNeg v; rw [hv]⟩
    · exact ⟨(h, ⟨3, by decide⟩), by have hv : mkV h ⟨3, by decide⟩ = v := Fin.ext (by dsimp [mkV, h]; omega); change pNeg (mkV h ⟨3, by decide⟩) = pNeg v; rw [hv]⟩
  · rcases mem_pEdges_exists he with ⟨h, r, rfl⟩
    fin_cases r
    · exact ⟨(h, ⟨4, by omega⟩), rfl⟩
    · exact ⟨(h, ⟨5, by omega⟩), rfl⟩
    · exact ⟨(h, ⟨6, by omega⟩), rfl⟩
  · rcases mem_pEdges_exists he with ⟨h, r, rfl⟩
    fin_cases r
    · exact ⟨(h, ⟨7, by omega⟩), rfl⟩
    · exact ⟨(h, ⟨8, by omega⟩), rfl⟩
    · exact ⟨(h, ⟨9, by omega⟩), rfl⟩
  · rcases mem_pEdges_exists he with ⟨h, r, rfl⟩
    fin_cases r
    · exact ⟨(h, ⟨10, by omega⟩), rfl⟩
    · exact ⟨(h, ⟨11, by omega⟩), rfl⟩
    · exact ⟨(h, ⟨12, by omega⟩), rfl⟩

private lemma pNeg_eq_needFn {k : Nat} (v : Vtx k) :
    pNeg v = needFn (⟨v.val / 4, by omega⟩, ⟨v.val % 4, by omega⟩) := by
  have hm4 : v.val % 4 = 0 ∨ v.val % 4 = 1 ∨ v.val % 4 = 2 ∨ v.val % 4 = 3 := by omega
  rcases hm4 with hm | hm | hm | hm
  · dsimp only [needFn]; rw [hm]; congr 1; exact Fin.ext (by dsimp [mkV]; omega)
  · dsimp only [needFn]; rw [hm]; congr 1; exact Fin.ext (by dsimp [mkV]; omega)
  · dsimp only [needFn]; rw [hm]; congr 1; exact Fin.ext (by dsimp [mkV]; omega)
  · dsimp only [needFn]; rw [hm]; congr 1; exact Fin.ext (by dsimp [mkV]; omega)

-- =========================================================================
-- SECTION 3: Exact (13*k - S.card)-gate monotone circuit builder
-- =========================================================================

private lemma bool_nn_eq_neg_left (a b : Bool) : (!a && !b) = (!a && (a == b)) := by
  cases a <;> cases b <;> rfl

private lemma bool_nn_eq_neg_right (a b : Bool) : (!a && !b) = (!b && (a == b)) := by
  cases a <;> cases b <;> rfl

private lemma bool_bn_eq_bit_xor (a b : Bool) : (a && !b) = (a && !(a == b)) := by
  cases a <;> cases b <;> rfl

private lemma bool_nb_eq_bit_xor (a b : Bool) : (!a && b) = (b && !(a == b)) := by
  cases a <;> cases b <;> rfl

private lemma bool_neg_right_eq (a b : Bool) : (!b) = ((!a && !b) || (a && !b)) := by
  cases a <;> cases b <;> rfl

private lemma bool_neg_left_eq (a b : Bool) : (!a) = ((!a && !b) || (!a && b)) := by
  cases a <;> cases b <;> rfl

private lemma build_exact_circuit {k : Nat} (S : St k) (L : List (St k → Bool))
    (hL_mem : ∀ g, g ∈ L ↔ g ∈ pRaw k ∪ S.image (@pNeg k))
    (hseed : ∀ h : Fin k, ∃ v ∈ S, v.val / 4 = h.val) :
    ∃ C : Circuit,
      Monotone2 C ∧ ReadsBack L.length C ∧ C.output < L.length + C.size ∧
      C.size = 13 * k - S.card ∧
      ∀ f ∈ pNeed k, ∃ j < L.length + C.size,
        ∀ x : St k, (C.wires (L.map (fun g => g x))).getD j false = f x := by
  classical
  have hidx_of : ∀ g : St k → Bool, g ∈ pRaw k ∪ S.image (@pNeg k) →
      ∃ i < L.length, ∀ x : St k, (L.map (fun f => f x)).getD i false = g x := by
    intro g hg
    have hgL : g ∈ L := (hL_mem g).mpr hg
    rcases List.mem_iff_getElem.mp hgL with ⟨i, hi, hgi⟩
    refine ⟨i, hi, fun x => ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some, hgi]
  have hbit_w : ∀ v : Vtx k, ∃ i < L.length, ∀ x, (L.map (fun f => f x)).getD i false = pBit v x :=
    fun v => hidx_of (pBit v) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)))))
  have hsame_w : ∀ e ∈ pEdges k, ∃ i < L.length, ∀ x, (L.map (fun f => f x)).getD i false = pSame e x :=
    fun e he => hidx_of (pSame e) (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩))))
  have hxor_w : ∀ e ∈ pEdges k, ∃ i < L.length, ∀ x, (L.map (fun f => f x)).getD i false = pXor e x :=
    fun e he => hidx_of (pXor e) (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)))
  have hneg_w : ∀ v ∈ S, ∃ i < L.length, ∀ x, (L.map (fun f => f x)).getD i false = pNeg v x :=
    fun v hv => hidx_of (pNeg v) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩))
  have hL_pos : 0 < L.length := by
    rcases hidx_of (fun _ => false) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (by simp))))) with ⟨i, hi, _⟩
    omega
  -- Helper: given an intermediate circuit `gs` computing everything up to `gs`, append 1 gate and preserve all prior wires!
  have hadd : ∀ (gs : List Gate) (op : GateOp) (a b : Nat) (fa fb : St k → Bool),
      (op = GateOp.and ∨ op = GateOp.or) →
      Monotone2 ⟨gs, 0⟩ → ReadsBack L.length ⟨gs, 0⟩ →
      a < L.length + gs.length → b < L.length + gs.length →
      (∀ x, (runGates gs (L.map (fun f => f x))).getD a false = fa x) →
      (∀ x, (runGates gs (L.map (fun f => f x))).getD b false = fb x) →
      ∃ gs' : List Gate, gs'.length = gs.length + 1 ∧
        Monotone2 ⟨gs', 0⟩ ∧ ReadsBack L.length ⟨gs', 0⟩ ∧
        (∀ x w, w < L.length + gs.length →
          (runGates gs' (L.map (fun f => f x))).getD w false =
          (runGates gs (L.map (fun f => f x))).getD w false) ∧
        (∀ x, (runGates gs' (L.map (fun f => f x))).getD (L.length + gs.length) false =
          match op with
          | GateOp.and => fa x && fb x
          | _ => fa x || fb x) := by
    intro gs op a b fa fb hop hM hB ha hb hfa hfb
    rcases addOneGate_props L.length gs op a b hop hM hB ha hb with ⟨hM1, hB1, hpres1, hev1⟩
    refine ⟨gs ++ [⟨op, [a, b]⟩], by simp, hM1, hB1, fun x w hw => hpres1 _ (by simp) w hw, fun x => ?_⟩
    rcases hop with rfl | rfl <;> rw [hev1 _ (by simp), hfa x, hfb x]
  -- Helper: append one path h's gates (exact count = 13 - |S ∩ P_h|)!
  have hpath : ∀ (h : Fin k) (gs : List Gate),
      Monotone2 ⟨gs, 0⟩ → ReadsBack L.length ⟨gs, 0⟩ →
      ∃ gs' : List Gate,
        gs'.length = gs.length + (13 - (S.filter (fun v => v.val / 4 = h.val)).card) ∧
        Monotone2 ⟨gs', 0⟩ ∧ ReadsBack L.length ⟨gs', 0⟩ ∧
        (∀ x w, w < L.length + gs.length →
          (runGates gs' (L.map (fun f => f x))).getD w false =
          (runGates gs (L.map (fun f => f x))).getD w false) ∧
        (∀ m : Fin 13, ∃ j < L.length + gs'.length,
          ∀ x, (runGates gs' (L.map (fun f => f x))).getD j false = needFn (h, m) x) := by
    intro h gs hM hB
    let v0 := mkV h ⟨0, by omega⟩; let v1 := mkV h ⟨1, by omega⟩
    let v2 := mkV h ⟨2, by omega⟩; let v3 := mkV h ⟨3, by omega⟩
    let e0 := mkE h ⟨0, by omega⟩; let e1 := mkE h ⟨1, by omega⟩; let e2 := mkE h ⟨2, by omega⟩
    -- Helper: lift an input wire into any valid gs!
    have hlift : ∀ (gs0 : List Gate) (i : Nat) (f : St k → Bool),
        i < L.length → (∀ x, (L.map (fun g => g x)).getD i false = f x) →
        i < L.length + gs0.length ∧ ∀ x, (runGates gs0 (L.map (fun g => g x))).getD i false = f x := by
      intro gs0 i f hi hf
      refine ⟨by omega, fun x => ?_⟩
      rw [runGates_initial_getD gs0 _ i (by simp; omega), hf x]
    -- Step 1: append the 6 gates bn0, nb0, bn1, nb1, bn2, nb2!
    rcases hbit_w v0 with ⟨ib0, hib0, hfb0⟩; rcases hbit_w v1 with ⟨ib1, hib1, hfb1⟩
    rcases hbit_w v2 with ⟨ib2, hib2, hfb2⟩; rcases hbit_w v3 with ⟨ib3, hib3, hfb3⟩
    rcases hxor_w e0 (mkE_mem_pEdges h ⟨0, by omega⟩) with ⟨ix0, hix0, hfx0⟩
    rcases hxor_w e1 (mkE_mem_pEdges h ⟨1, by omega⟩) with ⟨ix1, hix1, hfx1⟩
    rcases hxor_w e2 (mkE_mem_pEdges h ⟨2, by omega⟩) with ⟨ix2, hix2, hfx2⟩
    rcases hsame_w e0 (mkE_mem_pEdges h ⟨0, by omega⟩) with ⟨is0, his0, hfs0⟩
    rcases hsame_w e1 (mkE_mem_pEdges h ⟨1, by omega⟩) with ⟨is1, his1, hfs1⟩
    rcases hsame_w e2 (mkE_mem_pEdges h ⟨2, by omega⟩) with ⟨is2, his2, hfs2⟩
    -- Append 6 edge bn/nb gates cleanly!
    rcases hadd gs GateOp.and ib0 ix0 (pBit v0) (pXor e0) (Or.inl rfl) hM hB
      (hlift gs ib0 _ hib0 hfb0).1 (hlift gs ix0 _ hix0 hfx0).1
      (hlift gs ib0 _ hib0 hfb0).2 (hlift gs ix0 _ hix0 hfx0).2 with ⟨g1, hg1l, hM1, hB1, hp1, he1⟩
    let wBN0 := L.length + gs.length
    have heBN0 : ∀ x, (runGates g1 (L.map (fun f => f x))).getD wBN0 false = pBN e0 x := fun x => by
      have := he1 x; dsimp only at this; rw [this]; exact (bool_bn_eq_bit_xor _ _).symm
    rcases hadd g1 GateOp.and ib1 ix0 (pBit v1) (pXor e0) (Or.inl rfl) hM1 hB1
      (hlift g1 ib1 _ hib1 hfb1).1 (hlift g1 ix0 _ hix0 hfx0).1
      (hlift g1 ib1 _ hib1 hfb1).2 (hlift g1 ix0 _ hix0 hfx0).2 with ⟨g2, hg2l, hM2, hB2, hp2, he2⟩
    let wNB0 := L.length + g1.length
    have heNB0 : ∀ x, (runGates g2 (L.map (fun f => f x))).getD wNB0 false = pNB e0 x := fun x => by
      have := he2 x; dsimp only at this; rw [this]; exact (bool_nb_eq_bit_xor _ _).symm
    rcases hadd g2 GateOp.and ib1 ix1 (pBit v1) (pXor e1) (Or.inl rfl) hM2 hB2
      (hlift g2 ib1 _ hib1 hfb1).1 (hlift g2 ix1 _ hix1 hfx1).1
      (hlift g2 ib1 _ hib1 hfb1).2 (hlift g2 ix1 _ hix1 hfx1).2 with ⟨g3, hg3l, hM3, hB3, hp3, he3⟩
    let wBN1 := L.length + g2.length
    have heBN1 : ∀ x, (runGates g3 (L.map (fun f => f x))).getD wBN1 false = pBN e1 x := fun x => by
      have := he3 x; dsimp only at this; rw [this]; exact (bool_bn_eq_bit_xor _ _).symm
    rcases hadd g3 GateOp.and ib2 ix1 (pBit v2) (pXor e1) (Or.inl rfl) hM3 hB3
      (hlift g3 ib2 _ hib2 hfb2).1 (hlift g3 ix1 _ hix1 hfx1).1
      (hlift g3 ib2 _ hib2 hfb2).2 (hlift g3 ix1 _ hix1 hfx1).2 with ⟨g4, hg4l, hM4, hB4, hp4, he4⟩
    let wNB1 := L.length + g3.length
    have heNB1 : ∀ x, (runGates g4 (L.map (fun f => f x))).getD wNB1 false = pNB e1 x := fun x => by
      have := he4 x; dsimp only at this; rw [this]; exact (bool_nb_eq_bit_xor _ _).symm
    rcases hadd g4 GateOp.and ib2 ix2 (pBit v2) (pXor e2) (Or.inl rfl) hM4 hB4
      (hlift g4 ib2 _ hib2 hfb2).1 (hlift g4 ix2 _ hix2 hfx2).1
      (hlift g4 ib2 _ hib2 hfb2).2 (hlift g4 ix2 _ hix2 hfx2).2 with ⟨g5, hg5l, hM5, hB5, hp5, he5⟩
    let wBN2 := L.length + g4.length
    have heBN2 : ∀ x, (runGates g5 (L.map (fun f => f x))).getD wBN2 false = pBN e2 x := fun x => by
      have := he5 x; dsimp only at this; rw [this]; exact (bool_bn_eq_bit_xor _ _).symm
    rcases hadd g5 GateOp.and ib3 ix2 (pBit v3) (pXor e2) (Or.inl rfl) hM5 hB5
      (hlift g5 ib3 _ hib3 hfb3).1 (hlift g5 ix2 _ hix2 hfx2).1
      (hlift g5 ib3 _ hib3 hfb3).2 (hlift g5 ix2 _ hix2 hfx2).2 with ⟨g6, hg6l, hM6, hB6, hp6, he6⟩
    let wNB2 := L.length + g5.length
    have heNB2 : ∀ x, (runGates g6 (L.map (fun f => f x))).getD wNB2 false = pNB e2 x := fun x => by
      have := he6 x; dsimp only at this; rw [this]; exact (bool_nb_eq_bit_xor _ _).symm
    -- Preserve prior wires from gs..g5 into g6!
    have hpres_g6 : ∀ x w, w < L.length + gs.length →
        (runGates g6 (L.map (fun f => f x))).getD w false =
        (runGates gs (L.map (fun f => f x))).getD w false := fun x w hw => by
      rw [hp6 x w (by omega), hp5 x w (by omega), hp4 x w (by omega),
          hp3 x w (by omega), hp2 x w (by omega), hp1 x w hw]
    have hwBN0_g6 : wBN0 < L.length + g6.length ∧ ∀ x, (runGates g6 (L.map (fun f => f x))).getD wBN0 false = pBN e0 x :=
      ⟨by omega, fun x => by rw [hp6 x wBN0 (by omega), hp5 x wBN0 (by omega), hp4 x wBN0 (by omega), hp3 x wBN0 (by omega), hp2 x wBN0 (by omega), heBN0]⟩
    have hwNB0_g6 : wNB0 < L.length + g6.length ∧ ∀ x, (runGates g6 (L.map (fun f => f x))).getD wNB0 false = pNB e0 x :=
      ⟨by omega, fun x => by rw [hp6 x wNB0 (by omega), hp5 x wNB0 (by omega), hp4 x wNB0 (by omega), hp3 x wNB0 (by omega), heNB0]⟩
    have hwBN1_g6 : wBN1 < L.length + g6.length ∧ ∀ x, (runGates g6 (L.map (fun f => f x))).getD wBN1 false = pBN e1 x :=
      ⟨by omega, fun x => by rw [hp6 x wBN1 (by omega), hp5 x wBN1 (by omega), hp4 x wBN1 (by omega), heBN1]⟩
    have hwNB1_g6 : wNB1 < L.length + g6.length ∧ ∀ x, (runGates g6 (L.map (fun f => f x))).getD wNB1 false = pNB e1 x :=
      ⟨by omega, fun x => by rw [hp6 x wNB1 (by omega), hp5 x wNB1 (by omega), heNB1]⟩
    have hwBN2_g6 : wBN2 < L.length + g6.length ∧ ∀ x, (runGates g6 (L.map (fun f => f x))).getD wBN2 false = pBN e2 x :=
      ⟨by omega, fun x => by rw [hp6 x wBN2 (by omega), heBN2]⟩
    have hwNB2_g6 : wNB2 < L.length + g6.length ∧ ∀ x, (runGates g6 (L.map (fun f => f x))).getD wNB2 false = pNB e2 x :=
      ⟨by omega, heNB2⟩
    -- Generic edge propagation helpers: stepFwd (u -> w) and stepBwd (w -> u)!
    have hstepFwd : ∀ (ga : List Gate) (e : Vtx k × Vtx k) (wNegU wSame wBN : Nat),
        Monotone2 ⟨ga, 0⟩ → ReadsBack L.length ⟨ga, 0⟩ →
        wNegU < L.length + ga.length → wSame < L.length + ga.length → wBN < L.length + ga.length →
        (∀ x, (runGates ga (L.map (fun f => f x))).getD wNegU false = pNeg e.1 x) →
        (∀ x, (runGates ga (L.map (fun f => f x))).getD wSame false = pSame e x) →
        (∀ x, (runGates ga (L.map (fun f => f x))).getD wBN false = pBN e x) →
        ∃ (gb : List Gate) (wNN wNegW : Nat),
          gb.length = ga.length + (1 + if e.2 ∈ S then 0 else 1) ∧
          Monotone2 ⟨gb, 0⟩ ∧ ReadsBack L.length ⟨gb, 0⟩ ∧
          (∀ x w, w < L.length + ga.length →
            (runGates gb (L.map (fun f => f x))).getD w false =
            (runGates ga (L.map (fun f => f x))).getD w false) ∧
          wNN < L.length + gb.length ∧ (∀ x, (runGates gb (L.map (fun f => f x))).getD wNN false = pNN e x) ∧
          wNegW < L.length + gb.length ∧ (∀ x, (runGates gb (L.map (fun f => f x))).getD wNegW false = pNeg e.2 x) := by
      intro ga e wNegU wSame wBN hMa hBa hU hSm hBn hfeU hfeSm hfeBn
      rcases hadd ga GateOp.and wNegU wSame (pNeg e.1) (pSame e) (Or.inl rfl) hMa hBa hU hSm hfeU hfeSm with
        ⟨g1', hg1'l, hM1', hB1', hp1', he1'⟩
      let wNN := L.length + ga.length
      have heNN : ∀ x, (runGates g1' (L.map (fun f => f x))).getD wNN false = pNN e x := fun x => by
        have := he1' x; dsimp only at this; rw [this]; exact (bool_nn_eq_neg_left _ _).symm
      by_cases hwS : e.2 ∈ S
      · rcases hneg_w e.2 hwS with ⟨iw, hiw, hfw⟩
        refine ⟨g1', wNN, iw, by simp [hg1'l, hwS], hM1', hB1', hp1', by omega, heNN,
          (hlift g1' iw _ hiw hfw).1, (hlift g1' iw _ hiw hfw).2⟩
      · have hBn' : wBN < L.length + g1'.length := by omega
        have hfeBn' : ∀ x, (runGates g1' (L.map (fun f => f x))).getD wBN false = pBN e x := fun x => by
          rw [hp1' x wBN hBn, hfeBn x]
        rcases hadd g1' GateOp.or wNN wBN (pNN e) (pBN e) (Or.inr rfl) hM1' hB1' (by omega) hBn' heNN hfeBn' with
          ⟨g2', hg2'l, hM2', hB2', hp2', he2'⟩
        let wNegW := L.length + g1'.length
        have heNegW : ∀ x, (runGates g2' (L.map (fun f => f x))).getD wNegW false = pNeg e.2 x := fun x => by
          have := he2' x; dsimp only at this; rw [this]; exact (bool_neg_right_eq _ _).symm
        refine ⟨g2', wNN, wNegW, by simp [hg2'l, hg1'l, hwS], hM2', hB2',
          fun x w hw => by rw [hp2' x w (by omega), hp1' x w hw],
          by omega, fun x => by rw [hp2' x wNN (by omega), heNN x],
          by omega, heNegW⟩
    have hstepBwd : ∀ (ga : List Gate) (e : Vtx k × Vtx k) (wNegW wSame wNB : Nat),
        Monotone2 ⟨ga, 0⟩ → ReadsBack L.length ⟨ga, 0⟩ →
        wNegW < L.length + ga.length → wSame < L.length + ga.length → wNB < L.length + ga.length →
        (∀ x, (runGates ga (L.map (fun f => f x))).getD wNegW false = pNeg e.2 x) →
        (∀ x, (runGates ga (L.map (fun f => f x))).getD wSame false = pSame e x) →
        (∀ x, (runGates ga (L.map (fun f => f x))).getD wNB false = pNB e x) →
        ∃ (gb : List Gate) (wNN wNegU : Nat),
          gb.length = ga.length + (1 + if e.1 ∈ S then 0 else 1) ∧
          Monotone2 ⟨gb, 0⟩ ∧ ReadsBack L.length ⟨gb, 0⟩ ∧
          (∀ x w, w < L.length + ga.length →
            (runGates gb (L.map (fun f => f x))).getD w false =
            (runGates ga (L.map (fun f => f x))).getD w false) ∧
          wNN < L.length + gb.length ∧ (∀ x, (runGates gb (L.map (fun f => f x))).getD wNN false = pNN e x) ∧
          wNegU < L.length + gb.length ∧ (∀ x, (runGates gb (L.map (fun f => f x))).getD wNegU false = pNeg e.1 x) := by
      intro ga e wNegW wSame wNB hMa hBa hW hSm hNb hfeW hfeSm hfeNb
      rcases hadd ga GateOp.and wNegW wSame (pNeg e.2) (pSame e) (Or.inl rfl) hMa hBa hW hSm hfeW hfeSm with
        ⟨g1', hg1'l, hM1', hB1', hp1', he1'⟩
      let wNN := L.length + ga.length
      have heNN : ∀ x, (runGates g1' (L.map (fun f => f x))).getD wNN false = pNN e x := fun x => by
        have := he1' x; dsimp only at this; rw [this]; exact (bool_nn_eq_neg_right _ _).symm
      by_cases huS : e.1 ∈ S
      · rcases hneg_w e.1 huS with ⟨iu, hiu, hfu⟩
        refine ⟨g1', wNN, iu, by simp [hg1'l, huS], hM1', hB1', hp1', by omega, heNN,
          (hlift g1' iu _ hiu hfu).1, (hlift g1' iu _ hiu hfu).2⟩
      · have hNb' : wNB < L.length + g1'.length := by omega
        have hfeNb' : ∀ x, (runGates g1' (L.map (fun f => f x))).getD wNB false = pNB e x := fun x => by
          rw [hp1' x wNB hNb, hfeNb x]
        rcases hadd g1' GateOp.or wNN wNB (pNN e) (pNB e) (Or.inr rfl) hM1' hB1' (by omega) hNb' heNN hfeNb' with
          ⟨g2', hg2'l, hM2', hB2', hp2', he2'⟩
        let wNegU := L.length + g1'.length
        have heNegU : ∀ x, (runGates g2' (L.map (fun f => f x))).getD wNegU false = pNeg e.1 x := fun x => by
          have := he2' x; dsimp only at this; rw [this]; exact (bool_neg_left_eq _ _).symm
        refine ⟨g2', wNN, wNegU, by simp [hg2'l, hg1'l, huS], hM2', hB2',
          fun x w hw => by rw [hp2' x w (by omega), hp1' x w hw],
          by omega, fun x => by rw [hp2' x wNN (by omega), heNN x],
          by omega, heNegU⟩
    -- Compute |(S.filter (v/4 = h))| explicitly as sum of indicators of v0, v1, v2, v3 ∈ S!
    have hcard_Ph : (S.filter (fun v => v.val / 4 = h.val)).card =
        (if v0 ∈ S then 1 else 0) + (if v1 ∈ S then 1 else 0) +
        (if v2 ∈ S then 1 else 0) + (if v3 ∈ S then 1 else 0) := by
      have hset : S.filter (fun v => v.val / 4 = h.val) = ({v0, v1, v2, v3} : Finset (Vtx k)).filter (fun v => v ∈ S) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, v0, v1, v2, v3, mkV]
        constructor
        · rintro ⟨hvS, hdiv⟩
          refine ⟨?_, hvS⟩
          have hmod : v.val % 4 = 0 ∨ v.val % 4 = 1 ∨ v.val % 4 = 2 ∨ v.val % 4 = 3 := by omega
          rcases hmod with hm | hm | hm | hm
          · left; exact Fin.ext (by dsimp only; omega)
          · right; left; exact Fin.ext (by dsimp only; omega)
          · right; right; left; exact Fin.ext (by dsimp only; omega)
          · right; right; right; exact Fin.ext (by dsimp only; omega)
        · rintro ⟨(rfl | rfl | rfl | rfl), hvS⟩ <;> exact ⟨hvS, by dsimp only; omega⟩
      rw [hset]
      have h01 : v0 ≠ v1 := by intro he; have := congrArg Fin.val he; dsimp [v0, v1, mkV] at this; omega
      have h02 : v0 ≠ v2 := by intro he; have := congrArg Fin.val he; dsimp [v0, v2, mkV] at this; omega
      have h03 : v0 ≠ v3 := by intro he; have := congrArg Fin.val he; dsimp [v0, v3, mkV] at this; omega
      have h12 : v1 ≠ v2 := by intro he; have := congrArg Fin.val he; dsimp [v1, v2, mkV] at this; omega
      have h13 : v1 ≠ v3 := by intro he; have := congrArg Fin.val he; dsimp [v1, v3, mkV] at this; omega
      have h23 : v2 ≠ v3 := by intro he; have := congrArg Fin.val he; dsimp [v2, v3, mkV] at this; omega
      by_cases c0 : v0 ∈ S <;> by_cases c1 : v1 ∈ S <;> by_cases c2 : v2 ∈ S <;> by_cases c3 : v3 ∈ S <;>
        simp [Finset.filter_insert, Finset.filter_singleton, c0, c1, c2, c3, h01, h02, h03, h12, h13, h23]
    -- At least one of v0, v1, v2, v3 is in S!
    have hsome : v0 ∈ S ∨ v1 ∈ S ∨ v2 ∈ S ∨ v3 ∈ S := by
      rcases hseed h with ⟨v, hvS, hdiv⟩
      have hmod : v.val % 4 = 0 ∨ v.val % 4 = 1 ∨ v.val % 4 = 2 ∨ v.val % 4 = 3 := by omega
      rcases hmod with hm | hm | hm | hm
      · left; have : v = v0 := Fin.ext (by dsimp [v0, mkV]; omega); rwa [← this]
      · right; left; have : v = v1 := Fin.ext (by dsimp [v1, mkV]; omega); rwa [← this]
      · right; right; left; have : v = v2 := Fin.ext (by dsimp [v2, mkV]; omega); rwa [← this]
      · right; right; right; have : v = v3 := Fin.ext (by dsimp [v3, mkV]; omega); rwa [← this]
    -- Helper to package the 13 wires once we have g9 and wires for v0..v3, nn0..nn2!
    have hpack : ∀ (g9 : List Gate) (w0 w1 w2 w3 wn0 wn1 wn2 : Nat),
        g9.length = gs.length + (13 - (S.filter (fun v => v.val / 4 = h.val)).card) →
        Monotone2 ⟨g9, 0⟩ → ReadsBack L.length ⟨g9, 0⟩ →
        (∀ x w, w < L.length + g6.length →
          (runGates g9 (L.map (fun f => f x))).getD w false =
          (runGates g6 (L.map (fun f => f x))).getD w false) →
        w0 < L.length + g9.length → (∀ x, (runGates g9 (L.map (fun f => f x))).getD w0 false = pNeg v0 x) →
        w1 < L.length + g9.length → (∀ x, (runGates g9 (L.map (fun f => f x))).getD w1 false = pNeg v1 x) →
        w2 < L.length + g9.length → (∀ x, (runGates g9 (L.map (fun f => f x))).getD w2 false = pNeg v2 x) →
        w3 < L.length + g9.length → (∀ x, (runGates g9 (L.map (fun f => f x))).getD w3 false = pNeg v3 x) →
        wn0 < L.length + g9.length → (∀ x, (runGates g9 (L.map (fun f => f x))).getD wn0 false = pNN e0 x) →
        wn1 < L.length + g9.length → (∀ x, (runGates g9 (L.map (fun f => f x))).getD wn1 false = pNN e1 x) →
        wn2 < L.length + g9.length → (∀ x, (runGates g9 (L.map (fun f => f x))).getD wn2 false = pNN e2 x) →
        ∃ gs' : List Gate,
          gs'.length = gs.length + (13 - (S.filter (fun v => v.val / 4 = h.val)).card) ∧
          Monotone2 ⟨gs', 0⟩ ∧ ReadsBack L.length ⟨gs', 0⟩ ∧
          (∀ x w, w < L.length + gs.length →
            (runGates gs' (L.map (fun f => f x))).getD w false =
            (runGates gs (L.map (fun f => f x))).getD w false) ∧
          (∀ m : Fin 13, ∃ j < L.length + gs'.length,
            ∀ x, (runGates gs' (L.map (fun f => f x))).getD j false = needFn (h, m) x) := by
      intro g9 w0 w1 w2 w3 wn0 wn1 wn2 hlen hM9 hB9 hp9 h0 hf0 h1 hf1 h2 hf2 h3 hf3 hn0 hfn0 hn1 hfn1 hn2 hfn2
      have hg6_le : g6.length ≤ g9.length := by
        have hle4 : (S.filter (fun v => v.val / 4 = h.val)).card ≤ 4 := by rw [hcard_Ph]; split_ifs <;> omega
        omega
      refine ⟨g9, hlen, hM9, hB9, fun x w hw => by rw [hp9 x w (by omega), hpres_g6 x w hw], fun m => ?_⟩
      fin_cases m
      · exact ⟨w0, h0, hf0⟩
      · exact ⟨w1, h1, hf1⟩
      · exact ⟨w2, h2, hf2⟩
      · exact ⟨w3, h3, hf3⟩
      · exact ⟨wn0, hn0, hfn0⟩
      · exact ⟨wn1, hn1, hfn1⟩
      · exact ⟨wn2, hn2, hfn2⟩
      · exact ⟨wBN0, by omega, fun x => by rw [hp9 x wBN0 hwBN0_g6.1, hwBN0_g6.2 x]; rfl⟩
      · exact ⟨wBN1, by omega, fun x => by rw [hp9 x wBN1 hwBN1_g6.1, hwBN1_g6.2 x]; rfl⟩
      · exact ⟨wBN2, by omega, fun x => by rw [hp9 x wBN2 hwBN2_g6.1, hwBN2_g6.2 x]; rfl⟩
      · exact ⟨wNB0, by omega, fun x => by rw [hp9 x wNB0 hwNB0_g6.1, hwNB0_g6.2 x]; rfl⟩
      · exact ⟨wNB1, by omega, fun x => by rw [hp9 x wNB1 hwNB1_g6.1, hwNB1_g6.2 x]; rfl⟩
      · exact ⟨wNB2, by omega, fun x => by rw [hp9 x wNB2 hwNB2_g6.1, hwNB2_g6.2 x]; rfl⟩
    -- 4 seed cases!
    rcases hsome with hv0 | hv1 | hv2 | hv3
    · -- Seed v0 ∈ S: fwd e0, fwd e1, fwd e2
      rcases hneg_w v0 hv0 with ⟨iw0, hiw0, hfw0⟩
      rcases hstepFwd g6 e0 iw0 is0 wBN0 hM6 hB6
        (hlift g6 iw0 _ hiw0 hfw0).1 (hlift g6 is0 _ his0 hfs0).1 hwBN0_g6.1
        (hlift g6 iw0 _ hiw0 hfw0).2 (hlift g6 is0 _ his0 hfs0).2 hwBN0_g6.2 with
        ⟨g7, wn0, w1, hg7l, hM7, hB7, hp7, hwn0, hfn0, hw1, hfw1⟩
      rcases hstepFwd g7 e1 w1 is1 wBN1 hM7 hB7
        hw1 (hlift g7 is1 _ his1 hfs1).1 (by omega)
        hfw1 (hlift g7 is1 _ his1 hfs1).2 (fun x => by rw [hp7 x wBN1 hwBN1_g6.1, hwBN1_g6.2 x]) with
        ⟨g8, wn1, w2, hg8l, hM8, hB8, hp8, hwn1, hfn1, hw2, hfw2⟩
      rcases hstepFwd g8 e2 w2 is2 wBN2 hM8 hB8
        hw2 (hlift g8 is2 _ his2 hfs2).1 (by omega)
        hfw2 (hlift g8 is2 _ his2 hfs2).2 (fun x => by rw [hp8 x wBN2 (by omega), hp7 x wBN2 hwBN2_g6.1, hwBN2_g6.2 x]) with
        ⟨g9, wn2, w3, hg9l, hM9, hB9, hp9, hwn2, hfn2, hw3, hfw3⟩
      refine hpack g9 iw0 w1 w2 w3 wn0 wn1 wn2 ?_ hM9 hB9
        (fun x w hw => by rw [hp9 x w (by omega), hp8 x w (by omega), hp7 x w hw])
        (hlift g9 iw0 _ hiw0 hfw0).1 (hlift g9 iw0 _ hiw0 hfw0).2
        (by omega) (fun x => by rw [hp9 x w1 (by omega), hp8 x w1 hw1, hfw1 x]; rfl)
        (by omega) (fun x => by rw [hp9 x w2 hw2, hfw2 x]; rfl)
        hw3 hfw3
        (by omega) (fun x => by rw [hp9 x wn0 (by omega), hp8 x wn0 hwn0, hfn0 x])
        (by omega) (fun x => by rw [hp9 x wn1 hwn1, hfn1 x])
        hwn2 hfn2
      have hlen : g9.length = gs.length + 6 + (1 + if v1 ∈ S then 0 else 1) + (1 + if v2 ∈ S then 0 else 1) + (1 + if v3 ∈ S then 0 else 1) := by
        have he02 : e0.2 = v1 := rfl; have he12 : e1.2 = v2 := rfl; have he22 : e2.2 = v3 := rfl
        rw [he02] at hg7l; rw [he12] at hg8l; rw [he22] at hg9l; omega
      rw [hcard_Ph, if_pos hv0]; split_ifs at hlen ⊢ <;> omega
    · -- Seed v1 ∈ S: bwd e0, fwd e1, fwd e2
      rcases hneg_w v1 hv1 with ⟨iw1, hiw1, hfw1⟩
      rcases hstepBwd g6 e0 iw1 is0 wNB0 hM6 hB6
        (hlift g6 iw1 _ hiw1 hfw1).1 (hlift g6 is0 _ his0 hfs0).1 hwNB0_g6.1
        (hlift g6 iw1 _ hiw1 hfw1).2 (hlift g6 is0 _ his0 hfs0).2 hwNB0_g6.2 with
        ⟨g7, wn0, w0, hg7l, hM7, hB7, hp7, hwn0, hfn0, hw0, hfw0⟩
      rcases hstepFwd g7 e1 iw1 is1 wBN1 hM7 hB7
        (hlift g7 iw1 _ hiw1 hfw1).1 (hlift g7 is1 _ his1 hfs1).1 (by omega)
        (hlift g7 iw1 _ hiw1 hfw1).2 (hlift g7 is1 _ his1 hfs1).2 (fun x => by rw [hp7 x wBN1 hwBN1_g6.1, hwBN1_g6.2 x]) with
        ⟨g8, wn1, w2, hg8l, hM8, hB8, hp8, hwn1, hfn1, hw2, hfw2⟩
      rcases hstepFwd g8 e2 w2 is2 wBN2 hM8 hB8
        hw2 (hlift g8 is2 _ his2 hfs2).1 (by omega)
        hfw2 (hlift g8 is2 _ his2 hfs2).2 (fun x => by rw [hp8 x wBN2 (by omega), hp7 x wBN2 hwBN2_g6.1, hwBN2_g6.2 x]) with
        ⟨g9, wn2, w3, hg9l, hM9, hB9, hp9, hwn2, hfn2, hw3, hfw3⟩
      refine hpack g9 w0 iw1 w2 w3 wn0 wn1 wn2 ?_ hM9 hB9
        (fun x w hw => by rw [hp9 x w (by omega), hp8 x w (by omega), hp7 x w hw])
        (by omega) (fun x => by rw [hp9 x w0 (by omega), hp8 x w0 hw0, hfw0 x]; rfl)
        (hlift g9 iw1 _ hiw1 hfw1).1 (hlift g9 iw1 _ hiw1 hfw1).2
        (by omega) (fun x => by rw [hp9 x w2 hw2, hfw2 x]; rfl)
        hw3 hfw3
        (by omega) (fun x => by rw [hp9 x wn0 (by omega), hp8 x wn0 hwn0, hfn0 x])
        (by omega) (fun x => by rw [hp9 x wn1 hwn1, hfn1 x])
        hwn2 hfn2
      have hlen : g9.length = gs.length + 6 + (1 + if v0 ∈ S then 0 else 1) + (1 + if v2 ∈ S then 0 else 1) + (1 + if v3 ∈ S then 0 else 1) := by
        have he01 : e0.1 = v0 := rfl; have he12 : e1.2 = v2 := rfl; have he22 : e2.2 = v3 := rfl
        rw [he01] at hg7l; rw [he12] at hg8l; rw [he22] at hg9l; omega
      rw [hcard_Ph, if_pos hv1]; split_ifs at hlen ⊢ <;> omega
    · -- Seed v2 ∈ S: bwd e1, bwd e0, fwd e2
      rcases hneg_w v2 hv2 with ⟨iw2, hiw2, hfw2⟩
      rcases hstepBwd g6 e1 iw2 is1 wNB1 hM6 hB6
        (hlift g6 iw2 _ hiw2 hfw2).1 (hlift g6 is1 _ his1 hfs1).1 hwNB1_g6.1
        (hlift g6 iw2 _ hiw2 hfw2).2 (hlift g6 is1 _ his1 hfs1).2 hwNB1_g6.2 with
        ⟨g7, wn1, w1, hg7l, hM7, hB7, hp7, hwn1, hfn1, hw1, hfw1⟩
      rcases hstepBwd g7 e0 w1 is0 wNB0 hM7 hB7
        hw1 (hlift g7 is0 _ his0 hfs0).1 (by omega)
        hfw1 (hlift g7 is0 _ his0 hfs0).2 (fun x => by rw [hp7 x wNB0 hwNB0_g6.1, hwNB0_g6.2 x]) with
        ⟨g8, wn0, w0, hg8l, hM8, hB8, hp8, hwn0, hfn0, hw0, hfw0⟩
      rcases hstepFwd g8 e2 iw2 is2 wBN2 hM8 hB8
        (hlift g8 iw2 _ hiw2 hfw2).1 (hlift g8 is2 _ his2 hfs2).1 (by omega)
        (hlift g8 iw2 _ hiw2 hfw2).2 (hlift g8 is2 _ his2 hfs2).2 (fun x => by rw [hp8 x wBN2 (by omega), hp7 x wBN2 hwBN2_g6.1, hwBN2_g6.2 x]) with
        ⟨g9, wn2, w3, hg9l, hM9, hB9, hp9, hwn2, hfn2, hw3, hfw3⟩
      refine hpack g9 w0 w1 iw2 w3 wn0 wn1 wn2 ?_ hM9 hB9
        (fun x w hw => by rw [hp9 x w (by omega), hp8 x w (by omega), hp7 x w hw])
        (by omega) (fun x => by rw [hp9 x w0 hw0, hfw0 x]; rfl)
        (by omega) (fun x => by rw [hp9 x w1 (by omega), hp8 x w1 hw1, hfw1 x]; rfl)
        (hlift g9 iw2 _ hiw2 hfw2).1 (hlift g9 iw2 _ hiw2 hfw2).2
        hw3 hfw3
        (by omega) (fun x => by rw [hp9 x wn0 hwn0, hfn0 x])
        (by omega) (fun x => by rw [hp9 x wn1 (by omega), hp8 x wn1 hwn1, hfn1 x])
        hwn2 hfn2
      have hlen : g9.length = gs.length + 6 + (1 + if v1 ∈ S then 0 else 1) + (1 + if v0 ∈ S then 0 else 1) + (1 + if v3 ∈ S then 0 else 1) := by
        have he11 : e1.1 = v1 := rfl; have he01 : e0.1 = v0 := rfl; have he22 : e2.2 = v3 := rfl
        rw [he11] at hg7l; rw [he01] at hg8l; rw [he22] at hg9l; omega
      rw [hcard_Ph, if_pos hv2]; split_ifs at hlen ⊢ <;> omega
    · -- Seed v3 ∈ S: bwd e2, bwd e1, bwd e0
      rcases hneg_w v3 hv3 with ⟨iw3, hiw3, hfw3⟩
      rcases hstepBwd g6 e2 iw3 is2 wNB2 hM6 hB6
        (hlift g6 iw3 _ hiw3 hfw3).1 (hlift g6 is2 _ his2 hfs2).1 hwNB2_g6.1
        (hlift g6 iw3 _ hiw3 hfw3).2 (hlift g6 is2 _ his2 hfs2).2 hwNB2_g6.2 with
        ⟨g7, wn2, w2, hg7l, hM7, hB7, hp7, hwn2, hfn2, hw2, hfw2⟩
      rcases hstepBwd g7 e1 w2 is1 wNB1 hM7 hB7
        hw2 (hlift g7 is1 _ his1 hfs1).1 (by omega)
        hfw2 (hlift g7 is1 _ his1 hfs1).2 (fun x => by rw [hp7 x wNB1 hwNB1_g6.1, hwNB1_g6.2 x]) with
        ⟨g8, wn1, w1, hg8l, hM8, hB8, hp8, hwn1, hfn1, hw1, hfw1⟩
      rcases hstepBwd g8 e0 w1 is0 wNB0 hM8 hB8
        hw1 (hlift g8 is0 _ his0 hfs0).1 (by omega)
        hfw1 (hlift g8 is0 _ his0 hfs0).2 (fun x => by rw [hp8 x wNB0 (by omega), hp7 x wNB0 hwNB0_g6.1, hwNB0_g6.2 x]) with
        ⟨g9, wn0, w0, hg9l, hM9, hB9, hp9, hwn0, hfn0, hw0, hfw0⟩
      refine hpack g9 w0 w1 w2 iw3 wn0 wn1 wn2 ?_ hM9 hB9
        (fun x w hw => by rw [hp9 x w (by omega), hp8 x w (by omega), hp7 x w hw])
        hw0 hfw0
        (by omega) (fun x => by rw [hp9 x w1 hw1, hfw1 x]; rfl)
        (by omega) (fun x => by rw [hp9 x w2 (by omega), hp8 x w2 hw2, hfw2 x]; rfl)
        (hlift g9 iw3 _ hiw3 hfw3).1 (hlift g9 iw3 _ hiw3 hfw3).2
        hwn0 hfn0
        (by omega) (fun x => by rw [hp9 x wn1 hwn1, hfn1 x])
        (by omega) (fun x => by rw [hp9 x wn2 (by omega), hp8 x wn2 hwn2, hfn2 x])
      have hlen : g9.length = gs.length + 6 + (1 + if v2 ∈ S then 0 else 1) + (1 + if v1 ∈ S then 0 else 1) + (1 + if v0 ∈ S then 0 else 1) := by
        have he21 : e2.1 = v2 := rfl; have he11 : e1.1 = v1 := rfl; have he01 : e0.1 = v0 := rfl
        rw [he21] at hg7l; rw [he11] at hg8l; rw [he01] at hg9l; omega
      rw [hcard_Ph, if_pos hv3]; split_ifs at hlen ⊢ <;> omega
  -- Induct over m ≤ k to assemble all k paths!
  have hind : ∀ m ≤ k, ∃ gs : List Gate,
      gs.length = 13 * m - (S.filter (fun v => v.val / 4 < m)).card ∧
      Monotone2 ⟨gs, 0⟩ ∧ ReadsBack L.length ⟨gs, 0⟩ ∧
      ∀ h : Fin k, h.val < m → ∀ r : Fin 13, ∃ j < L.length + gs.length,
        ∀ x, (runGates gs (L.map (fun f => f x))).getD j false = needFn (h, r) x := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨[], by simp, fun _ hg => by simp at hg, fun _ hj => by simp at hj, fun _ hh => by omega⟩
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨gs, hgsl, hM, hB, hcov⟩
      rcases hpath ⟨m, hm⟩ gs hM hB with ⟨gs', hgs'l, hM', hB', hpres, hnew⟩
      have hdisj : Disjoint (S.filter (fun v => v.val / 4 < m)) (S.filter (fun v => v.val / 4 = m)) :=
        Finset.disjoint_filter.mpr (fun v _ h1 h2 => by omega)
      have hunion : S.filter (fun v => v.val / 4 < m) ∪ S.filter (fun v => v.val / 4 = m) =
          S.filter (fun v => v.val / 4 < m + 1) := by
        ext v; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hS, h1⟩ | ⟨hS, h1⟩) <;> exact ⟨hS, by omega⟩
        · rintro ⟨hS, h1⟩
          by_cases hlt : v.val / 4 < m
          · exact Or.inl ⟨hS, hlt⟩
          · exact Or.inr ⟨hS, by omega⟩
      have hcard_add : (S.filter (fun v => v.val / 4 < m + 1)).card =
          (S.filter (fun v => v.val / 4 < m)).card + (S.filter (fun v => v.val / 4 = m)).card := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hle_m : (S.filter (fun v => v.val / 4 < m)).card ≤ 4 * m := by
        have hsub : S.filter (fun v => v.val / 4 < m) ⊆ Finset.univ.filter (fun v : Vtx k => v.val < 4 * m) := by
          intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; omega
        calc (S.filter (fun v => v.val / 4 < m)).card
            ≤ (Finset.univ.filter (fun v : Vtx k => v.val < 4 * m)).card := Finset.card_le_card hsub
          _ ≤ (Finset.range (4 * m)).card := by
              refine Finset.card_le_card_of_injOn Fin.val (fun v hv => by simp at hv ⊢; exact hv)
                (fun a _ b _ h => Fin.ext h)
          _ = 4 * m := Finset.card_range _
      have hle_1 : (S.filter (fun v => v.val / 4 = m)).card ≤ 4 := by
        have hsub : S.filter (fun v => v.val / 4 = m) ⊆ Finset.univ.filter (fun v : Vtx k => 4 * m ≤ v.val ∧ v.val < 4 * m + 4) := by
          intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; omega
        calc (S.filter (fun v => v.val / 4 = m)).card
            ≤ (Finset.univ.filter (fun v : Vtx k => 4 * m ≤ v.val ∧ v.val < 4 * m + 4)).card := Finset.card_le_card hsub
          _ ≤ (Finset.range 4).card := by
              refine Finset.card_le_card_of_injOn (fun v => v.val - 4 * m)
                (fun v hv => by simp at hv ⊢; omega)
                (fun a ha b hb h => by
                  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                  dsimp only at h
                  exact Fin.ext (by omega))
          _ = 4 := Finset.card_range 4
      dsimp only at hgs'l
      have hle_gs : gs.length ≤ gs'.length := by omega
      refine ⟨gs', by omega, hM', hB', fun h hh r => ?_⟩
      by_cases hlt : h.val < m
      · rcases hcov h hlt r with ⟨j, hj, hfj⟩
        refine ⟨j, by omega, fun x => by rw [hpres x j hj, hfj x]⟩
      · have heq : h = ⟨m, hm⟩ := Fin.ext (by dsimp only; omega)
        subst heq; exact hnew r
  rcases hind k le_rfl with ⟨gs, hgsl, hM, hB, hcov⟩
  have hS_all : S.filter (fun v => v.val / 4 < k) = S := by
    ext v; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _; omega
  rw [hS_all] at hgsl
  refine ⟨⟨gs, 0⟩, hM, hB, by simp [Circuit.size]; omega, hgsl, fun f hf => ?_⟩
  rcases pNeed_mem_exists hf with ⟨⟨h, r⟩, rfl⟩
  exact hcov h h.isLt r

-- =========================================================================
-- SECTION 4: Forward lower bound (`fits → 6*k + 6 ≤ 2^spare`)
-- =========================================================================

-- Step 4A: Monotone DNF builder -> if A has no (0000, 1111) edge for path h,
-- then S = V \ P_h can compute all of pNeed k on A!
private lemma monotone_dnf_on_A {k : Nat} (A : Finset (St k)) (L : List (St k → Bool))
    (h0L : (fun _ => false) ∈ L) (h1L : (fun _ => true) ∈ L)
    (hmono : ∀ f ∈ pNeed k, ∀ x ∈ A, ∀ y ∈ A,
      (∀ g ∈ L, g x = true → g y = true) → f x = true → f y = true) :
    ∃ C : Circuit,
      Monotone2 C ∧ ReadsBack L.length C ∧ C.output < L.length + C.size ∧
      ∀ f ∈ pNeed k, ∃ j < L.length + C.size,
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
  -- For a single function f ∈ pNeed k, append its DNF over A!
  have hsingle : ∀ (f : St k → Bool), f ∈ pNeed k → ∀ (gs : List Gate),
      Monotone2 ⟨gs, 0⟩ → ReadsBack L.length ⟨gs, 0⟩ →
      ∃ (gs' : List Gate) (out : Nat),
        (∃ rest, gs' = gs ++ rest) ∧ Monotone2 ⟨gs', 0⟩ ∧ ReadsBack L.length ⟨gs', 0⟩ ∧
        out < L.length + gs'.length ∧
        ∀ x ∈ A, (runGates gs' (L.map (fun g => g x))).getD out false = f x := by
    intro f hf gs hM hB
    let posA : List (St k) := (A.filter (fun a => f a = true)).toList
    -- Build one AND-term for each a ∈ posA!
    have hterms : ∀ (as : List (St k)) (gs0 : List Gate),
        Monotone2 ⟨gs0, 0⟩ → ReadsBack L.length ⟨gs0, 0⟩ →
        ∃ (gs1 : List Gate) (ws : List Nat),
          (∃ rest, gs1 = gs0 ++ rest) ∧ Monotone2 ⟨gs1, 0⟩ ∧ ReadsBack L.length ⟨gs1, 0⟩ ∧
          (∀ w ∈ ws, w < L.length + gs1.length) ∧
          ∀ x : St k, ws.any (fun w => (runGates gs1 (L.map (fun g => g x))).getD w false) =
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
  -- Fold hsingle over all functions in (pNeed k).toList!
  have hfold : ∀ (fs : List (St k → Bool)), (∀ f ∈ fs, f ∈ pNeed k) →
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
  rcases hfold (pNeed k).toList (fun f hf => Finset.mem_toList.mp hf) with ⟨gs, hM, hB, hcov⟩
  refine ⟨⟨gs, 0⟩, hM, hB, by simp [Circuit.size]; omega, fun f hf => hcov f (Finset.mem_toList.mpr hf)⟩

private lemma keeps_implies_edge {k : Nat} (A : Finset (St k))
    (hkeeps : ∀ (S : St k) (p : Nat) (L : List (St k → Bool)),
      (∀ g, g ∈ L ↔ g ∈ pRaw k ∪ S.image (@pNeg k)) →
      ((∃ C : Circuit, Monotone2 C ∧ ReadsBack L.length C ∧ C.output < L.length + C.size ∧
        C.size ≤ p ∧ ∀ f ∈ pNeed k, ∃ j < L.length + C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      ((∀ h : Fin k, ∃ v ∈ S, v.val / 4 = h.val) ∧ 13 * k - S.card ≤ p))) :
    ∀ h : Fin k, ∃ x ∈ A, ∃ y ∈ A,
      (∀ v : Vtx k, v.val / 4 = h.val → v ∉ x ∧ v ∈ y) ∧
      (∀ v : Vtx k, v.val / 4 ≠ h.val → (v ∈ x ↔ v ∈ y)) := by
  classical
  intro h
  by_contra hno_raw
  have hno : ∀ x ∈ A, ∀ y ∈ A,
      (∀ v : Vtx k, v.val / 4 = h.val → v ∉ x ∧ v ∈ y) →
      ¬ (∀ v : Vtx k, v.val / 4 ≠ h.val → (v ∈ x ↔ v ∈ y)) :=
    fun x hx y hy h1 h2 => hno_raw ⟨x, hx, y, hy, h1, h2⟩
  let S : St k := Finset.univ.filter (fun v : Vtx k => v.val / 4 ≠ h.val)
  let L : List (St k → Bool) := (pRaw k ∪ S.image (@pNeg k)).toList
  have hL_mem : ∀ g, g ∈ L ↔ g ∈ pRaw k ∪ S.image (@pNeg k) := fun g => Finset.mem_toList
  have h0L : (fun _ => false) ∈ L := (hL_mem _).mpr (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp)))))
  have h1L : (fun _ => true) ∈ L := (hL_mem _).mpr (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp)))))
  -- Every f ∈ pNeed k is monotone wrt L on A!
  have hmono : ∀ f ∈ pNeed k, ∀ x ∈ A, ∀ y ∈ A,
      (∀ g ∈ L, g x = true → g y = true) → f x = true → f y = true := by
    intro f hf x hxA y hyA hle hfx
    -- First show x and y agree outside path h, and have identical same(e) on path h!
    have hbit_le : ∀ v : Vtx k, v ∈ x → v ∈ y := by
      intro v hvx
      have hgL : pBit v ∈ L := (hL_mem _).mpr (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)))))
      have h1 := hle (pBit v) hgL (by simp [pBit, hvx])
      simpa [pBit] using h1
    have hout : ∀ v : Vtx k, v.val / 4 ≠ h.val → (v ∈ x ↔ v ∈ y) := by
      intro v hne
      constructor
      · exact hbit_le v
      · intro hvy
        by_contra hvx
        have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        have hgL : pNeg v ∈ L := (hL_mem _).mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hvS, rfl⟩))
        have h1 := hle (pNeg v) hgL (by simp [pNeg, pBit, hvx])
        simp [pNeg, pBit, hvy] at h1
    have hsame_eq : ∀ e ∈ pEdges k, pSame e x = pSame e y := by
      intro e he
      have hsL : pSame e ∈ L := (hL_mem _).mpr (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩))))
      have hxL : pXor e ∈ L := (hL_mem _).mpr (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)))
      cases hsx : pSame e x
      · have h1 := hle (pXor e) hxL (by simp [pXor, hsx])
        simp [pXor] at h1; exact h1.symm
      · exact (hle (pSame e) hsL hsx).symm
    -- If x = y on path h as well, then x = y everywhere, so f x = f y!
    by_cases heq_h : ∀ v : Vtx k, v.val / 4 = h.val → (v ∈ x ↔ v ∈ y)
    · have hxy : x = y := by
        ext v; by_cases hv : v.val / 4 = h.val
        · exact heq_h v hv
        · exact hout v hv
      rwa [← hxy]
    · have hex_v0 : ∃ v0 : Vtx k, v0.val / 4 = h.val ∧ ¬ (v0 ∈ x ↔ v0 ∈ y) := by
        by_contra h'
        apply heq_h; intro v hv
        by_contra hne; exact h' ⟨v, hv, hne⟩
      rcases hex_v0 with ⟨v0, hv0_div, hv0_diff⟩
      have hv0_xy : v0 ∉ x ∧ v0 ∈ y := by
        by_cases h1 : v0 ∈ x
        · exact absurd (Iff.intro (fun _ => hbit_le v0 h1) (fun _ => h1)) hv0_diff
        · by_cases h2 : v0 ∈ y
          · exact ⟨h1, h2⟩
          · exact absurd (iff_of_false h1 h2) hv0_diff
      -- Along path h, since pSame e x = pSame e y and bit_le, ALL 4 vertices of path h have v ∉ x ∧ v ∈ y!
      have hprop_step : ∀ (u w : Vtx k), (u, w) ∈ pEdges k →
          ((u ∉ x ∧ u ∈ y) ↔ (w ∉ x ∧ w ∈ y)) := by
        intro u w he
        have hs := hsame_eq (u, w) he
        have hbu := hbit_le u; have hbw := hbit_le w
        by_cases hux : u ∈ x <;> by_cases huy : u ∈ y <;> by_cases hwx : w ∈ x <;> by_cases hwy : w ∈ y
        all_goals
          simp only [pSame, pBit, hux, huy, hwx, hwy, decide_true, decide_false] at hs
          try exact absurd (hbu hux) huy
          try exact absurd (hbw hwx) hwy
          try exact absurd hs (by decide)
          try exact Iff.intro (fun _ => ⟨hwx, hwy⟩) (fun _ => ⟨hux, huy⟩)
          try exact iff_of_false (fun h' => h'.1 hux) (fun h' => h'.1 hwx)
          try exact iff_of_false (fun h' => huy h'.2) (fun h' => hwy h'.2)
          try exact iff_of_false (fun h' => h'.1 hux) (fun h' => hwy h'.2)
          try exact iff_of_false (fun h' => huy h'.2) (fun h' => h'.1 hwx)
      have hall_h : ∀ v : Vtx k, v.val / 4 = h.val → v ∉ x ∧ v ∈ y := by
        have h01 := hprop_step (mkV h ⟨0, by omega⟩) (mkV h ⟨1, by omega⟩) (mkE_mem_pEdges h ⟨0, by omega⟩)
        have h12 := hprop_step (mkV h ⟨1, by omega⟩) (mkV h ⟨2, by omega⟩) (mkE_mem_pEdges h ⟨1, by omega⟩)
        have h23 := hprop_step (mkV h ⟨2, by omega⟩) (mkV h ⟨3, by omega⟩) (mkE_mem_pEdges h ⟨2, by omega⟩)
        have hv0_mod : v0 = mkV h ⟨0, by omega⟩ ∨ v0 = mkV h ⟨1, by omega⟩ ∨ v0 = mkV h ⟨2, by omega⟩ ∨ v0 = mkV h ⟨3, by omega⟩ := by
          have : v0.val % 4 = 0 ∨ v0.val % 4 = 1 ∨ v0.val % 4 = 2 ∨ v0.val % 4 = 3 := by omega
          rcases this with hm | hm | hm | hm
          · left; exact Fin.ext (by dsimp [mkV]; omega)
          · right; left; exact Fin.ext (by dsimp [mkV]; omega)
          · right; right; left; exact Fin.ext (by dsimp [mkV]; omega)
          · right; right; right; exact Fin.ext (by dsimp [mkV]; omega)
        have h0 : mkV h ⟨0, by omega⟩ ∉ x ∧ mkV h ⟨0, by omega⟩ ∈ y := by
          rcases hv0_mod with h0e | h0e | h0e | h0e
          · rw [← h0e]; exact hv0_xy
          · rw [← h0e] at h01; exact h01.mpr hv0_xy
          · rw [← h0e] at h12; exact h01.mpr (h12.mpr hv0_xy)
          · rw [← h0e] at h23; exact h01.mpr (h12.mpr (h23.mpr hv0_xy))
        intro v hv
        have : v.val % 4 = 0 ∨ v.val % 4 = 1 ∨ v.val % 4 = 2 ∨ v.val % 4 = 3 := by omega
        rcases this with hm | hm | hm | hm
        · have : v = mkV h ⟨0, by omega⟩ := Fin.ext (by dsimp [mkV]; omega); rwa [this]
        · have : v = mkV h ⟨1, by omega⟩ := Fin.ext (by dsimp [mkV]; omega); rw [this]; exact h01.mp h0
        · have : v = mkV h ⟨2, by omega⟩ := Fin.ext (by dsimp [mkV]; omega); rw [this]; exact h12.mp (h01.mp h0)
        · have : v = mkV h ⟨3, by omega⟩ := Fin.ext (by dsimp [mkV]; omega); rw [this]; exact h23.mp (h12.mp (h01.mp h0))
      -- Contradicts hno!
      exfalso
      exact hno x hxA y hyA hall_h hout
  rcases monotone_dnf_on_A A L h0L h1L hmono with ⟨C, hM, hB, hout, hcov⟩
  have hiff := (hkeeps S C.size L hL_mem).mp ⟨C, hM, hB, hout, le_rfl, hcov⟩
  rcases hiff.1 h with ⟨v, hvS, hdiv⟩
  exact (Finset.mem_filter.mp hvS).2 hdiv

-- Step 4B: Skip-1-gate distinctness on A (for S = univ and S = univ.erase v0)!
private lemma keeps_implies_bn_nb_distinct {k : Nat} (hk : 0 < k) (A : Finset (St k))
    (hkeeps : ∀ (S : St k) (p : Nat) (L : List (St k → Bool)),
      (∀ g, g ∈ L ↔ g ∈ pRaw k ∪ S.image (@pNeg k)) →
      ((∃ C : Circuit, Monotone2 C ∧ ReadsBack L.length C ∧ C.output < L.length + C.size ∧
        C.size ≤ p ∧ ∀ f ∈ pNeed k, ∃ j < L.length + C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      ((∀ h : Fin k, ∃ v ∈ S, v.val / 4 = h.val) ∧ 13 * k - S.card ≤ p))) :
    -- (1) All 6k functions {pBN e, pNB e : e ∈ pEdges k} are pairwise distinct on A and distinct from pRaw k!
    (∀ (e1 e2 : Vtx k × Vtx k), e1 ∈ pEdges k → e2 ∈ pEdges k →
      (∀ x ∈ A, pBN e1 x = pBN e2 x) → e1 = e2) ∧
    (∀ (e1 e2 : Vtx k × Vtx k), e1 ∈ pEdges k → e2 ∈ pEdges k →
      (∀ x ∈ A, pNB e1 x = pNB e2 x) → e1 = e2) ∧
    (∀ (e1 e2 : Vtx k × Vtx k), e1 ∈ pEdges k → e2 ∈ pEdges k →
      ∃ x ∈ A, pBN e1 x ≠ pNB e2 x) ∧
    (∀ (e : Vtx k × Vtx k), e ∈ pEdges k → ∀ g ∈ pRaw k,
      (∃ x ∈ A, pBN e x ≠ g x) ∧ (∃ x ∈ A, pNB e x ≠ g x)) ∧
    -- (2) On path 0, pNeg v0 and pNeg v2 are distinct on A!
    (∃ x ∈ A, pNeg (mkV ⟨0, hk⟩ ⟨0, by omega⟩) x ≠ pNeg (mkV ⟨0, hk⟩ ⟨2, by omega⟩) x) := by
  classical
  -- Helper: build a depth-1 circuit for any subset of the 9k edge functions from S = Finset.univ!
  let S : St k := Finset.univ
  let L : List (St k → Bool) := (pRaw k ∪ S.image (@pNeg k)).toList
  have hL_mem : ∀ g, g ∈ L ↔ g ∈ pRaw k ∪ S.image (@pNeg k) := fun g => Finset.mem_toList
  have hidx_of : ∀ g : St k → Bool, g ∈ pRaw k ∪ S.image (@pNeg k) →
      ∃ i < L.length, ∀ x : St k, (L.map (fun f => f x)).getD i false = g x := by
    intro g hg
    rcases List.mem_iff_getElem.mp ((hL_mem g).mpr hg) with ⟨i, hi, hgi⟩
    refine ⟨i, hi, fun x => ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some, hgi]
  have hL_pos : 0 < L.length := by
    rcases hidx_of (fun _ => false) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (by simp))))) with ⟨i, hi, _⟩
    omega
  -- Every edge-need function `m ∈ Fin 9` on path `h` is a 1-gate AND of two input wires in L!
  let eFn : Fin k × Fin 9 → (St k → Bool) := fun q =>
    match q.2.val with
    | 0 => pNN (mkE q.1 ⟨0, by omega⟩)
    | 1 => pNN (mkE q.1 ⟨1, by omega⟩)
    | 2 => pNN (mkE q.1 ⟨2, by omega⟩)
    | 3 => pBN (mkE q.1 ⟨0, by omega⟩)
    | 4 => pBN (mkE q.1 ⟨1, by omega⟩)
    | 5 => pBN (mkE q.1 ⟨2, by omega⟩)
    | 6 => pNB (mkE q.1 ⟨0, by omega⟩)
    | 7 => pNB (mkE q.1 ⟨1, by omega⟩)
    | _ => pNB (mkE q.1 ⟨2, by omega⟩)
  have heGate : ∀ q : Fin k × Fin 9, ∃ a b : Nat, a < L.length ∧ b < L.length ∧
      ∀ x : St k, ((L.map (fun f => f x)).getD a false && (L.map (fun f => f x)).getD b false) = eFn q x := by
    intro ⟨h, m⟩
    have hnn : ∀ r : Fin 3, ∃ a b : Nat, a < L.length ∧ b < L.length ∧
        ∀ x, ((L.map (fun f => f x)).getD a false && (L.map (fun f => f x)).getD b false) = pNN (mkE h r) x := by
      intro r
      rcases hidx_of (pNeg (mkE h r).1) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)) with ⟨a, ha, hfa⟩
      rcases hidx_of (pSame (mkE h r)) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, mkE_mem_pEdges h r, rfl⟩)))) with ⟨b, hb, hfb⟩
      exact ⟨a, b, ha, hb, fun x => by rw [hfa, hfb]; exact (bool_nn_eq_neg_left _ _).symm⟩
    have hbn : ∀ r : Fin 3, ∃ a b : Nat, a < L.length ∧ b < L.length ∧
        ∀ x, ((L.map (fun f => f x)).getD a false && (L.map (fun f => f x)).getD b false) = pBN (mkE h r) x := by
      intro r
      rcases hidx_of (pBit (mkE h r).1) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))))) with ⟨a, ha, hfa⟩
      rcases hidx_of (pXor (mkE h r)) (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, mkE_mem_pEdges h r, rfl⟩))) with ⟨b, hb, hfb⟩
      exact ⟨a, b, ha, hb, fun x => by rw [hfa, hfb]; exact (bool_bn_eq_bit_xor _ _).symm⟩
    have hnb : ∀ r : Fin 3, ∃ a b : Nat, a < L.length ∧ b < L.length ∧
        ∀ x, ((L.map (fun f => f x)).getD a false && (L.map (fun f => f x)).getD b false) = pNB (mkE h r) x := by
      intro r
      rcases hidx_of (pBit (mkE h r).2) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))))) with ⟨a, ha, hfa⟩
      rcases hidx_of (pXor (mkE h r)) (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, mkE_mem_pEdges h r, rfl⟩))) with ⟨b, hb, hfb⟩
      exact ⟨a, b, ha, hb, fun x => by rw [hfa, hfb]; exact (bool_nb_eq_bit_xor _ _).symm⟩
    fin_cases m
    · exact hnn ⟨0, by omega⟩
    · exact hnn ⟨1, by omega⟩
    · exact hnn ⟨2, by omega⟩
    · exact hbn ⟨0, by omega⟩
    · exact hbn ⟨1, by omega⟩
    · exact hbn ⟨2, by omega⟩
    · exact hnb ⟨0, by omega⟩
    · exact hnb ⟨1, by omega⟩
    · exact hnb ⟨2, by omega⟩
  -- For any single q0 ∈ Fin k × Fin 9, we can build a circuit of size 9*k - 1 computing ALL q ≠ q0!
  have hskip1 : ∀ q0 : Fin k × Fin 9,
      ∃ C : Circuit, Monotone2 C ∧ ReadsBack L.length C ∧ C.output < L.length + C.size ∧
        C.size = 9 * k - 1 ∧
        (∀ v : Vtx k, ∃ j < L.length + C.size, ∀ x, (C.wires (L.map (fun g => g x))).getD j false = pNeg v x) ∧
        (∀ q : Fin k × Fin 9, q ≠ q0 → ∃ j < L.length + C.size,
          ∀ x, (C.wires (L.map (fun g => g x))).getD j false = eFn q x) := by
    intro q0
    let rem : List (Fin k × Fin 9) := (Finset.univ.erase q0).toList
    have hrem_len : rem.length = 9 * k - 1 := by
      simp [rem, Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ q0), Nat.mul_comm]
    let gs : List Gate := rem.map (fun q =>
      let h := heGate q
      ⟨GateOp.and, [h.choose, h.choose_spec.choose]⟩)
    let C : Circuit := ⟨gs, 0⟩
    have hCsz : C.size = 9 * k - 1 := by simp [C, Circuit.size, gs, hrem_len]
    have hM : Monotone2 C := by
      intro g hg; simp only [C, gs, List.mem_map] at hg
      rcases hg with ⟨q, _, rfl⟩; exact ⟨by simp, by simp⟩
    have hB : ReadsBack L.length C := by
      intro j hj idx hidx
      have hj' : j < rem.length := by simpa [C, gs] using hj
      have hgd : gateAt C j =
          ⟨GateOp.and, [(heGate rem[j]).choose, (heGate rem[j]).choose_spec.choose]⟩ := by
        dsimp only [gateAt, C, gs]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
      rw [hgd] at hidx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hidx
      rcases hidx with rfl | rfl
      · exact lt_of_lt_of_le (heGate rem[j]).choose_spec.choose_spec.1 (Nat.le_add_right _ _)
      · exact lt_of_lt_of_le (heGate rem[j]).choose_spec.choose_spec.2.1 (Nat.le_add_right _ _)
    refine ⟨C, hM, hB, by dsimp [C]; omega, hCsz, ?_, ?_⟩
    · intro v
      rcases hidx_of (pNeg v) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)) with ⟨i, hi, hfi⟩
      exact ⟨i, by omega, fun x => by rw [wires_input_getD C _ i (by simp; exact hi), hfi]⟩
    · intro q hq
      have hq_mem : q ∈ rem := Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hq, Finset.mem_univ _⟩)
      rcases List.mem_iff_getElem.mp hq_mem with ⟨idx, hidx, hqeq⟩
      have hjC : idx < C.size := by simp [C, Circuit.size, gs]; exact hidx
      refine ⟨L.length + idx, by omega, fun x => ?_⟩
      rw [wires_gate_getD C L.length hB (L.map (fun g => g x)) (by simp) idx hjC]
      have hge : C.gates[idx]'hjC = ⟨GateOp.and, [(heGate q).choose, (heGate q).choose_spec.choose]⟩ := by
        simp [C, gs, hqeq]
      rw [hge]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
      rw [wires_input_getD C _ _ (by rw [List.length_map]; exact (heGate q).choose_spec.choose_spec.1),
          wires_input_getD C _ _ (by rw [List.length_map]; exact (heGate q).choose_spec.choose_spec.2.1)]
      exact (heGate q).choose_spec.choose_spec.2.2 x
  -- Any collision between q1 ≠ q2 or between q0 and g ∈ pRaw k contradicts hkeeps S (9*k - 1)!
  have hS_card : S.card = 4 * k := by simp [S]
  have hno_dup : ∀ q1 q2 : Fin k × Fin 9, q1 ≠ q2 → ∃ x ∈ A, eFn q1 x ≠ eFn q2 x := by
    intro q1 q2 hne
    by_contra hall; push Not at hall
    rcases hskip1 q1 with ⟨C, hM, hB, hout, hsz, hnegC, heC⟩
    rcases heC q2 (Ne.symm hne) with ⟨j2, hj2, hfj2⟩
    have hcov : ∀ f ∈ pNeed k, ∃ j < L.length + C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x := by
      intro f hf
      simp only [pNeed, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
      rcases hf with ((⟨v, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
      · rcases hnegC v with ⟨j, hj, hfj⟩; exact ⟨j, hj, fun x _ => hfj x⟩
      · rcases mem_pEdges_exists he with ⟨h, r, rfl⟩
        let q : Fin k × Fin 9 := (h, ⟨r.val, by omega⟩)
        have hq : eFn q = pNN (mkE h r) := by fin_cases r <;> rfl
        rw [← hq]; by_cases hqq : q = q1
        · subst hqq; exact ⟨j2, hj2, fun x hxA => (hfj2 x).trans (hall x hxA).symm⟩
        · rcases heC q hqq with ⟨j, hj, hfj⟩; exact ⟨j, hj, fun x _ => hfj x⟩
      · rcases mem_pEdges_exists he with ⟨h, r, rfl⟩
        let q : Fin k × Fin 9 := (h, ⟨r.val + 3, by omega⟩)
        have hq : eFn q = pBN (mkE h r) := by fin_cases r <;> rfl
        rw [← hq]; by_cases hqq : q = q1
        · subst hqq; exact ⟨j2, hj2, fun x hxA => (hfj2 x).trans (hall x hxA).symm⟩
        · rcases heC q hqq with ⟨j, hj, hfj⟩; exact ⟨j, hj, fun x _ => hfj x⟩
      · rcases mem_pEdges_exists he with ⟨h, r, rfl⟩
        let q : Fin k × Fin 9 := (h, ⟨r.val + 6, by omega⟩)
        have hq : eFn q = pNB (mkE h r) := by fin_cases r <;> rfl
        rw [← hq]; by_cases hqq : q = q1
        · subst hqq; exact ⟨j2, hj2, fun x hxA => (hfj2 x).trans (hall x hxA).symm⟩
        · rcases heC q hqq with ⟨j, hj, hfj⟩; exact ⟨j, hj, fun x _ => hfj x⟩
    have hbad := (hkeeps S (9 * k - 1) L hL_mem).mp ⟨C, hM, hB, hout, le_of_eq hsz, hcov⟩
    rw [hS_card] at hbad; omega
  have hno_raw : ∀ q0 : Fin k × Fin 9, ∀ g ∈ pRaw k, ∃ x ∈ A, eFn q0 x ≠ g x := by
    intro q0 g hg
    by_contra hall; push Not at hall
    rcases hskip1 q0 with ⟨C, hM, hB, hout, hsz, hnegC, heC⟩
    rcases hidx_of g (Finset.mem_union_left _ hg) with ⟨ig, hig, hfg⟩
    have hcov : ∀ f ∈ pNeed k, ∃ j < L.length + C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x := by
      intro f hf
      simp only [pNeed, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
      rcases hf with ((⟨v, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
      · rcases hnegC v with ⟨j, hj, hfj⟩; exact ⟨j, hj, fun x _ => hfj x⟩
      · rcases mem_pEdges_exists he with ⟨h, r, rfl⟩
        let q : Fin k × Fin 9 := (h, ⟨r.val, by omega⟩)
        have hq : eFn q = pNN (mkE h r) := by fin_cases r <;> rfl
        rw [← hq]; by_cases hqq : q = q0
        · subst hqq; exact ⟨ig, by omega, fun x hxA => by rw [wires_input_getD C _ ig (by simp; exact hig), hfg, ← hall x hxA]⟩
        · rcases heC q hqq with ⟨j, hj, hfj⟩; exact ⟨j, hj, fun x _ => hfj x⟩
      · rcases mem_pEdges_exists he with ⟨h, r, rfl⟩
        let q : Fin k × Fin 9 := (h, ⟨r.val + 3, by omega⟩)
        have hq : eFn q = pBN (mkE h r) := by fin_cases r <;> rfl
        rw [← hq]; by_cases hqq : q = q0
        · subst hqq; exact ⟨ig, by omega, fun x hxA => by rw [wires_input_getD C _ ig (by simp; exact hig), hfg, ← hall x hxA]⟩
        · rcases heC q hqq with ⟨j, hj, hfj⟩; exact ⟨j, hj, fun x _ => hfj x⟩
      · rcases mem_pEdges_exists he with ⟨h, r, rfl⟩
        let q : Fin k × Fin 9 := (h, ⟨r.val + 6, by omega⟩)
        have hq : eFn q = pNB (mkE h r) := by fin_cases r <;> rfl
        rw [← hq]; by_cases hqq : q = q0
        · subst hqq; exact ⟨ig, by omega, fun x hxA => by rw [wires_input_getD C _ ig (by simp; exact hig), hfg, ← hall x hxA]⟩
        · rcases heC q hqq with ⟨j, hj, hfj⟩; exact ⟨j, hj, fun x _ => hfj x⟩
    have hbad := (hkeeps S (9 * k - 1) L hL_mem).mp ⟨C, hM, hB, hout, le_of_eq hsz, hcov⟩
    rw [hS_card] at hbad; omega
  -- Deduce (1a), (1b), (1c), (1d) from hno_dup and hno_raw!
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e1 e2 he1 he2 hall
    rcases mem_pEdges_exists he1 with ⟨h1, r1, rfl⟩
    rcases mem_pEdges_exists he2 with ⟨h2, r2, rfl⟩
    by_contra hne
    have hqne : ((h1, ⟨r1.val + 3, by omega⟩) : Fin k × Fin 9) ≠ (h2, ⟨r2.val + 3, by omega⟩) := by
      intro hEq; apply hne
      have h1' : h1 = h2 := congrArg Prod.fst hEq
      have h2' : r1 = r2 := Fin.ext (by have := congrArg (fun p => p.2.val) hEq; dsimp at this; omega)
      rw [h1', h2']
    rcases hno_dup _ _ hqne with ⟨x, hxA, hdiff⟩
    have hf1 : eFn (h1, ⟨r1.val + 3, by omega⟩) = pBN (mkE h1 r1) := by fin_cases r1 <;> rfl
    have hf2 : eFn (h2, ⟨r2.val + 3, by omega⟩) = pBN (mkE h2 r2) := by fin_cases r2 <;> rfl
    rw [hf1, hf2] at hdiff; exact hdiff (hall x hxA)
  · intro e1 e2 he1 he2 hall
    rcases mem_pEdges_exists he1 with ⟨h1, r1, rfl⟩
    rcases mem_pEdges_exists he2 with ⟨h2, r2, rfl⟩
    by_contra hne
    have hqne : ((h1, ⟨r1.val + 6, by omega⟩) : Fin k × Fin 9) ≠ (h2, ⟨r2.val + 6, by omega⟩) := by
      intro hEq; apply hne
      have h1' : h1 = h2 := congrArg Prod.fst hEq
      have h2' : r1 = r2 := Fin.ext (by have := congrArg (fun p => p.2.val) hEq; dsimp at this; omega)
      rw [h1', h2']
    rcases hno_dup _ _ hqne with ⟨x, hxA, hdiff⟩
    have hf1 : eFn (h1, ⟨r1.val + 6, by omega⟩) = pNB (mkE h1 r1) := by fin_cases r1 <;> rfl
    have hf2 : eFn (h2, ⟨r2.val + 6, by omega⟩) = pNB (mkE h2 r2) := by fin_cases r2 <;> rfl
    rw [hf1, hf2] at hdiff; exact hdiff (hall x hxA)
  · intro e1 e2 he1 he2
    rcases mem_pEdges_exists he1 with ⟨h1, r1, rfl⟩
    rcases mem_pEdges_exists he2 with ⟨h2, r2, rfl⟩
    have hqne : ((h1, ⟨r1.val + 3, by omega⟩) : Fin k × Fin 9) ≠ (h2, ⟨r2.val + 6, by omega⟩) := by
      intro hEq; have := congrArg (fun p => p.2.val) hEq; dsimp at this; omega
    rcases hno_dup _ _ hqne with ⟨x, hxA, hdiff⟩
    have hf1 : eFn (h1, ⟨r1.val + 3, by omega⟩) = pBN (mkE h1 r1) := by fin_cases r1 <;> rfl
    have hf2 : eFn (h2, ⟨r2.val + 6, by omega⟩) = pNB (mkE h2 r2) := by fin_cases r2 <;> rfl
    rw [hf1, hf2] at hdiff; exact ⟨x, hxA, hdiff⟩
  · intro e he g hg
    rcases mem_pEdges_exists he with ⟨h, r, rfl⟩
    constructor
    · rcases hno_raw (h, ⟨r.val + 3, by omega⟩) g hg with ⟨x, hxA, hdiff⟩
      have hf : eFn (h, ⟨r.val + 3, by omega⟩) = pBN (mkE h r) := by fin_cases r <;> rfl
      rw [hf] at hdiff; exact ⟨x, hxA, hdiff⟩
    · rcases hno_raw (h, ⟨r.val + 6, by omega⟩) g hg with ⟨x, hxA, hdiff⟩
      have hf : eFn (h, ⟨r.val + 6, by omega⟩) = pNB (mkE h r) := by fin_cases r <;> rfl
      rw [hf] at hdiff; exact ⟨x, hxA, hdiff⟩
  · -- (2): pNeg v0 ≠ pNeg v2 on A, using S' = Finset.univ.erase v0 (size 4k - 1, budget 9k + 1)!
    by_contra hall; push Not at hall
    let v0 : Vtx k := mkV ⟨0, hk⟩ ⟨0, by omega⟩
    let v2 : Vtx k := mkV ⟨0, hk⟩ ⟨2, by omega⟩
    let S' : St k := Finset.univ.erase v0
    let L' : List (St k → Bool) := (pRaw k ∪ S'.image (@pNeg k)).toList
    have hL'_mem : ∀ g, g ∈ L' ↔ g ∈ pRaw k ∪ S'.image (@pNeg k) := fun g => Finset.mem_toList
    have hidx' : ∀ g : St k → Bool, g ∈ pRaw k ∪ S'.image (@pNeg k) →
        ∃ i < L'.length, ∀ x : St k, (L'.map (fun f => f x)).getD i false = g x := by
      intro g hg
      rcases List.mem_iff_getElem.mp ((hL'_mem g).mpr hg) with ⟨i, hi, hgi⟩
      refine ⟨i, hi, fun x => ?_⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
        Option.map_some, Option.getD_some, hgi]
    have hL'_pos : 0 < L'.length := by
      rcases hidx' (fun _ => false) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (by simp))))) with ⟨i, hi, _⟩
      omega
    -- Every edge-need function `q ∈ Fin k × Fin 9` can be built in 1 AND gate from L'!
    -- (Note: for pNN e, if e.1 ≠ v0 use pNeg e.1 ∧ pSame e; if e.1 = v0 then e.2 = v1 ≠ v0, use pNeg e.2 ∧ pSame e!)
    have heGate' : ∀ q : Fin k × Fin 9, ∃ a b : Nat, a < L'.length ∧ b < L'.length ∧
        ∀ x : St k, ((L'.map (fun f => f x)).getD a false && (L'.map (fun f => f x)).getD b false) = eFn q x := by
      intro ⟨h, m⟩
      have hnn : ∀ r : Fin 3, ∃ a b : Nat, a < L'.length ∧ b < L'.length ∧
          ∀ x, ((L'.map (fun f => f x)).getD a false && (L'.map (fun f => f x)).getD b false) = pNN (mkE h r) x := by
        intro r
        have hv2_ne : (mkE h r).2 ≠ v0 := by intro he; have := congrArg Fin.val he; dsimp [mkE, v0, mkV] at this; omega
        have hv2S : (mkE h r).2 ∈ S' := Finset.mem_erase.mpr ⟨hv2_ne, Finset.mem_univ _⟩
        rcases hidx' (pNeg (mkE h r).2) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hv2S, rfl⟩)) with ⟨a, ha, hfa⟩
        rcases hidx' (pSame (mkE h r)) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, mkE_mem_pEdges h r, rfl⟩)))) with ⟨b, hb, hfb⟩
        exact ⟨a, b, ha, hb, fun x => by rw [hfa, hfb]; exact (bool_nn_eq_neg_right _ _).symm⟩
      have hbn : ∀ r : Fin 3, ∃ a b : Nat, a < L'.length ∧ b < L'.length ∧
          ∀ x, ((L'.map (fun f => f x)).getD a false && (L'.map (fun f => f x)).getD b false) = pBN (mkE h r) x := by
        intro r
        rcases hidx' (pBit (mkE h r).1) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))))) with ⟨a, ha, hfa⟩
        rcases hidx' (pXor (mkE h r)) (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, mkE_mem_pEdges h r, rfl⟩))) with ⟨b, hb, hfb⟩
        exact ⟨a, b, ha, hb, fun x => by rw [hfa, hfb]; exact (bool_bn_eq_bit_xor _ _).symm⟩
      have hnb : ∀ r : Fin 3, ∃ a b : Nat, a < L'.length ∧ b < L'.length ∧
          ∀ x, ((L'.map (fun f => f x)).getD a false && (L'.map (fun f => f x)).getD b false) = pNB (mkE h r) x := by
        intro r
        rcases hidx' (pBit (mkE h r).2) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))))) with ⟨a, ha, hfa⟩
        rcases hidx' (pXor (mkE h r)) (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, mkE_mem_pEdges h r, rfl⟩))) with ⟨b, hb, hfb⟩
        exact ⟨a, b, ha, hb, fun x => by rw [hfa, hfb]; exact (bool_nb_eq_bit_xor _ _).symm⟩
      fin_cases m
      · exact hnn ⟨0, by omega⟩
      · exact hnn ⟨1, by omega⟩
      · exact hnn ⟨2, by omega⟩
      · exact hbn ⟨0, by omega⟩
      · exact hbn ⟨1, by omega⟩
      · exact hbn ⟨2, by omega⟩
      · exact hnb ⟨0, by omega⟩
      · exact hnb ⟨1, by omega⟩
      · exact hnb ⟨2, by omega⟩
    let allQ : List (Fin k × Fin 9) := (Finset.univ : Finset (Fin k × Fin 9)).toList
    have hallQ_len : allQ.length = 9 * k := by simp [allQ, Finset.length_toList, Nat.mul_comm]
    let gs' : List Gate := allQ.map (fun q =>
      let h := heGate' q
      ⟨GateOp.and, [h.choose, h.choose_spec.choose]⟩)
    let C' : Circuit := ⟨gs', 0⟩
    have hC'sz : C'.size = 9 * k := by simp [C', Circuit.size, gs', hallQ_len]
    have hM' : Monotone2 C' := by
      intro g hg; simp only [C', gs', List.mem_map] at hg
      rcases hg with ⟨q, _, rfl⟩; exact ⟨by simp, by simp⟩
    have hB' : ReadsBack L'.length C' := by
      intro j hj idx hidx
      have hj' : j < allQ.length := by simpa [C', gs'] using hj
      have hgd : gateAt C' j =
          ⟨GateOp.and, [(heGate' allQ[j]).choose, (heGate' allQ[j]).choose_spec.choose]⟩ := by
        dsimp only [gateAt, C', gs']; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
      rw [hgd] at hidx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hidx
      rcases hidx with rfl | rfl
      · exact lt_of_lt_of_le (heGate' allQ[j]).choose_spec.choose_spec.1 (Nat.le_add_right _ _)
      · exact lt_of_lt_of_le (heGate' allQ[j]).choose_spec.choose_spec.2.1 (Nat.le_add_right _ _)
    have hv2S : v2 ∈ S' := Finset.mem_erase.mpr ⟨by intro he; have := congrArg Fin.val he; dsimp [v0, v2, mkV] at this; omega, Finset.mem_univ _⟩
    have hcov' : ∀ f ∈ pNeed k, ∃ j < L'.length + C'.size,
        ∀ x ∈ A, (C'.wires (L'.map (fun g => g x))).getD j false = f x := by
      intro f hf
      simp only [pNeed, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
      rcases hf with ((⟨v, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
      · by_cases hv : v = v0
        · subst hv
          rcases hidx' (pNeg v2) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v2, hv2S, rfl⟩)) with ⟨i, hi, hfi⟩
          exact ⟨i, by omega, fun x hxA => by rw [wires_input_getD C' _ i (by simp; exact hi), hfi, ← hall x hxA]⟩
        · have hvS : v ∈ S' := Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩
          rcases hidx' (pNeg v) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hvS, rfl⟩)) with ⟨i, hi, hfi⟩
          exact ⟨i, by omega, fun x _ => by rw [wires_input_getD C' _ i (by simp; exact hi), hfi]⟩
      · rcases mem_pEdges_exists he with ⟨h, r, rfl⟩
        let q : Fin k × Fin 9 := (h, ⟨r.val, by omega⟩)
        have hq : eFn q = pNN (mkE h r) := by fin_cases r <;> rfl
        have hq_mem : q ∈ allQ := Finset.mem_toList.mpr (Finset.mem_univ _)
        rcases List.mem_iff_getElem.mp hq_mem with ⟨idx, hidx, hqeq⟩
        have hjC : idx < C'.size := by simp [C', Circuit.size, gs']; exact hidx
        refine ⟨L'.length + idx, by omega, fun x _ => ?_⟩
        rw [wires_gate_getD C' L'.length hB' (L'.map (fun g => g x)) (by simp) idx hjC]
        have hge : C'.gates[idx]'hjC = ⟨GateOp.and, [(heGate' q).choose, (heGate' q).choose_spec.choose]⟩ := by
          simp [C', gs', hqeq]
        rw [hge]; simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
        rw [wires_input_getD C' _ _ (by rw [List.length_map]; exact (heGate' q).choose_spec.choose_spec.1),
            wires_input_getD C' _ _ (by rw [List.length_map]; exact (heGate' q).choose_spec.choose_spec.2.1),
            (heGate' q).choose_spec.choose_spec.2.2 x, hq]
      · rcases mem_pEdges_exists he with ⟨h, r, rfl⟩
        let q : Fin k × Fin 9 := (h, ⟨r.val + 3, by omega⟩)
        have hq : eFn q = pBN (mkE h r) := by fin_cases r <;> rfl
        have hq_mem : q ∈ allQ := Finset.mem_toList.mpr (Finset.mem_univ _)
        rcases List.mem_iff_getElem.mp hq_mem with ⟨idx, hidx, hqeq⟩
        have hjC : idx < C'.size := by simp [C', Circuit.size, gs']; exact hidx
        refine ⟨L'.length + idx, by omega, fun x _ => ?_⟩
        rw [wires_gate_getD C' L'.length hB' (L'.map (fun g => g x)) (by simp) idx hjC]
        have hge : C'.gates[idx]'hjC = ⟨GateOp.and, [(heGate' q).choose, (heGate' q).choose_spec.choose]⟩ := by
          simp [C', gs', hqeq]
        rw [hge]; simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
        rw [wires_input_getD C' _ _ (by rw [List.length_map]; exact (heGate' q).choose_spec.choose_spec.1),
            wires_input_getD C' _ _ (by rw [List.length_map]; exact (heGate' q).choose_spec.choose_spec.2.1),
            (heGate' q).choose_spec.choose_spec.2.2 x, hq]
      · rcases mem_pEdges_exists he with ⟨h, r, rfl⟩
        let q : Fin k × Fin 9 := (h, ⟨r.val + 6, by omega⟩)
        have hq : eFn q = pNB (mkE h r) := by fin_cases r <;> rfl
        have hq_mem : q ∈ allQ := Finset.mem_toList.mpr (Finset.mem_univ _)
        rcases List.mem_iff_getElem.mp hq_mem with ⟨idx, hidx, hqeq⟩
        have hjC : idx < C'.size := by simp [C', Circuit.size, gs']; exact hidx
        refine ⟨L'.length + idx, by omega, fun x _ => ?_⟩
        rw [wires_gate_getD C' L'.length hB' (L'.map (fun g => g x)) (by simp) idx hjC]
        have hge : C'.gates[idx]'hjC = ⟨GateOp.and, [(heGate' q).choose, (heGate' q).choose_spec.choose]⟩ := by
          simp [C', gs', hqeq]
        rw [hge]; simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
        rw [wires_input_getD C' _ _ (by rw [List.length_map]; exact (heGate' q).choose_spec.choose_spec.1),
            wires_input_getD C' _ _ (by rw [List.length_map]; exact (heGate' q).choose_spec.choose_spec.2.1),
            (heGate' q).choose_spec.choose_spec.2.2 x, hq]
    have hbad := (hkeeps S' (9 * k) L' hL'_mem).mp ⟨C', hM', hB', by dsimp [C']; omega, le_of_eq hC'sz, hcov'⟩
    have hS'card : S'.card = 4 * k - 1 := by simp [S', Finset.card_erase_of_mem (Finset.mem_univ _)]
    rw [hS'card] at hbad; omega

-- Step 4C: Flip-involution component bound -> 6*k + 6 ≤ 2^spare!
private lemma lower_bound_main {k spare : Nat} (hk : 0 < k) (A : Finset (St k)) (hA : A.card ≤ k + spare)
    (hkeeps_raw : ∀ (S : St k) (p : Nat) (L : List (St k → Bool)),
      (∀ g, g ∈ L ↔ g ∈ pRaw k ∨ ∃ v ∈ S, pNeg v = g) →
      ((∃ C : Circuit, Monotone2 C ∧ ReadsBack L.length C ∧ C.output < L.length + C.size ∧
        C.size ≤ p ∧ ∀ f ∈ pNeed k, ∃ j < L.length + C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      ((∀ h : Fin k, ∃ v ∈ S, v.val / 4 = h.val) ∧ 13 * k - S.card ≤ p))) :
    6 * k + 6 ≤ 2 ^ spare := by
  classical
  have hkeeps : ∀ (S : St k) (p : Nat) (L : List (St k → Bool)),
      (∀ g, g ∈ L ↔ g ∈ pRaw k ∪ S.image (@pNeg k)) →
      ((∃ C : Circuit, Monotone2 C ∧ ReadsBack L.length C ∧ C.output < L.length + C.size ∧
        C.size ≤ p ∧ ∀ f ∈ pNeed k, ∃ j < L.length + C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      ((∀ h : Fin k, ∃ v ∈ S, v.val / 4 = h.val) ∧ 13 * k - S.card ≤ p)) := by
    intro S p L hL
    refine hkeeps_raw S p L (fun g => ?_)
    rw [hL g, Finset.mem_union, Finset.mem_image]
  have hedge := keeps_implies_edge A hkeeps
  let xE : Fin k → {a : St k // a ∈ A} := fun h => ⟨(hedge h).choose, (hedge h).choose_spec.1⟩
  let yE : Fin k → {a : St k // a ∈ A} := fun h => ⟨(hedge h).choose_spec.2.choose, (hedge h).choose_spec.2.choose_spec.1⟩
  have hxE_in : ∀ (h : Fin k) (v : Vtx k), v.val / 4 = h.val → v ∉ (xE h).1 ∧ v ∈ (yE h).1 :=
    fun h => (hedge h).choose_spec.2.choose_spec.2.1
  have hxy_out : ∀ (h : Fin k) (v : Vtx k), v.val / 4 ≠ h.val → (v ∈ (xE h).1 ↔ v ∈ (yE h).1) :=
    fun h => (hedge h).choose_spec.2.choose_spec.2.2
  -- Good m := {f : A → Bool | ∀ h < m, f (xE h) = f (yE h)}
  let Good : Nat → Finset ({a : St k // a ∈ A} → Bool) := fun m =>
    Finset.univ.filter (fun f => ∀ h : Fin k, h.val < m → f (xE h) = f (yE h))
  have hGood_step : ∀ m < k, 2 * (Good (m + 1)).card = (Good m).card := by
    intro m hm
    let hm_fin : Fin k := ⟨m, hm⟩
    let vm : Vtx k := mkV hm_fin ⟨0, by omega⟩
    let flip : ({a : St k // a ∈ A} → Bool) → ({a : St k // a ∈ A} → Bool) :=
      fun f a => if vm ∈ a.1 then !(f a) else f a
    have hflip_invol : ∀ f, flip (flip f) = f := fun f => by
      funext a; dsimp only [flip]; split_ifs <;> simp
    have hflip_pres : ∀ f, f ∈ Good m → flip f ∈ Good m := by
      intro f hf
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      intro h hh
      dsimp only [flip]
      have hne : vm.val / 4 ≠ h.val := by dsimp [vm, mkV, hm_fin]; omega
      have hiff := hxy_out h vm hne
      by_cases h1 : vm ∈ (xE h).1
      · rw [if_pos h1, if_pos (hiff.mp h1), hf h hh]
      · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mpr h2)), hf h hh]
    have hflip_swap : ∀ f ∈ Good m, (f ∈ Good (m + 1) ↔ flip f ∉ Good (m + 1)) := by
      intro f hf
      have hfm : ∀ h : Fin k, h.val < m → f (xE h) = f (yE h) :=
        (Finset.mem_filter.mp hf).2
      have hffm : ∀ h : Fin k, h.val < m → flip f (xE h) = flip f (yE h) :=
        (Finset.mem_filter.mp (hflip_pres f hf)).2
      have hxm : vm ∉ (xE hm_fin).1 := (hxE_in hm_fin vm (by dsimp [vm, mkV, hm_fin]; omega)).1
      have hym : vm ∈ (yE hm_fin).1 := (hxE_in hm_fin vm (by dsimp [vm, mkV, hm_fin]; omega)).2
      have hfx : flip f (xE hm_fin) = f (xE hm_fin) := by dsimp [flip]; rw [if_neg hxm]
      have hfy : flip f (yE hm_fin) = !(f (yE hm_fin)) := by dsimp [flip]; rw [if_pos hym]
      have hmem_iff : ∀ g ∈ Good m, g ∈ Good (m + 1) ↔ g (xE hm_fin) = g (yE hm_fin) := by
        intro g hg
        simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        constructor
        · intro h1; exact h1 hm_fin (by dsimp [hm_fin]; omega)
        · intro h1 h hh
          by_cases hlt : h.val < m
          · exact hg h hlt
          · have heq : h = hm_fin := Fin.ext (by dsimp [hm_fin]; omega)
            rwa [heq]
      rw [hmem_iff f hf, hmem_iff (flip f) (hflip_pres f hf), hfx, hfy]
      cases f (xE hm_fin) <;> cases f (yE hm_fin) <;> simp
    have hsub : Good (m + 1) ⊆ Good m := fun f hf => by
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      intro h hh; exact hf h (by omega)
    have hcard_eq : (Good (m + 1)).card = (Good m \ Good (m + 1)).card := by
      refine Finset.card_bij (fun f _ => flip f) ?_ ?_ ?_
      · intro f hf
        exact Finset.mem_sdiff.mpr ⟨hflip_pres f (hsub hf), (hflip_swap f (hsub hf)).mp hf⟩
      · intro f1 _ f2 _ hEq
        have := congrArg flip hEq; rwa [hflip_invol, hflip_invol] at this
      · intro g hg
        have hgm := (Finset.mem_sdiff.mp hg).1
        have hgn := (Finset.mem_sdiff.mp hg).2
        refine ⟨flip g, ?_, hflip_invol g⟩
        by_contra hnot
        have := (hflip_swap (flip g) (hflip_pres g hgm)).mpr (by rw [hflip_invol]; exact hgn)
        exact hnot this
    have hpart : (Good m).card = (Good (m + 1)).card + (Good m \ Good (m + 1)).card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
    omega
  have hGood_pow : ∀ m ≤ k, 2 ^ m * (Good m).card = 2 ^ A.card := by
    intro m
    induction m with
    | zero =>
      intro _
      have hG0 : Good 0 = Finset.univ := by ext f; simp [Good]
      rw [hG0, pow_zero, one_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hGood_step m hm
      calc 2 ^ (m + 1) * (Good (m + 1)).card = 2 ^ m * (2 * (Good (m + 1)).card) := by ring
        _ = 2 ^ m * (Good m).card := by rw [h2]
        _ = 2 ^ A.card := h1
  have hGood_le : (Good k).card ≤ 2 ^ spare := by
    have h1 := hGood_pow k le_rfl
    have h2 : 2 ^ A.card ≤ 2 ^ (k + spare) := Nat.pow_le_pow_right (by omega) hA
    rw [pow_add] at h2
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    nlinarith
  -- Construct 6*k + 6 distinct elements in Good k!
  rcases keeps_implies_bn_nb_distinct hk A hkeeps with ⟨hbn_inj, hnb_inj, hbn_nb, hbn_raw, hneg02⟩
  let res : (St k → Bool) → ({a : St k // a ∈ A} → Bool) := fun f a => f a.1
  let e0 : Vtx k × Vtx k := mkE ⟨0, hk⟩ ⟨0, by omega⟩
  let e1 : Vtx k × Vtx k := mkE ⟨0, hk⟩ ⟨1, by omega⟩
  let S_bn : Finset ({a : St k // a ∈ A} → Bool) := (pEdges k).image (fun e => res (pBN e))
  let S_nb : Finset ({a : St k // a ∈ A} → Bool) := (pEdges k).image (fun e => res (pNB e))
  let S_raw6 : Finset ({a : St k // a ∈ A} → Bool) :=
    {res (fun _ => false), res (fun _ => true), res (pXor e0), res (pXor e1), res (pSame e0), res (pSame e1)}
  have hS_bn_sub : S_bn ⊆ Good k := by
    intro g hg; rcases Finset.mem_image.mp hg with ⟨e, he, rfl⟩
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h _; dsimp only [res, pBN, pBit, pNeg]
    rcases mem_pEdges_exists he with ⟨he_h, r, rfl⟩
    by_cases hh : he_h = h
    · subst hh
      have h1 := hxE_in he_h (mkE he_h r).1 (by dsimp [mkE]; omega)
      have h2 := hxE_in he_h (mkE he_h r).2 (by dsimp [mkE]; omega)
      simp [h1.1, h1.2, h2.1, h2.2]
    · have hne1 : (mkE he_h r).1.val / 4 ≠ h.val := by dsimp [mkE]; intro hEq; exact hh (Fin.ext (by omega))
      have hne2 : (mkE he_h r).2.val / 4 ≠ h.val := by dsimp [mkE]; intro hEq; exact hh (Fin.ext (by omega))
      simp [hxy_out h _ hne1, hxy_out h _ hne2]
  have hS_nb_sub : S_nb ⊆ Good k := by
    intro g hg; rcases Finset.mem_image.mp hg with ⟨e, he, rfl⟩
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h _; dsimp only [res, pNB, pBit, pNeg]
    rcases mem_pEdges_exists he with ⟨he_h, r, rfl⟩
    by_cases hh : he_h = h
    · subst hh
      have h1 := hxE_in he_h (mkE he_h r).1 (by dsimp [mkE]; omega)
      have h2 := hxE_in he_h (mkE he_h r).2 (by dsimp [mkE]; omega)
      simp [h1.1, h1.2, h2.1, h2.2]
    · have hne1 : (mkE he_h r).1.val / 4 ≠ h.val := by dsimp [mkE]; intro hEq; exact hh (Fin.ext (by omega))
      have hne2 : (mkE he_h r).2.val / 4 ≠ h.val := by dsimp [mkE]; intro hEq; exact hh (Fin.ext (by omega))
      simp [hxy_out h _ hne1, hxy_out h _ hne2]
  have hS_raw6_sub : S_raw6 ⊆ Good k := by
    have hsame_good : ∀ e ∈ pEdges k, res (pSame e) ∈ Good k := by
      intro e he
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
      intro h _; dsimp only [res, pSame, pBit]
      rcases mem_pEdges_exists he with ⟨he_h, r, rfl⟩
      by_cases hh : he_h = h
      · subst hh
        have h1 := hxE_in he_h (mkE he_h r).1 (by dsimp [mkE]; omega)
        have h2 := hxE_in he_h (mkE he_h r).2 (by dsimp [mkE]; omega)
        simp [h1.1, h1.2, h2.1, h2.2]
      · have hne1 : (mkE he_h r).1.val / 4 ≠ h.val := by dsimp [mkE]; intro hEq; exact hh (Fin.ext (by omega))
        have hne2 : (mkE he_h r).2.val / 4 ≠ h.val := by dsimp [mkE]; intro hEq; exact hh (Fin.ext (by omega))
        simp [hxy_out h _ hne1, hxy_out h _ hne2]
    have hxor_good : ∀ e ∈ pEdges k, res (pXor e) ∈ Good k := by
      intro e he
      have hs := (Finset.mem_filter.mp (hsame_good e he)).2
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
      intro h hh
      have hsh : pSame e (xE h).1 = pSame e (yE h).1 := hs h hh
      dsimp only [res, pXor]; rw [hsh]
    intro g hg
    simp only [S_raw6, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [Good, res]
    · simp [Good, res]
    · exact hxor_good e0 (mkE_mem_pEdges _ _)
    · exact hxor_good e1 (mkE_mem_pEdges _ _)
    · exact hsame_good e0 (mkE_mem_pEdges _ _)
    · exact hsame_good e1 (mkE_mem_pEdges _ _)
  -- Cardinalities and disjointness!
  have hpEdges_card : (pEdges k).card = 3 * k := by
    have hEq : pEdges k = Finset.univ.image (fun p : Fin k × Fin 3 => mkE p.1 p.2) := by
      ext e; simp only [Finset.mem_image, Finset.mem_univ, true_and]; constructor
      · intro he; rcases mem_pEdges_exists he with ⟨h, r, rfl⟩; exact ⟨(h, r), rfl⟩
      · rintro ⟨⟨h, r⟩, rfl⟩; exact mkE_mem_pEdges h r
    rw [hEq, Finset.card_image_of_injective]
    · simp [Nat.mul_comm]
    · intro ⟨h1, r1⟩ ⟨h2, r2⟩ hEq'
      have h1' : 4 * h1.val + r1.val = 4 * h2.val + r2.val := congrArg (fun p => p.1.val) hEq'
      have hr1 := r1.isLt; have hr2 := r2.isLt
      exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
  have hS_bn_card : S_bn.card = 3 * k := by
    rw [Finset.card_image_of_injOn (fun e1 he1 e2 he2 hEq => hbn_inj e1 e2 he1 he2 (fun x hx => congrFun hEq ⟨x, hx⟩)), hpEdges_card]
  have hS_nb_card : S_nb.card = 3 * k := by
    rw [Finset.card_image_of_injOn (fun e1 he1 e2 he2 hEq => hnb_inj e1 e2 he1 he2 (fun x hx => congrFun hEq ⟨x, hx⟩)), hpEdges_card]
  have hdisj_bn_nb : Disjoint S_bn S_nb := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    rcases Finset.mem_image.mp hg1 with ⟨e1, he1, rfl⟩
    rcases Finset.mem_image.mp hg2 with ⟨e2, he2, hEq⟩
    rcases hbn_nb e1 e2 he1 he2 with ⟨x, hxA, hdiff⟩
    exact hdiff (congrFun hEq.symm ⟨x, hxA⟩)
  have hf0_raw : (fun _ : St k => false) ∈ pRaw k :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))
  have hf1_raw : (fun _ : St k => true) ∈ pRaw k :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  have hx0_raw : pXor e0 ∈ pRaw k :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e0, mkE_mem_pEdges _ _, rfl⟩)
  have hx1_raw : pXor e1 ∈ pRaw k :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e1, mkE_mem_pEdges _ _, rfl⟩)
  have hs0_raw : pSame e0 ∈ pRaw k :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e0, mkE_mem_pEdges _ _, rfl⟩))
  have hs1_raw : pSame e1 ∈ pRaw k :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e1, mkE_mem_pEdges _ _, rfl⟩))
  have hdisj_raw : Disjoint (S_bn ∪ S_nb) S_raw6 := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    have hraw_g : ∃ f ∈ pRaw k, res f = g := by
      simp only [S_raw6, Finset.mem_insert, Finset.mem_singleton] at hg2
      rcases hg2 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, hf0_raw, rfl⟩
      · exact ⟨_, hf1_raw, rfl⟩
      · exact ⟨_, hx0_raw, rfl⟩
      · exact ⟨_, hx1_raw, rfl⟩
      · exact ⟨_, hs0_raw, rfl⟩
      · exact ⟨_, hs1_raw, rfl⟩
    rcases hraw_g with ⟨f, hf, rfl⟩
    rcases Finset.mem_union.mp hg1 with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨e, he, hEq⟩
      rcases (hbn_raw e he f hf).1 with ⟨x, hxA, hdiff⟩
      exact hdiff (congrFun hEq ⟨x, hxA⟩)
    · rcases Finset.mem_image.mp h2 with ⟨e, he, hEq⟩
      rcases (hbn_raw e he f hf).2 with ⟨x, hxA, hdiff⟩
      exact hdiff (congrFun hEq ⟨x, hxA⟩)
  -- Show |S_raw6| = 6!
  have hS_raw6_card : S_raw6.card = 6 := by
    let x0 := xE ⟨0, hk⟩
    have hx0_0 : (mkV ⟨0, hk⟩ ⟨0, by omega⟩) ∉ x0.1 := (hxE_in ⟨0, hk⟩ (mkV ⟨0, hk⟩ ⟨0, by omega⟩) (by dsimp [mkV])).1
    have hx0_1 : (mkV ⟨0, hk⟩ ⟨1, by omega⟩) ∉ x0.1 := (hxE_in ⟨0, hk⟩ (mkV ⟨0, hk⟩ ⟨1, by omega⟩) (by dsimp [mkV])).1
    have hx0_2 : (mkV ⟨0, hk⟩ ⟨2, by omega⟩) ∉ x0.1 := (hxE_in ⟨0, hk⟩ (mkV ⟨0, hk⟩ ⟨2, by omega⟩) (by dsimp [mkV])).1
    have he01 : e0.1 = mkV ⟨0, hk⟩ ⟨0, by omega⟩ := rfl
    have he02 : e0.2 = mkV ⟨0, hk⟩ ⟨1, by omega⟩ := rfl
    have he11 : e1.1 = mkV ⟨0, hk⟩ ⟨1, by omega⟩ := rfl
    have he12 : e1.2 = mkV ⟨0, hk⟩ ⟨2, by omega⟩ := rfl
    have hx0_x0 : pXor e0 x0.1 = false := by simp only [pXor, pSame, pBit, he01, he02, hx0_0, hx0_1, decide_false]; rfl
    have hx0_x1 : pXor e1 x0.1 = false := by simp only [pXor, pSame, pBit, he11, he12, hx0_1, hx0_2, decide_false]; rfl
    have hx0_s0 : pSame e0 x0.1 = true := by simp only [pSame, pBit, he01, he02, hx0_0, hx0_1, decide_false]; rfl
    have hx0_s1 : pSame e1 x0.1 = true := by simp only [pSame, pBit, he11, he12, hx0_1, hx0_2, decide_false]; rfl
    have hxor0_ne0 : res (pXor e0) ≠ res (fun _ => false) := by
      intro hEq
      rcases (hbn_raw e0 (mkE_mem_pEdges _ _) (fun _ => false) hf0_raw).1 with ⟨x, hxA, hdiff⟩
      have h1 := congrFun hEq ⟨x, hxA⟩
      dsimp only [res, pXor, pSame, pBN, pBit, pNeg] at h1 hdiff
      by_cases a : e0.1 ∈ x <;> by_cases b : e0.2 ∈ x <;>
        simp only [a, b, decide_true, decide_false] at h1 hdiff <;>
        (try exact hdiff (by decide)) <;> (try exact absurd h1 (by decide))
    have hxor1_ne0 : res (pXor e1) ≠ res (fun _ => false) := by
      intro hEq
      rcases (hbn_raw e1 (mkE_mem_pEdges _ _) (fun _ => false) hf0_raw).1 with ⟨x, hxA, hdiff⟩
      have h1 := congrFun hEq ⟨x, hxA⟩
      dsimp only [res, pXor, pSame, pBN, pBit, pNeg] at h1 hdiff
      by_cases a : e1.1 ∈ x <;> by_cases b : e1.2 ∈ x <;>
        simp only [a, b, decide_true, decide_false] at h1 hdiff <;>
        (try exact hdiff (by decide)) <;> (try exact absurd h1 (by decide))
    have hxor0_ne1 : res (pXor e0) ≠ res (pXor e1) := by
      intro hEq
      rcases hneg02 with ⟨x, hxA, hdiff⟩
      have h1 := congrFun hEq ⟨x, hxA⟩
      dsimp only [res, pXor, pSame, pNeg, pBit] at h1 hdiff
      rw [he01, he02, he11, he12] at h1
      by_cases a : mkV ⟨0, hk⟩ ⟨0, by omega⟩ ∈ x <;>
      by_cases b : mkV ⟨0, hk⟩ ⟨1, by omega⟩ ∈ x <;>
      by_cases c : mkV ⟨0, hk⟩ ⟨2, by omega⟩ ∈ x <;>
        simp only [a, b, c, decide_true, decide_false] at h1 hdiff <;>
        (try exact hdiff (by decide)) <;> (try exact absurd h1 (by decide))
    have hne_at_x0 : ∀ f1 f2 : St k → Bool, f1 x0.1 = false → f2 x0.1 = true → res f1 ≠ res f2 := by
      intro f1 f2 h1 h2 hEq
      have := congrFun hEq x0; dsimp only [res] at this; rw [h1, h2] at this; exact Bool.false_ne_true this
    have hs0_ne1 : res (pSame e0) ≠ res (fun _ => true) := fun hEq => hxor0_ne0 (by
      funext a; have := congrFun hEq a; dsimp only [res, pXor] at this ⊢; rw [this]; rfl)
    have hs1_ne1 : res (pSame e1) ≠ res (fun _ => true) := fun hEq => hxor1_ne0 (by
      funext a; have := congrFun hEq a; dsimp only [res, pXor] at this ⊢; rw [this]; rfl)
    have hs0_nes1 : res (pSame e0) ≠ res (pSame e1) := fun hEq => hxor0_ne1 (by
      funext a; have := congrFun hEq a; dsimp only [res, pXor] at this ⊢; rw [this])
    simp only [S_raw6]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; exact hs0_nes1
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_at_x0 _ _ hx0_x1 hx0_s0, hne_at_x0 _ _ hx0_x1 hx0_s1⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hxor0_ne1, hne_at_x0 _ _ hx0_x0 hx0_s0, hne_at_x0 _ _ hx0_x0 hx0_s1⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(hne_at_x0 (pXor e0) (fun _ => true) hx0_x0 rfl).symm,
             (hne_at_x0 (pXor e1) (fun _ => true) hx0_x1 rfl).symm, hs0_ne1.symm, hs1_ne1.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_at_x0 (fun _ => false) (fun _ => true) rfl rfl, hxor0_ne0.symm, hxor1_ne0.symm,
             hne_at_x0 (fun _ => false) (pSame e0) rfl hx0_s0,
             hne_at_x0 (fun _ => false) (pSame e1) rfl hx0_s1⟩
  have hunion_sub : (S_bn ∪ S_nb) ∪ S_raw6 ⊆ Good k :=
    Finset.union_subset (Finset.union_subset hS_bn_sub hS_nb_sub) hS_raw6_sub
  have hle := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint hdisj_raw, Finset.card_union_of_disjoint hdisj_bn_nb,
      hS_bn_card, hS_nb_card, hS_raw6_card] at hle
  omega

-- =========================================================================
-- SECTION 5: Sufficiency lemma + explicit upper bound construction
-- =========================================================================

private lemma keeps_sufficient {k : Nat} (A : Finset (St k))
    (h1 : ∀ h : Fin k, ∃ x ∈ A, ∃ y ∈ A,
      (∀ v : Vtx k, v.val / 4 = h.val → v ∉ x ∧ v ∈ y) ∧
      (∀ v : Vtx k, v.val / 4 ≠ h.val → (v ∈ x ↔ v ∈ y)))
    (h2_inj : ∀ p1 p2 : Fin k × Fin 13, (∀ x ∈ A, needFn p1 x = needFn p2 x) → p1 = p2)
    (h2_raw : ∀ p : Fin k × Fin 13, ∀ g ∈ pRaw k, ∃ x ∈ A, needFn p x ≠ g x) :
    ∀ (S : St k) (p : Nat) (L : List (St k → Bool)),
      (∀ g, g ∈ L ↔ g ∈ pRaw k ∪ S.image (@pNeg k)) →
      ((∃ C : Circuit, Monotone2 C ∧ ReadsBack L.length C ∧ C.output < L.length + C.size ∧
        C.size ≤ p ∧ ∀ f ∈ pNeed k, ∃ j < L.length + C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      ((∀ h : Fin k, ∃ v ∈ S, v.val / 4 = h.val) ∧ 13 * k - S.card ≤ p)) := by
  classical
  intro S p L hL_mem
  constructor
  · rintro ⟨C, hM, hB, _, hsz, hcov⟩
    constructor
    · -- Seed in every path h!
      intro h
      by_contra hno; push Not at hno
      rcases h1 h with ⟨x, hxA, y, hyA, hxy_in, hxy_out⟩
      have hle : ∀ i < L.length, (L.map (fun g => g x)).getD i false = true →
          (L.map (fun g => g y)).getD i false = true := by
        intro i hi hxt
        have hgi : L[i]'hi ∈ pRaw k ∪ S.image (@pNeg k) := (hL_mem _).mp (List.getElem_mem hi)
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
          Option.map_some, Option.getD_some] at hxt ⊢
        rcases Finset.mem_union.mp hgi with hgRaw | hgS
        · simp only [pRaw, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_image, Finset.mem_univ, true_and] at hgRaw
          rcases hgRaw with (((h0 | h1') | ⟨v, hv⟩) | ⟨e, he, heq⟩) | ⟨e, he, heq⟩
          · rw [h0] at hxt; exact absurd hxt Bool.false_ne_true
          · rw [h1']
          · rw [← hv] at hxt ⊢; simp only [pBit, decide_eq_true_eq] at hxt ⊢
            by_cases hdiv : v.val / 4 = h.val
            · exact absurd hxt (hxy_in v hdiv).1
            · exact (hxy_out v hdiv).mp hxt
          · rw [← heq] at hxt ⊢
            rcases mem_pEdges_exists he with ⟨eh, r, rfl⟩
            by_cases hh : eh = h
            · subst hh
              have ha := hxy_in (mkE eh r).1 (by dsimp [mkE]; omega)
              have hb := hxy_in (mkE eh r).2 (by dsimp [mkE]; omega)
              simp [pSame, pBit, ha.2, hb.2]
            · have ha := hxy_out (mkE eh r).1 (by dsimp [mkE]; intro he'; exact hh (Fin.ext (by omega)))
              have hb := hxy_out (mkE eh r).2 (by dsimp [mkE]; intro he'; exact hh (Fin.ext (by omega)))
              simpa [pSame, pBit, ha, hb] using hxt
          · rw [← heq] at hxt ⊢
            rcases mem_pEdges_exists he with ⟨eh, r, rfl⟩
            by_cases hh : eh = h
            · subst hh
              have ha := hxy_in (mkE eh r).1 (by dsimp [mkE]; omega)
              have hb := hxy_in (mkE eh r).2 (by dsimp [mkE]; omega)
              simp [pXor, pSame, pBit, ha.1, hb.1] at hxt
            · have ha := hxy_out (mkE eh r).1 (by dsimp [mkE]; intro he'; exact hh (Fin.ext (by omega)))
              have hb := hxy_out (mkE eh r).2 (by dsimp [mkE]; intro he'; exact hh (Fin.ext (by omega)))
              simpa [pXor, pSame, pBit, ha, hb] using hxt
        · rcases Finset.mem_image.mp hgS with ⟨v, hvS, hveq⟩
          rw [← hveq] at hxt ⊢
          have hdiv := hno v hvS
          simpa [pNeg, pBit, hxy_out v hdiv] using hxt
      let v0 := mkV h ⟨0, by omega⟩
      rcases hcov (pNeg v0) (by rw [pNeg_eq_needFn]; exact needFn_mem _) with ⟨j, hj, hfj⟩
      have h1' : (C.wires (L.map (fun g => g x))).getD j false = true := by
        rw [hfj x hxA]; simp [pNeg, pBit, (hxy_in v0 (by dsimp [v0, mkV]; omega)).1]
      have h2' := wires_monotone C L.length hM hB (L.map (fun g => g x)) (L.map (fun g => g y))
        (by simp) (by simp) hle j hj h1'
      rw [hfj y hyA] at h2'
      simp [pNeg, pBit, (hxy_in v0 (by dsimp [v0, mkV]; omega)).2] at h2'
    · -- Gate count 13*k - S.card ≤ C.size ≤ p!
      let embedS : Vtx k → Fin k × Fin 13 := fun v => (⟨v.val / 4, by omega⟩, ⟨v.val % 4, by omega⟩)
      have hembed_inj : Function.Injective embedS := fun v1 v2 hEq => by
        have h1' := congrArg (fun q => q.1.val) hEq
        have h2' := congrArg (fun q => q.2.val) hEq
        dsimp only [embedS] at h1' h2'
        exact Fin.ext (by omega)
      let miss : Finset (Fin k × Fin 13) := Finset.univ \ S.image embedS
      have hmiss_card : miss.card = 13 * k - S.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_image_of_injective S hembed_inj,
            Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
      have hwire_gate : ∀ q ∈ miss, ∃ j : Fin C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD (L.length + j.val) false = needFn q x := by
        intro q hq
        rcases hcov (needFn q) (needFn_mem q) with ⟨j, hj, hfj⟩
        by_cases hjL : j < L.length
        · exfalso
          have hg_mem : L[j]'hjL ∈ pRaw k ∪ S.image (@pNeg k) := (hL_mem _).mp (List.getElem_mem hjL)
          have hagree : ∀ x ∈ A, (L[j]'hjL) x = needFn q x := fun x hxA => by
            have := hfj x hxA
            rw [wires_input_getD C _ j (by simp; exact hjL)] at this
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL] using this
          rcases Finset.mem_union.mp hg_mem with hRaw | hS
          · rcases h2_raw q (L[j]'hjL) hRaw with ⟨x, hxA, hdiff⟩
            exact hdiff (hagree x hxA).symm
          · rcases Finset.mem_image.mp hS with ⟨v, hvS, hveq⟩
            have hq_eq : q = embedS v := h2_inj q (embedS v) (fun x hxA => by
              rw [← hagree x hxA, ← hveq, pNeg_eq_needFn v])
            exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_image.mpr ⟨v, hvS, hq_eq.symm⟩)
        · exact ⟨⟨j - L.length, by omega⟩, fun x hxA => by
            have hjeq : L.length + (j - L.length) = j := by omega
            rw [hjeq]; exact hfj x hxA⟩
      have hcard_le : miss.card ≤ C.size := by
        have hle' : miss.card ≤ (Finset.range C.size).card := by
          refine Finset.card_le_card_of_injOn
            (fun q => if hq : q ∈ miss then (hwire_gate q hq).choose.val else 0) ?_ ?_
          · intro q hq
            have hq' : q ∈ miss := Finset.mem_coe.mp hq
            simp only [Finset.mem_coe, Finset.mem_range, dif_pos hq']
            exact (hwire_gate q hq').choose.isLt
          · intro q1 hq1 q2 hq2 hEq
            simp only [Finset.mem_coe] at hq1 hq2
            simp only [dif_pos hq1, dif_pos hq2] at hEq
            refine h2_inj q1 q2 (fun x hxA => ?_)
            rw [← (hwire_gate q1 hq1).choose_spec x hxA, ← (hwire_gate q2 hq2).choose_spec x hxA, hEq]
        rwa [Finset.card_range] at hle' 
      omega
  · rintro ⟨hseed, hbud⟩
    rcases build_exact_circuit S L hL_mem hseed with ⟨C, hM, hB, hout, hsz, hcov⟩
    exact ⟨C, hM, hB, hout, by omega, fun f hf => let ⟨j, hj, hfj⟩ := hcov f hf; ⟨j, hj, fun x _ => hfj x⟩⟩

private lemma eq_of_div_pow2_mod2_eq : ∀ (t a b : Nat),
    a < 2 ^ t → b < 2 ^ t →
    (∀ m < t, (a / 2 ^ m) % 2 = (b / 2 ^ m) % 2) → a = b := by
  intro t
  induction t with
  | zero => intro a b ha hb _; simp at ha hb; omega
  | succ t ih =>
    intro a b ha hb hbits
    have h0 := hbits 0 (by omega)
    simp only [pow_zero, Nat.div_one] at h0
    have hdiv : a / 2 = b / 2 := by
      refine ih (a / 2) (b / 2) (by rw [pow_succ'] at ha; omega) (by rw [pow_succ'] at hb; omega) ?_
      intro m hm
      have h1 := hbits (m + 1) (by omega)
      rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h1
      exact h1
    omega

private lemma upper_bound_main {k spare : Nat} (_hk : 0 < k) (hsp : 5 ≤ spare) (hk2 : k ≤ 2 ^ (spare - 5)) :
    ∃ A : Finset (St k), A.card ≤ k + spare ∧
      ∀ (S : St k) (p : Nat) (L : List (St k → Bool)),
        (∀ g, g ∈ L ↔ g ∈ pRaw k ∨ ∃ v ∈ S, pNeg v = g) →
        ((∃ C : Circuit, Monotone2 C ∧ ReadsBack L.length C ∧ C.output < L.length + C.size ∧
          C.size ≤ p ∧ ∀ f ∈ pNeed k, ∃ j < L.length + C.size,
            ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
        ((∀ h : Fin k, ∃ v ∈ S, v.val / 4 = h.val) ∧ 13 * k - S.card ≤ p)) := by
  classical
  let H : St k := ∅
  let Sp : Fin k → St k := fun h => Finset.univ.filter (fun v : Vtx k => v.val / 4 = h.val)
  let B0 : St k := Finset.univ.filter (fun v : Vtx k => v.val % 4 = 1)
  let B1 : St k := Finset.univ.filter (fun v : Vtx k => v.val % 4 = 0 ∨ v.val % 4 = 2)
  let B2 : St k := Finset.univ.filter (fun v : Vtx k => v.val % 4 = 1 ∨ v.val % 4 = 2)
  let B3 : St k := Finset.univ.filter (fun v : Vtx k => v.val % 4 = 0 ∨ v.val % 4 = 3)
  let t : Nat := spare - 5
  let Tag : Fin t → St k := fun m => Finset.univ.filter (fun v : Vtx k =>
    if ((v.val / 4) / 2 ^ m.val) % 2 = 1 then v.val % 4 = 0 ∨ v.val % 4 = 2
    else v.val % 4 = 1 ∨ v.val % 4 = 3)
  let A : Finset (St k) := {H, B0, B1, B2, B3} ∪ Finset.univ.image Sp ∪ Finset.univ.image Tag
  have hA_card : A.card ≤ k + spare := by
    have h1 : ({H, B0, B1, B2, B3} : Finset (St k)).card ≤ 5 := by
      calc ({H, B0, B1, B2, B3} : Finset (St k)).card
          ≤ ({B0, B1, B2, B3} : Finset (St k)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({B1, B2, B3} : Finset (St k)).card + 1 + 1 := by linarith [Finset.card_insert_le B0 {B1, B2, B3}]
        _ ≤ ({B2, B3} : Finset (St k)).card + 1 + 1 + 1 := by linarith [Finset.card_insert_le B1 {B2, B3}]
        _ ≤ ({B3} : Finset (St k)).card + 1 + 1 + 1 + 1 := by linarith [Finset.card_insert_le B2 {B3}]
        _ = 5 := by simp
    have h2 : (Finset.univ.image Sp).card ≤ k := by
      calc (Finset.univ.image Sp).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
        _ = k := by simp
    have h3 : (Finset.univ.image Tag).card ≤ t := by
      calc (Finset.univ.image Tag).card ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_image_le
        _ = t := by simp
    have h4 : A.card ≤ ({H, B0, B1, B2, B3} : Finset (St k)).card + (Finset.univ.image Sp).card + (Finset.univ.image Tag).card :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    dsimp only [t] at h3; omega
  have hH_mem : H ∈ A := Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
  have hB0_mem : B0 ∈ A := Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
  have hB1_mem : B1 ∈ A := Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
  have hB2_mem : B2 ∈ A := Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
  have hB3_mem : B3 ∈ A := Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
  have hSp_mem : ∀ h : Fin k, Sp h ∈ A := fun h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨h, Finset.mem_univ _, rfl⟩))
  have hTag_mem : ∀ m : Fin t, Tag m ∈ A := fun m =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩)
  -- Helper evaluations of pBit on H, Sp, B0..B3, Tag!
  have hbit_H : ∀ v : Vtx k, pBit v H = false := fun v => by simp [pBit, H]
  have hbit_Sp : ∀ (h : Fin k) (v : Vtx k), pBit v (Sp h) = decide (v.val / 4 = h.val) := fun h v => by
    simp [pBit, Sp]
  have hbit_B0 : ∀ (h : Fin k) (r : Fin 4), pBit (mkV h r) B0 = decide (r.val = 1) := fun h r => by
    simp only [pBit, B0, mkV, Finset.mem_filter, Finset.mem_univ, true_and]
    have hmod : (4 * h.val + r.val) % 4 = r.val := by have := r.isLt; omega
    rw [hmod]
  have hbit_B1 : ∀ (h : Fin k) (r : Fin 4), pBit (mkV h r) B1 = decide (r.val = 0 ∨ r.val = 2) := fun h r => by
    simp only [pBit, B1, mkV, Finset.mem_filter, Finset.mem_univ, true_and]
    have hmod : (4 * h.val + r.val) % 4 = r.val := by have := r.isLt; omega
    rw [hmod]
  have hbit_B2 : ∀ (h : Fin k) (r : Fin 4), pBit (mkV h r) B2 = decide (r.val = 1 ∨ r.val = 2) := fun h r => by
    simp only [pBit, B2, mkV, Finset.mem_filter, Finset.mem_univ, true_and]
    have hmod : (4 * h.val + r.val) % 4 = r.val := by have := r.isLt; omega
    rw [hmod]
  have hbit_B3 : ∀ (h : Fin k) (r : Fin 4), pBit (mkV h r) B3 = decide (r.val = 0 ∨ r.val = 3) := fun h r => by
    simp only [pBit, B3, mkV, Finset.mem_filter, Finset.mem_univ, true_and]
    have hmod : (4 * h.val + r.val) % 4 = r.val := by have := r.isLt; omega
    rw [hmod]
  have hbit_Tag : ∀ (m : Fin t) (h : Fin k) (r : Fin 4),
      pBit (mkV h r) (Tag m) =
        if (h.val / 2 ^ m.val) % 2 = 1 then decide (r.val = 0 ∨ r.val = 2)
        else decide (r.val = 1 ∨ r.val = 3) := fun m h r => by
    simp only [pBit, Tag, mkV, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdiv : (4 * h.val + r.val) / 4 = h.val := by omega
    have hmod : (4 * h.val + r.val) % 4 = r.val := by omega
    rw [hdiv, hmod]
    split_ifs <;> rfl
  -- Signature of any function on (H, B0, B1, B2, B3)!
  let sig : (St k → Bool) → Bool × Bool × Bool × Bool × Bool :=
    fun f => (f H, f B0, f B1, f B2, f B3)
  let needSig : Fin 13 → Bool × Bool × Bool × Bool × Bool := fun r =>
    match r.val with
    | 0  => (true,  true,  false, true,  false)
    | 1  => (true,  false, true,  false, true)
    | 2  => (true,  true,  false, false, true)
    | 3  => (true,  true,  true,  true,  false)
    | 4  => (true,  false, false, false, false)
    | 5  => (true,  false, false, false, true)
    | 6  => (true,  true,  false, false, false)
    | 7  => (false, false, true,  false, true)
    | 8  => (false, true,  false, false, false)
    | 9  => (false, false, true,  true,  false)
    | 10 => (false, true,  false, true,  false)
    | 11 => (false, false, true,  false, false)
    | _  => (false, false, false, false, true)
  have hsig_need : ∀ (h : Fin k) (r : Fin 13), sig (needFn (h, r)) = needSig r := by
    intro h r
    have hE01 : (mkE h ⟨0, by omega⟩).1 = mkV h ⟨0, by omega⟩ := rfl
    have hE02 : (mkE h ⟨0, by omega⟩).2 = mkV h ⟨1, by omega⟩ := rfl
    have hE11 : (mkE h ⟨1, by omega⟩).1 = mkV h ⟨1, by omega⟩ := rfl
    have hE12 : (mkE h ⟨1, by omega⟩).2 = mkV h ⟨2, by omega⟩ := rfl
    have hE21 : (mkE h ⟨2, by omega⟩).1 = mkV h ⟨2, by omega⟩ := rfl
    have hE22 : (mkE h ⟨2, by omega⟩).2 = mkV h ⟨3, by omega⟩ := rfl
    fin_cases r <;>
      simp only [sig, needFn, needSig, pNeg, pNN, pBN, pNB, hE01, hE02, hE11, hE12, hE21, hE22,
        hbit_H, hbit_B0, hbit_B1, hbit_B2, hbit_B3] <;> rfl
  have hneedSig_inj : Function.Injective needSig := by decide
  -- Verify H1, H2_inj, H2_raw!
  refine ⟨A, hA_card, fun S p L hL => keeps_sufficient A ?_ ?_ ?_ S p L (fun g => by rw [hL g, Finset.mem_union, Finset.mem_image])⟩
  · -- H1: (H, Sp h) is a valid edge for every h!
    intro h
    refine ⟨H, hH_mem, Sp h, hSp_mem h, ?_, ?_⟩
    · intro v hv; simp [H, Sp, hv]
    · intro v hv; simp [H, Sp, hv]
  · -- H2_inj: all 13*k needFn are pairwise distinct on A!
    intro ⟨h1, r1⟩ ⟨h2, r2⟩ hall
    have hsig_eq : sig (needFn (h1, r1)) = sig (needFn (h2, r2)) := by
      simp only [sig, hall H hH_mem, hall B0 hB0_mem, hall B1 hB1_mem, hall B2 hB2_mem, hall B3 hB3_mem]
    rw [hsig_need h1 r1, hsig_need h2 r2] at hsig_eq
    have hr : r1 = r2 := hneedSig_inj hsig_eq
    subst hr
    have hh : h1 = h2 := by
      by_cases hlt7 : r1.val < 7
      · have hsp := hall (Sp h1) (hSp_mem h1)
        have hev_sp : ∀ (h : Fin k), needFn (h, r1) (Sp h1) = decide (h ≠ h1) := by
          intro h
          have hE01 : (mkE h ⟨0, by omega⟩).1 = mkV h ⟨0, by omega⟩ := rfl
          have hE02 : (mkE h ⟨0, by omega⟩).2 = mkV h ⟨1, by omega⟩ := rfl
          have hE11 : (mkE h ⟨1, by omega⟩).1 = mkV h ⟨1, by omega⟩ := rfl
          have hE12 : (mkE h ⟨1, by omega⟩).2 = mkV h ⟨2, by omega⟩ := rfl
          have hE21 : (mkE h ⟨2, by omega⟩).1 = mkV h ⟨2, by omega⟩ := rfl
          have hE22 : (mkE h ⟨2, by omega⟩).2 = mkV h ⟨3, by omega⟩ := rfl
          have hdiv : ∀ s : Fin 4, (mkV h s).val / 4 = h.val := fun s => by have := s.isLt; dsimp [mkV]; omega
          have heq_iff : (h.val = h1.val) ↔ (h = h1) := ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩
          fin_cases r1 <;> (try (dsimp only at hlt7; omega))
          all_goals
            simp only [needFn, pNeg, pNN, hE01, hE02, hE11, hE12, hE21, hE22, hbit_Sp, hdiv, heq_iff]
            by_cases hh' : h = h1 <;> simp [hh']
        rw [hev_sp h1, hev_sp h2] at hsp
        simp only [ne_eq, not_true_eq_false, decide_false] at hsp
        by_contra hne
        simp [Ne.symm hne] at hsp
      · -- r1.val >= 7: Tag m separates h1 and h2!
        refine Fin.ext (eq_of_div_pow2_mod2_eq t h1.val h2.val (lt_of_lt_of_le h1.isLt hk2) (lt_of_lt_of_le h2.isLt hk2) ?_)
        intro m hm
        let mf : Fin t := ⟨m, hm⟩
        have htm := hall (Tag mf) (hTag_mem mf)
        have hbit_eq : ((h1.val / 2 ^ m) % 2 = 1) ↔ ((h2.val / 2 ^ m) % 2 = 1) := by
          have he01 : ∀ h : Fin k, (mkE h ⟨0, by omega⟩).1 = mkV h ⟨0, by omega⟩ := fun _ => rfl
          have he02 : ∀ h : Fin k, (mkE h ⟨0, by omega⟩).2 = mkV h ⟨1, by omega⟩ := fun _ => rfl
          have he11 : ∀ h : Fin k, (mkE h ⟨1, by omega⟩).1 = mkV h ⟨1, by omega⟩ := fun _ => rfl
          have he12 : ∀ h : Fin k, (mkE h ⟨1, by omega⟩).2 = mkV h ⟨2, by omega⟩ := fun _ => rfl
          have he21 : ∀ h : Fin k, (mkE h ⟨2, by omega⟩).1 = mkV h ⟨2, by omega⟩ := fun _ => rfl
          have he22 : ∀ h : Fin k, (mkE h ⟨2, by omega⟩).2 = mkV h ⟨3, by omega⟩ := fun _ => rfl
          have hmf : mf.val = m := rfl
          fin_cases r1 <;> (try (dsimp only at hlt7; omega))
          all_goals
            simp only [needFn, pBN, pNB, pNeg, he01, he02, he11, he12, he21, he22, hbit_Tag, hmf] at htm
            by_cases b1 : (h1.val / 2 ^ m) % 2 = 1 <;> by_cases b2 : (h2.val / 2 ^ m) % 2 = 1
            · exact Iff.intro (fun _ => b2) (fun _ => b1)
            · simp only [b1, b2, ↓reduceIte] at htm; simp at htm
            · simp only [b1, b2, ↓reduceIte] at htm; simp at htm
            · exact iff_of_false b1 b2
        have h1m : (h1.val / 2 ^ m) % 2 = 0 ∨ (h1.val / 2 ^ m) % 2 = 1 := by omega
        have h2m : (h2.val / 2 ^ m) % 2 = 0 ∨ (h2.val / 2 ^ m) % 2 = 1 := by omega
        rcases h1m with h1m | h1m <;> rcases h2m with h2m | h2m
        · rw [h1m, h2m]
        · exfalso; have := hbit_eq.mpr h2m; omega
        · exfalso; have := hbit_eq.mp h1m; omega
        · rw [h1m, h2m]
    rw [hh]
  · -- H2_raw: no needFn equals any g ∈ pRaw k on A!
    intro ⟨h, r⟩ g hg
    by_contra hall; push Not at hall
    have hsig_eq : needSig r = sig g := by
      rw [← hsig_need h r]
      simp only [sig, hall H hH_mem, hall B0 hB0_mem, hall B1 hB1_mem, hall B2 hB2_mem, hall B3 hB3_mem]
    simp only [pRaw, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hg
    rcases hg with (((rfl | rfl) | ⟨v, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · have h0 : sig (fun _ : St k => false) = (false, false, false, false, false) := rfl
      rw [h0] at hsig_eq; fin_cases r <;> simp [needSig] at hsig_eq
    · have h1' : sig (fun _ : St k => true) = (true, true, true, true, true) := rfl
      rw [h1'] at hsig_eq; fin_cases r <;> simp [needSig] at hsig_eq
    · -- g = pBit v: on H, pBit v H = false, so r >= 7; on Sp (v/4), pBit v = true, while needFn (h, r) = false!
      have hH := hall H hH_mem
      rw [hbit_H] at hH
      have hge7 : 7 ≤ r.val := by
        have hfst := congrArg Prod.fst hsig_eq
        dsimp only [sig] at hfst; rw [hbit_H] at hfst
        fin_cases r <;> simp [needSig] at hfst ⊢
      let hv : Fin k := ⟨v.val / 4, by omega⟩
      have hSp := hall (Sp hv) (hSp_mem hv)
      rw [hbit_Sp] at hSp
      simp only [hv, decide_true] at hSp
      have hneed_sp0 : needFn (h, r) (Sp hv) = false := by
        have he01 : (mkE h ⟨0, by omega⟩).1 = mkV h ⟨0, by omega⟩ := rfl
        have he02 : (mkE h ⟨0, by omega⟩).2 = mkV h ⟨1, by omega⟩ := rfl
        have he11 : (mkE h ⟨1, by omega⟩).1 = mkV h ⟨1, by omega⟩ := rfl
        have he12 : (mkE h ⟨1, by omega⟩).2 = mkV h ⟨2, by omega⟩ := rfl
        have he21 : (mkE h ⟨2, by omega⟩).1 = mkV h ⟨2, by omega⟩ := rfl
        have he22 : (mkE h ⟨2, by omega⟩).2 = mkV h ⟨3, by omega⟩ := rfl
        have hdiv : ∀ s : Fin 4, (mkV h s).val / 4 = h.val := fun s => by have := s.isLt; dsimp [mkV]; omega
        fin_cases r <;> (try (dsimp only at hge7; omega))
        all_goals
          simp only [needFn, pBN, pNB, pNeg, he01, he02, he11, he12, he21, he22, hbit_Sp, hdiv]
          by_cases hh' : h.val = hv.val <;> simp [hh']
      rw [hneed_sp0] at hSp; exact Bool.false_ne_true hSp
    · -- g = pSame e: on H, pSame e H = true, so r < 7; on Sp h, pSame e = true, while needFn (h, r) = false!
      have hlt7 : r.val < 7 := by
        have hfst := congrArg Prod.fst hsig_eq
        dsimp only [sig, pSame] at hfst; rw [hbit_H, hbit_H] at hfst
        fin_cases r <;> simp [needSig] at hfst ⊢
      have hSp := hall (Sp h) (hSp_mem h)
      have hsame_sp : pSame e (Sp h) = true := by
        rcases mem_pEdges_exists he with ⟨eh, re, rfl⟩
        have hd1 : (mkE eh re).1.val / 4 = eh.val := by dsimp [mkE]; omega
        have hd2 : (mkE eh re).2.val / 4 = eh.val := by dsimp [mkE]; omega
        simp [pSame, hbit_Sp, hd1, hd2]
      have hneed_sp : needFn (h, r) (Sp h) = false := by
        have he01 : (mkE h ⟨0, by omega⟩).1 = mkV h ⟨0, by omega⟩ := rfl
        have he02 : (mkE h ⟨0, by omega⟩).2 = mkV h ⟨1, by omega⟩ := rfl
        have he11 : (mkE h ⟨1, by omega⟩).1 = mkV h ⟨1, by omega⟩ := rfl
        have he12 : (mkE h ⟨1, by omega⟩).2 = mkV h ⟨2, by omega⟩ := rfl
        have he21 : (mkE h ⟨2, by omega⟩).1 = mkV h ⟨2, by omega⟩ := rfl
        have he22 : (mkE h ⟨2, by omega⟩).2 = mkV h ⟨3, by omega⟩ := rfl
        have hdiv : ∀ s : Fin 4, (mkV h s).val / 4 = h.val := fun s => by have := s.isLt; dsimp [mkV]; omega
        fin_cases r <;> (try (dsimp only at hlt7; omega))
        all_goals simp only [needFn, pNeg, pNN, he01, he02, he11, he12, he21, he22, hbit_Sp, hdiv, decide_true]; rfl
      rw [hneed_sp, hsame_sp] at hSp; exact Bool.false_ne_true hSp
    · -- g = pXor e: sig is one of 3 values, disjoint from all 13 needSig!
      rcases mem_pEdges_exists he with ⟨eh, re, rfl⟩
      have he01 : (mkE eh ⟨0, by omega⟩).1 = mkV eh ⟨0, by omega⟩ := rfl
      have he02 : (mkE eh ⟨0, by omega⟩).2 = mkV eh ⟨1, by omega⟩ := rfl
      have he11 : (mkE eh ⟨1, by omega⟩).1 = mkV eh ⟨1, by omega⟩ := rfl
      have he12 : (mkE eh ⟨1, by omega⟩).2 = mkV eh ⟨2, by omega⟩ := rfl
      have he21 : (mkE eh ⟨2, by omega⟩).1 = mkV eh ⟨2, by omega⟩ := rfl
      have he22 : (mkE eh ⟨2, by omega⟩).2 = mkV eh ⟨3, by omega⟩ := rfl
      fin_cases re <;>
        (simp only [sig, pXor, pSame, he01, he02, he11, he12, he21, he22,
          hbit_H, hbit_B0, hbit_B1, hbit_B2, hbit_B3] at hsig_eq;
         fin_cases r <;> simp [needSig] at hsig_eq)


private lemma circuit_swap_inputs {k : Nat} (A : Finset (St k)) (p : Nat)
    (L1 L2 : List (St k → Bool)) (heq : ∀ g, g ∈ L1 ↔ g ∈ L2) :
    (∃ C : Circuit,
      Monotone2 C ∧ ReadsBack L1.length C ∧ C.output < L1.length + C.size ∧ C.size ≤ p ∧
      ∀ f ∈ pNeed k, ∃ j < L1.length + C.size,
        ∀ x ∈ A, (C.wires (L1.map (fun g => g x))).getD j false = f x) →
    (∃ C : Circuit,
      Monotone2 C ∧ ReadsBack L2.length C ∧ C.output < L2.length + C.size ∧ C.size ≤ p ∧
      ∀ f ∈ pNeed k, ∃ j < L2.length + C.size,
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
  have hev_remap : ∀ (x : St k) (w : Nat), w < L1.length + C.size →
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
-- SECTION 7: Sharp lower bounds for k = 1 (min 6) and k = 2 (min 8)
-- =========================================================================

private lemma lower_bound_k1 (A : Finset (St 1)) (hcard : A.card ≤ 5)
    (hkeeps_raw : ∀ (S : St 1) (p : Nat) (L : List (St 1 → Bool)),
      (∀ g, g ∈ L ↔ g ∈ pRaw 1 ∨ ∃ v ∈ S, pNeg v = g) →
      ((∃ C : Circuit, Monotone2 C ∧ ReadsBack L.length C ∧ C.output < L.length + C.size ∧
        C.size ≤ p ∧ ∀ f ∈ pNeed 1, ∃ j < L.length + C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      ((∀ h : Fin 1, ∃ v ∈ S, v.val / 4 = h.val) ∧ 13 * 1 - S.card ≤ p))) :
    False := by
  classical
  have hkeeps : ∀ (S : St 1) (p : Nat) (L : List (St 1 → Bool)),
      (∀ g, g ∈ L ↔ g ∈ pRaw 1 ∪ S.image (@pNeg 1)) →
      ((∃ C : Circuit, Monotone2 C ∧ ReadsBack L.length C ∧ C.output < L.length + C.size ∧
        C.size ≤ p ∧ ∀ f ∈ pNeed 1, ∃ j < L.length + C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      ((∀ h : Fin 1, ∃ v ∈ S, v.val / 4 = h.val) ∧ 13 * 1 - S.card ≤ p)) := by
    intro S p L hL
    apply hkeeps_raw S p L
    intro g; rw [hL, Finset.mem_union, Finset.mem_image]
  rcases keeps_implies_edge A hkeeps ⟨0, by omega⟩ with ⟨x0, hx0A, y0, hy0A, hx0y0, _⟩
  have hxy_ne : x0 ≠ y0 := by
    intro hEq
    have h0 := hx0y0 (mkV (k := 1) ⟨0, by omega⟩ ⟨0, by omega⟩) (by dsimp [mkV])
    rw [hEq] at h0; exact h0.1 h0.2
  rcases keeps_implies_bn_nb_distinct (by omega : 0 < 1) A hkeeps with
    ⟨hbn_inj, hnb_inj, hbn_nb_ne, hbn_raw, hneg02⟩
  let e0 := mkE (k := 1) ⟨0, by omega⟩ ⟨0, by omega⟩
  let e1 := mkE (k := 1) ⟨0, by omega⟩ ⟨1, by omega⟩
  let e2 := mkE (k := 1) ⟨0, by omega⟩ ⟨2, by omega⟩
  have hf0_raw : (fun _ : St 1 => false) ∈ pRaw 1 :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))
  have hx0_raw : pXor e0 ∈ pRaw 1 :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e0, mkE_mem_pEdges _ _, rfl⟩)
  have hx1_raw : pXor e1 ∈ pRaw 1 :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e1, mkE_mem_pEdges _ _, rfl⟩)
  let B : Finset (St 1) := A \ {x0, y0}
  have hB_card : B.card ≤ 3 := by
    have hsub : ({x0, y0} : Finset (St 1)) ⊆ A := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hpair : ({x0, y0} : Finset (St 1)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy_ne]), Finset.card_singleton]
    have hs := Finset.card_sdiff_add_card_eq_card hsub
    dsimp only [B]; omega
  let F : Fin 9 → (St 1 → Bool) := fun i =>
    match i.val with
    | 0 => fun _ => false
    | 1 => pBN e0
    | 2 => pBN e1
    | 3 => pBN e2
    | 4 => pNB e0
    | 5 => pNB e1
    | 6 => pNB e2
    | 7 => pXor e0
    | _ => pXor e1
  have hF_xy : ∀ i : Fin 9, F i x0 = false ∧ F i y0 = false := by
    have hbit0 : ∀ v : Vtx 1, pBit v x0 = false := fun v => by
      have hv : v.val / 4 = 0 := by omega
      simp [pBit, (hx0y0 v hv).1]
    have hbit1 : ∀ v : Vtx 1, pBit v y0 = true := fun v => by
      have hv : v.val / 4 = 0 := by omega
      simp [pBit, (hx0y0 v hv).2]
    intro i
    fin_cases i <;> simp [F, pBN, pNB, pXor, pSame, pNeg, hbit0, hbit1]
  have hF_diff : ∀ i j : Fin 9, i ≠ j → ∃ x ∈ A, F i x ≠ F j x := by
    have hne_bn : ∀ (r1 r2 : Fin 3), r1 ≠ r2 → ∃ x ∈ A, pBN (mkE (k := 1) ⟨0, by omega⟩ r1) x ≠ pBN (mkE (k := 1) ⟨0, by omega⟩ r2) x := by
      intro r1 r2 hne; by_contra hall; push Not at hall
      have hEq := hbn_inj _ _ (mkE_mem_pEdges _ _) (mkE_mem_pEdges _ _) hall
      have h1 : r1.val = r2.val := by
        have := congrArg (fun p : Vtx 1 × Vtx 1 => p.1.val) hEq; dsimp [mkE] at this; omega
      exact hne (Fin.ext h1)
    have hne_nb : ∀ (r1 r2 : Fin 3), r1 ≠ r2 → ∃ x ∈ A, pNB (mkE (k := 1) ⟨0, by omega⟩ r1) x ≠ pNB (mkE (k := 1) ⟨0, by omega⟩ r2) x := by
      intro r1 r2 hne; by_contra hall; push Not at hall
      have hEq := hnb_inj _ _ (mkE_mem_pEdges _ _) (mkE_mem_pEdges _ _) hall
      have h1 : r1.val = r2.val := by
        have := congrArg (fun p : Vtx 1 × Vtx 1 => p.1.val) hEq; dsimp [mkE] at this; omega
      exact hne (Fin.ext h1)
    have hxor0_ne0 : ∃ x ∈ A, pXor e0 x ≠ false := by
      rcases (hbn_raw e0 (mkE_mem_pEdges _ _) (fun _ => false) hf0_raw).1 with ⟨x, hxA, hdiff⟩
      refine ⟨x, hxA, ?_⟩
      dsimp only [pXor, pSame, pBN, pBit, pNeg] at hdiff ⊢
      by_cases a : e0.1 ∈ x <;> by_cases b : e0.2 ∈ x <;>
        simp only [a, b, decide_true, decide_false] at hdiff ⊢ <;>
        (try exact absurd rfl hdiff) <;> decide
    have hxor1_ne0 : ∃ x ∈ A, pXor e1 x ≠ false := by
      rcases (hbn_raw e1 (mkE_mem_pEdges _ _) (fun _ => false) hf0_raw).1 with ⟨x, hxA, hdiff⟩
      refine ⟨x, hxA, ?_⟩
      dsimp only [pXor, pSame, pBN, pBit, pNeg] at hdiff ⊢
      by_cases a : e1.1 ∈ x <;> by_cases b : e1.2 ∈ x <;>
        simp only [a, b, decide_true, decide_false] at hdiff ⊢ <;>
        (try exact absurd rfl hdiff) <;> decide
    have hxor0_ne1 : ∃ x ∈ A, pXor e0 x ≠ pXor e1 x := by
      rcases hneg02 with ⟨x, hxA, hdiff⟩
      refine ⟨x, hxA, ?_⟩
      have he01 : e0.1 = mkV (k := 1) ⟨0, by omega⟩ ⟨0, by omega⟩ := rfl
      have he02 : e0.2 = mkV (k := 1) ⟨0, by omega⟩ ⟨1, by omega⟩ := rfl
      have he11 : e1.1 = mkV (k := 1) ⟨0, by omega⟩ ⟨1, by omega⟩ := rfl
      have he12 : e1.2 = mkV (k := 1) ⟨0, by omega⟩ ⟨2, by omega⟩ := rfl
      dsimp only [pXor, pSame, pNeg, pBit] at hdiff ⊢
      rw [he01, he02, he11, he12]
      by_cases a : mkV (k := 1) ⟨0, by omega⟩ ⟨0, by omega⟩ ∈ x <;>
      by_cases b : mkV (k := 1) ⟨0, by omega⟩ ⟨1, by omega⟩ ∈ x <;>
      by_cases c : mkV (k := 1) ⟨0, by omega⟩ ⟨2, by omega⟩ ∈ x <;>
        simp only [a, b, c, decide_true, decide_false] at hdiff ⊢ <;>
        (try exact absurd rfl hdiff) <;> decide
    intro i j hij
    have hsym : ∀ f1 f2 : St 1 → Bool, (∃ x ∈ A, f1 x ≠ f2 x) → (∃ x ∈ A, f2 x ≠ f1 x) :=
      fun _ _ ⟨x, hx, h⟩ => ⟨x, hx, Ne.symm h⟩
    have hne01 : (⟨0, by omega⟩ : Fin 3) ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
    have hne02 : (⟨0, by omega⟩ : Fin 3) ≠ ⟨2, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
    have hne12 : (⟨1, by omega⟩ : Fin 3) ≠ ⟨2, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij)
    all_goals dsimp only [F]
    · exact hsym _ _ (hbn_raw e0 (mkE_mem_pEdges _ _) _ hf0_raw).1
    · exact hsym _ _ (hbn_raw e1 (mkE_mem_pEdges _ _) _ hf0_raw).1
    · exact hsym _ _ (hbn_raw e2 (mkE_mem_pEdges _ _) _ hf0_raw).1
    · exact hsym _ _ (hbn_raw e0 (mkE_mem_pEdges _ _) _ hf0_raw).2
    · exact hsym _ _ (hbn_raw e1 (mkE_mem_pEdges _ _) _ hf0_raw).2
    · exact hsym _ _ (hbn_raw e2 (mkE_mem_pEdges _ _) _ hf0_raw).2
    · exact hsym _ _ hxor0_ne0
    · exact hsym _ _ hxor1_ne0
    · exact (hbn_raw e0 (mkE_mem_pEdges _ _) _ hf0_raw).1
    · exact hne_bn _ _ hne01
    · exact hne_bn _ _ hne02
    · exact hbn_nb_ne e0 e0 (mkE_mem_pEdges _ _) (mkE_mem_pEdges _ _)
    · exact hbn_nb_ne e0 e1 (mkE_mem_pEdges _ _) (mkE_mem_pEdges _ _)
    · exact hbn_nb_ne e0 e2 (mkE_mem_pEdges _ _) (mkE_mem_pEdges _ _)
    · exact (hbn_raw e0 (mkE_mem_pEdges _ _) _ hx0_raw).1
    · exact (hbn_raw e0 (mkE_mem_pEdges _ _) _ hx1_raw).1
    · exact (hbn_raw e1 (mkE_mem_pEdges _ _) _ hf0_raw).1
    · exact hne_bn _ _ hne01.symm
    · exact hne_bn _ _ hne12
    · exact hbn_nb_ne e1 e0 (mkE_mem_pEdges _ _) (mkE_mem_pEdges _ _)
    · exact hbn_nb_ne e1 e1 (mkE_mem_pEdges _ _) (mkE_mem_pEdges _ _)
    · exact hbn_nb_ne e1 e2 (mkE_mem_pEdges _ _) (mkE_mem_pEdges _ _)
    · exact (hbn_raw e1 (mkE_mem_pEdges _ _) _ hx0_raw).1
    · exact (hbn_raw e1 (mkE_mem_pEdges _ _) _ hx1_raw).1
    · exact (hbn_raw e2 (mkE_mem_pEdges _ _) _ hf0_raw).1
    · exact hne_bn _ _ hne02.symm
    · exact hne_bn _ _ hne12.symm
    · exact hbn_nb_ne e2 e0 (mkE_mem_pEdges _ _) (mkE_mem_pEdges _ _)
    · exact hbn_nb_ne e2 e1 (mkE_mem_pEdges _ _) (mkE_mem_pEdges _ _)
    · exact hbn_nb_ne e2 e2 (mkE_mem_pEdges _ _) (mkE_mem_pEdges _ _)
    · exact (hbn_raw e2 (mkE_mem_pEdges _ _) _ hx0_raw).1
    · exact (hbn_raw e2 (mkE_mem_pEdges _ _) _ hx1_raw).1
    · exact (hbn_raw e0 (mkE_mem_pEdges _ _) _ hf0_raw).2
    · exact hsym _ _ (hbn_nb_ne e0 e0 (mkE_mem_pEdges _ _) (mkE_mem_pEdges _ _))
    · exact hsym _ _ (hbn_nb_ne e1 e0 (mkE_mem_pEdges _ _) (mkE_mem_pEdges _ _))
    · exact hsym _ _ (hbn_nb_ne e2 e0 (mkE_mem_pEdges _ _) (mkE_mem_pEdges _ _))
    · exact hne_nb _ _ hne01
    · exact hne_nb _ _ hne02
    · exact (hbn_raw e0 (mkE_mem_pEdges _ _) _ hx0_raw).2
    · exact (hbn_raw e0 (mkE_mem_pEdges _ _) _ hx1_raw).2
    · exact (hbn_raw e1 (mkE_mem_pEdges _ _) _ hf0_raw).2
    · exact hsym _ _ (hbn_nb_ne e0 e1 (mkE_mem_pEdges _ _) (mkE_mem_pEdges _ _))
    · exact hsym _ _ (hbn_nb_ne e1 e1 (mkE_mem_pEdges _ _) (mkE_mem_pEdges _ _))
    · exact hsym _ _ (hbn_nb_ne e2 e1 (mkE_mem_pEdges _ _) (mkE_mem_pEdges _ _))
    · exact hne_nb _ _ hne01.symm
    · exact hne_nb _ _ hne12
    · exact (hbn_raw e1 (mkE_mem_pEdges _ _) _ hx0_raw).2
    · exact (hbn_raw e1 (mkE_mem_pEdges _ _) _ hx1_raw).2
    · exact (hbn_raw e2 (mkE_mem_pEdges _ _) _ hf0_raw).2
    · exact hsym _ _ (hbn_nb_ne e0 e2 (mkE_mem_pEdges _ _) (mkE_mem_pEdges _ _))
    · exact hsym _ _ (hbn_nb_ne e1 e2 (mkE_mem_pEdges _ _) (mkE_mem_pEdges _ _))
    · exact hsym _ _ (hbn_nb_ne e2 e2 (mkE_mem_pEdges _ _) (mkE_mem_pEdges _ _))
    · exact hne_nb _ _ hne02.symm
    · exact hne_nb _ _ hne12.symm
    · exact (hbn_raw e2 (mkE_mem_pEdges _ _) _ hx0_raw).2
    · exact (hbn_raw e2 (mkE_mem_pEdges _ _) _ hx1_raw).2
    · exact hxor0_ne0
    · exact hsym _ _ (hbn_raw e0 (mkE_mem_pEdges _ _) _ hx0_raw).1
    · exact hsym _ _ (hbn_raw e1 (mkE_mem_pEdges _ _) _ hx0_raw).1
    · exact hsym _ _ (hbn_raw e2 (mkE_mem_pEdges _ _) _ hx0_raw).1
    · exact hsym _ _ (hbn_raw e0 (mkE_mem_pEdges _ _) _ hx0_raw).2
    · exact hsym _ _ (hbn_raw e1 (mkE_mem_pEdges _ _) _ hx0_raw).2
    · exact hsym _ _ (hbn_raw e2 (mkE_mem_pEdges _ _) _ hx0_raw).2
    · exact hxor0_ne1
    · exact hxor1_ne0
    · exact hsym _ _ (hbn_raw e0 (mkE_mem_pEdges _ _) _ hx1_raw).1
    · exact hsym _ _ (hbn_raw e1 (mkE_mem_pEdges _ _) _ hx1_raw).1
    · exact hsym _ _ (hbn_raw e2 (mkE_mem_pEdges _ _) _ hx1_raw).1
    · exact hsym _ _ (hbn_raw e0 (mkE_mem_pEdges _ _) _ hx1_raw).2
    · exact hsym _ _ (hbn_raw e1 (mkE_mem_pEdges _ _) _ hx1_raw).2
    · exact hsym _ _ (hbn_raw e2 (mkE_mem_pEdges _ _) _ hx1_raw).2
    · exact hsym _ _ hxor0_ne1
  let resB : Fin 9 → ({x : St 1 // x ∈ B} → Bool) := fun i a => F i a.1
  have hinj : Function.Injective resB := by
    intro i j hEq
    by_contra hij
    rcases hF_diff i j hij with ⟨x, hxA, hdiff⟩
    by_cases hx0 : x = x0
    · subst hx0; rw [(hF_xy i).1, (hF_xy j).1] at hdiff; exact hdiff rfl
    · by_cases hy0 : x = y0
      · subst hy0; rw [(hF_xy i).2, (hF_xy j).2] at hdiff; exact hdiff rfl
      · have hxB : x ∈ B := Finset.mem_sdiff.mpr ⟨hxA, by simp [hx0, hy0]⟩
        exact hdiff (congrFun hEq ⟨x, hxB⟩)
  have hle := Fintype.card_le_of_injective resB hinj
  simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hle
  have hpow : 2 ^ B.card ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) hB_card
  omega

-- =========================================================================
-- SECTION 7B: Finite decision engine + sorting helpers for k = 2 (min 8)
-- =========================================================================

private def bbit (m i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1

private def bnNbBit (m : Nat) (j : Nat) : Bool :=
  match j with
  | 0 => bbit m 0 && !bbit m 1
  | 1 => bbit m 1 && !bbit m 2
  | 2 => bbit m 2 && !bbit m 3
  | 3 => !bbit m 0 && bbit m 1
  | 4 => !bbit m 1 && bbit m 2
  | _ => !bbit m 2 && bbit m 3

private def vec4 (a0 a1 a2 a3 j : Nat) : Nat :=
  (if bnNbBit a0 j then 1 else 0) +
  (if bnNbBit a1 j then 2 else 0) +
  (if bnNbBit a2 j then 4 else 0) +
  (if bnNbBit a3 j then 8 else 0)

private def vec5 (a0 a1 a2 a3 a4 j : Nat) : Nat :=
  (if bnNbBit a0 j then 1 else 0) +
  (if bnNbBit a1 j then 2 else 0) +
  (if bnNbBit a2 j then 4 else 0) +
  (if bnNbBit a3 j then 8 else 0) +
  (if bnNbBit a4 j then 16 else 0)

private def okSingle4 (a0 a1 a2 a3 : Nat) : Bool :=
  let v0 := vec4 a0 a1 a2 a3 0
  let v1 := vec4 a0 a1 a2 a3 1
  let v2 := vec4 a0 a1 a2 a3 2
  let v3 := vec4 a0 a1 a2 a3 3
  let v4 := vec4 a0 a1 a2 a3 4
  let v5 := vec4 a0 a1 a2 a3 5
  v0 != 0 && v1 != 0 && v2 != 0 && v3 != 0 && v4 != 0 && v5 != 0 &&
  v0 != v1 && v0 != v2 && v0 != v3 && v0 != v4 && v0 != v5 &&
  v1 != v2 && v1 != v3 && v1 != v4 && v1 != v5 &&
  v2 != v3 && v2 != v4 && v2 != v5 &&
  v3 != v4 && v3 != v5 &&
  v4 != v5

private def v10 : List (Nat × Nat × Nat × Nat) :=
  [(2,4,11,13), (2,5,6,9), (2,6,9,13), (3,5,6,9), (4,6,9,10),
   (4,6,9,11), (5,6,9,10), (5,6,9,11), (6,9,10,12), (6,9,10,13)]

private def checkAllSorted : Bool :=
  (List.range 16).all fun a0 =>
    (List.range 16).all fun a1 =>
      if a0 > a1 then true else
      (List.range 16).all fun a2 =>
        if a1 > a2 then true else
        (List.range 16).all fun a3 =>
          if a2 > a3 then true else
          if okSingle4 a0 a1 a2 a3 then (a0, a1, a2, a3) ∈ v10 else true

private theorem h_checkAllSorted : checkAllSorted = true := by decide

private def picks1 (t : Nat × Nat × Nat × Nat) : List (Nat × Nat × Nat × Nat) :=
  let (a, b, c, d) := t
  [(a,b,c,d), (b,a,c,d), (c,a,b,d), (d,a,b,c)]

private def perms3 (a b c : Nat) : List (Nat × Nat × Nat) :=
  [(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)]

private def perms4 (t : Nat × Nat × Nat × Nat) : List (Nat × Nat × Nat × Nat) :=
  (picks1 t).flatMap fun (x, y, z, w) => (perms3 y z w).map fun (b, c, d) => (x, b, c, d)

private def noCollision4 (t0 t1 : Nat × Nat × Nat × Nat) : Bool :=
  let (a0,a1,a2,a3) := t0
  let (b0,b1,b2,b3) := t1
  (List.range 6).all fun i =>
    (List.range 6).all fun j =>
      vec4 a0 a1 a2 a3 i != vec4 b0 b1 b2 b3 j

private def checkShared : Bool :=
  v10.all fun t0 =>
    v10.all fun t1 =>
      (perms4 t1).all fun p1 =>
        !(noCollision4 t0 p1)

private theorem h_checkShared : checkShared = true := by decide

private def noCollision5 (v a0 a1 a2 u b0 b1 b2 : Nat) : Bool :=
  (List.range 6).all fun i =>
    (List.range 6).all fun j =>
      vec5 0 v a0 a1 a2 i != vec5 u 0 b0 b1 b2 j

private def checkDisj : Bool :=
  v10.all fun t0 =>
    (picks1 t0).all fun (v, a0, a1, a2) =>
      v10.all fun t1 =>
        (picks1 t1).all fun (u, c0, c1, c2) =>
          (perms3 c0 c1 c2).all fun (b0, b1, b2) =>
            !(noCollision5 v a0 a1 a2 u b0 b1 b2)

private theorem h_checkDisj : checkDisj = true := by decide

private lemma sorted_mem_v10 {a0 a1 a2 a3 : Nat}
    (h0 : a0 < 16) (h1 : a1 < 16) (h2 : a2 < 16) (h3 : a3 < 16)
    (hs0 : a0 ≤ a1) (hs1 : a1 ≤ a2) (hs2 : a2 ≤ a3)
    (hok : okSingle4 a0 a1 a2 a3 = true) :
    (a0, a1, a2, a3) ∈ v10 := by
  have hall := h_checkAllSorted
  dsimp only [checkAllSorted] at hall
  have h0' := List.all_eq_true.mp hall a0 (List.mem_range.mpr h0)
  have h1' := List.all_eq_true.mp h0' a1 (List.mem_range.mpr h1)
  have h1'' : (if a0 > a1 then true else (List.range 16).all fun a2 => if a1 > a2 then true else (List.range 16).all fun a3 => if a2 > a3 then true else if okSingle4 a0 a1 a2 a3 then decide ((a0, a1, a2, a3) ∈ v10) else true) = true := h1'
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))] at h1''
  have h2' := List.all_eq_true.mp h1'' a2 (List.mem_range.mpr h2)
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))] at h2'
  have h3' := List.all_eq_true.mp h2' a3 (List.mem_range.mpr h3)
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), hok] at h3'
  simp only [↓reduceIte, decide_eq_true_eq] at h3'
  exact h3'

private lemma shared_false {t0 t1 p1 : Nat × Nat × Nat × Nat}
    (ht0 : t0 ∈ v10) (ht1 : t1 ∈ v10) (hp1 : p1 ∈ perms4 t1)
    (hnc : noCollision4 t0 p1 = true) : False := by
  have hall := h_checkShared
  dsimp only [checkShared] at hall
  have h1 := List.all_eq_true.mp hall t0 ht0
  have h2 := List.all_eq_true.mp h1 t1 ht1
  have h3 := List.all_eq_true.mp h2 p1 hp1
  rw [hnc] at h3; exact Bool.false_ne_true h3

private lemma disj_false {t0 t1 : Nat × Nat × Nat × Nat} {v a0 a1 a2 u c0 c1 c2 b0 b1 b2 : Nat}
    (ht0 : t0 ∈ v10) (hp0 : (v, a0, a1, a2) ∈ picks1 t0)
    (ht1 : t1 ∈ v10) (hp1 : (u, c0, c1, c2) ∈ picks1 t1)
    (hpm : (b0, b1, b2) ∈ perms3 c0 c1 c2)
    (hnc : noCollision5 v a0 a1 a2 u b0 b1 b2 = true) : False := by
  have hall := h_checkDisj
  dsimp only [checkDisj] at hall
  have h1 := List.all_eq_true.mp hall t0 ht0
  have h2 := List.all_eq_true.mp h1 (v, a0, a1, a2) hp0
  have h3 := List.all_eq_true.mp h2 t1 ht1
  have h4 := List.all_eq_true.mp h3 (u, c0, c1, c2) hp1
  have h5 := List.all_eq_true.mp h4 (b0, b1, b2) hpm
  rw [hnc] at h5; exact Bool.false_ne_true h5

private lemma b2n2 (b : Bool) : (if b then 2 else 0) = 2 * (if b then 1 else 0) := by cases b <;> rfl
private lemma b2n4 (b : Bool) : (if b then 4 else 0) = 4 * (if b then 1 else 0) := by cases b <;> rfl
private lemma b2n8 (b : Bool) : (if b then 8 else 0) = 8 * (if b then 1 else 0) := by cases b <;> rfl
private lemma b2n16 (b : Bool) : (if b then 16 else 0) = 16 * (if b then 1 else 0) := by cases b <;> rfl

private lemma bool_bit_eq (a b : Bool) (n m : Nat)
    (h : (if a then 1 else 0) + 2 * n = (if b then 1 else 0) + 2 * m) :
    a = b ∧ n = m := by
  cases a <;> cases b <;> simp_all <;> omega

private lemma vec4_zero_imp (a0 a1 a2 a3 j : Nat) (h : vec4 a0 a1 a2 a3 j = 0) :
    bnNbBit a0 j = false ∧ bnNbBit a1 j = false ∧ bnNbBit a2 j = false ∧ bnNbBit a3 j = false := by
  dsimp only [vec4] at h
  cases h0 : bnNbBit a0 j <;> cases h1 : bnNbBit a1 j <;>
  cases h2 : bnNbBit a2 j <;> cases h3 : bnNbBit a3 j <;> simp_all

private lemma vec4_eq_imp (a0 a1 a2 a3 i b0 b1 b2 b3 j : Nat)
    (h : vec4 a0 a1 a2 a3 i = vec4 b0 b1 b2 b3 j) :
    bnNbBit a0 i = bnNbBit b0 j ∧ bnNbBit a1 i = bnNbBit b1 j ∧
    bnNbBit a2 i = bnNbBit b2 j ∧ bnNbBit a3 i = bnNbBit b3 j := by
  dsimp only [vec4] at h
  rw [b2n2, b2n4, b2n8, b2n2, b2n4, b2n8] at h
  have e0 := bool_bit_eq (bnNbBit a0 i) (bnNbBit b0 j)
    ((if bnNbBit a1 i then 1 else 0) + 2 * ((if bnNbBit a2 i then 1 else 0) + 2 * (if bnNbBit a3 i then 1 else 0)))
    ((if bnNbBit b1 j then 1 else 0) + 2 * ((if bnNbBit b2 j then 1 else 0) + 2 * (if bnNbBit b3 j then 1 else 0)))
    (by omega)
  have e1 := bool_bit_eq (bnNbBit a1 i) (bnNbBit b1 j)
    ((if bnNbBit a2 i then 1 else 0) + 2 * (if bnNbBit a3 i then 1 else 0))
    ((if bnNbBit b2 j then 1 else 0) + 2 * (if bnNbBit b3 j then 1 else 0))
    e0.2
  have e2 := bool_bit_eq (bnNbBit a2 i) (bnNbBit b2 j)
    (if bnNbBit a3 i then 1 else 0) (if bnNbBit b3 j then 1 else 0) e1.2
  have e3 : bnNbBit a3 i = bnNbBit b3 j := by
    have h3 := e2.2
    cases ha : bnNbBit a3 i <;> cases hb : bnNbBit b3 j <;> rw [ha, hb] at h3 <;> simp at h3 ⊢
  exact ⟨e0.1, e1.1, e2.1, e3⟩

private lemma vec5_eq_imp (a0 a1 a2 a3 a4 i b0 b1 b2 b3 b4 j : Nat)
    (h : vec5 a0 a1 a2 a3 a4 i = vec5 b0 b1 b2 b3 b4 j) :
    bnNbBit a0 i = bnNbBit b0 j ∧ bnNbBit a1 i = bnNbBit b1 j ∧
    bnNbBit a2 i = bnNbBit b2 j ∧ bnNbBit a3 i = bnNbBit b3 j ∧
    bnNbBit a4 i = bnNbBit b4 j := by
  dsimp only [vec5] at h
  rw [b2n2, b2n4, b2n8, b2n16, b2n2, b2n4, b2n8, b2n16] at h
  have e0 := bool_bit_eq (bnNbBit a0 i) (bnNbBit b0 j)
    ((if bnNbBit a1 i then 1 else 0) + 2 * ((if bnNbBit a2 i then 1 else 0) +
      2 * ((if bnNbBit a3 i then 1 else 0) + 2 * (if bnNbBit a4 i then 1 else 0))))
    ((if bnNbBit b1 j then 1 else 0) + 2 * ((if bnNbBit b2 j then 1 else 0) +
      2 * ((if bnNbBit b3 j then 1 else 0) + 2 * (if bnNbBit b4 j then 1 else 0))))
    (by omega)
  have e1 := bool_bit_eq (bnNbBit a1 i) (bnNbBit b1 j)
    ((if bnNbBit a2 i then 1 else 0) + 2 * ((if bnNbBit a3 i then 1 else 0) + 2 * (if bnNbBit a4 i then 1 else 0)))
    ((if bnNbBit b2 j then 1 else 0) + 2 * ((if bnNbBit b3 j then 1 else 0) + 2 * (if bnNbBit b4 j then 1 else 0)))
    e0.2
  have e2 := bool_bit_eq (bnNbBit a2 i) (bnNbBit b2 j)
    ((if bnNbBit a3 i then 1 else 0) + 2 * (if bnNbBit a4 i then 1 else 0))
    ((if bnNbBit b3 j then 1 else 0) + 2 * (if bnNbBit b4 j then 1 else 0))
    e1.2
  have e3 := bool_bit_eq (bnNbBit a3 i) (bnNbBit b3 j)
    (if bnNbBit a4 i then 1 else 0) (if bnNbBit b4 j then 1 else 0) e2.2
  have e4 : bnNbBit a4 i = bnNbBit b4 j := by
    have h4 := e3.2
    cases ha : bnNbBit a4 i <;> cases hb : bnNbBit b4 j <;> rw [ha, hb] at h4 <;> simp at h4 ⊢
  exact ⟨e0.1, e1.1, e2.1, e3.1, e4⟩

private lemma bnNbBit_zero (j : Nat) : bnNbBit 0 j = false := by
  rcases j with _ | _ | _ | _ | _ | _ <;> rfl

private lemma bnNbBit_15 (j : Nat) : bnNbBit 15 j = false := by
  rcases j with _ | _ | _ | _ | _ | _ <;> rfl

private def mask2 (h : Fin 2) (x : St 2) : Nat :=
  (if pBit (mkV h ⟨0, by omega⟩) x then 1 else 0) +
  (if pBit (mkV h ⟨1, by omega⟩) x then 2 else 0) +
  (if pBit (mkV h ⟨2, by omega⟩) x then 4 else 0) +
  (if pBit (mkV h ⟨3, by omega⟩) x then 8 else 0)

private lemma mask2_lt (h : Fin 2) (x : St 2) : mask2 h x < 16 := by
  dsimp only [mask2]
  cases pBit (mkV h ⟨0, by omega⟩) x <;> cases pBit (mkV h ⟨1, by omega⟩) x <;>
  cases pBit (mkV h ⟨2, by omega⟩) x <;> cases pBit (mkV h ⟨3, by omega⟩) x <;> decide

private lemma bbit_mask2 (h : Fin 2) (x : St 2) (i : Fin 4) :
    bbit (mask2 h x) i.val = pBit (mkV h i) x := by
  fin_cases i
  all_goals
    dsimp only [bbit, mask2]
    cases pBit (mkV h ⟨0, by omega⟩) x <;> cases pBit (mkV h ⟨1, by omega⟩) x <;>
    cases pBit (mkV h ⟨2, by omega⟩) x <;> cases pBit (mkV h ⟨3, by omega⟩) x <;> rfl

private def bnNbFn2 (h : Fin 2) (j : Nat) (x : St 2) : Bool :=
  match j with
  | 0 => pBN (mkE h ⟨0, by omega⟩) x
  | 1 => pBN (mkE h ⟨1, by omega⟩) x
  | 2 => pBN (mkE h ⟨2, by omega⟩) x
  | 3 => pNB (mkE h ⟨0, by omega⟩) x
  | 4 => pNB (mkE h ⟨1, by omega⟩) x
  | _ => pNB (mkE h ⟨2, by omega⟩) x

private lemma bnNbBit_mask2 (h : Fin 2) (x : St 2) (j : Nat) (hj : j < 6) :
    bnNbBit (mask2 h x) j = bnNbFn2 h j x := by
  have hb0 := bbit_mask2 h x ⟨0, by omega⟩
  have hb1 := bbit_mask2 h x ⟨1, by omega⟩
  have hb2 := bbit_mask2 h x ⟨2, by omega⟩
  have hb3 := bbit_mask2 h x ⟨3, by omega⟩
  have he01 : (mkE h ⟨0, by omega⟩).1 = mkV h ⟨0, by omega⟩ := rfl
  have he02 : (mkE h ⟨0, by omega⟩).2 = mkV h ⟨1, by omega⟩ := rfl
  have he11 : (mkE h ⟨1, by omega⟩).1 = mkV h ⟨1, by omega⟩ := rfl
  have he12 : (mkE h ⟨1, by omega⟩).2 = mkV h ⟨2, by omega⟩ := rfl
  have he21 : (mkE h ⟨2, by omega⟩).1 = mkV h ⟨2, by omega⟩ := rfl
  have he22 : (mkE h ⟨2, by omega⟩).2 = mkV h ⟨3, by omega⟩ := rfl
  rcases j with _ | _ | _ | _ | _ | _ | j'
  · simp only [bnNbBit, bnNbFn2, pBN, pNeg, he01, he02, hb0, hb1]
  · simp only [bnNbBit, bnNbFn2, pBN, pNeg, he11, he12, hb1, hb2]
  · simp only [bnNbBit, bnNbFn2, pBN, pNeg, he21, he22, hb2, hb3]
  · simp only [bnNbBit, bnNbFn2, pNB, pNeg, he01, he02, hb0, hb1]
  · simp only [bnNbBit, bnNbFn2, pNB, pNeg, he11, he12, hb1, hb2]
  · simp only [bnNbBit, bnNbFn2, pNB, pNeg, he21, he22, hb2, hb3]
  · omega

private lemma sort3_exists {α : Type} (p0 p1 p2 : Nat × α) :
    ∃ q0 q1 q2 : Nat × α,
      q0.1 ≤ q1.1 ∧ q1.1 ≤ q2.1 ∧
      (∀ z, z = q0 ∨ z = q1 ∨ z = q2 ↔ z = p0 ∨ z = p1 ∨ z = p2) ∧
      (p0.1, p1.1, p2.1) ∈ perms3 q0.1 q1.1 q2.1 := by
  by_cases h01 : p0.1 ≤ p1.1
  · by_cases h12 : p1.1 ≤ p2.1
    · exact ⟨p0, p1, p2, h01, h12, fun _ => Iff.rfl, by simp [perms3]⟩
    · by_cases h02 : p0.1 ≤ p2.1
      · exact ⟨p0, p2, p1, h02, by omega, fun z => by constructor <;> rintro (h | h | h) <;> simp [h], by simp [perms3]⟩
      · exact ⟨p2, p0, p1, by omega, h01, fun z => by constructor <;> rintro (h | h | h) <;> simp [h], by simp [perms3]⟩
  · by_cases h02 : p0.1 ≤ p2.1
    · exact ⟨p1, p0, p2, by omega, h02, fun z => by constructor <;> rintro (h | h | h) <;> simp [h], by simp [perms3]⟩
    · by_cases h12 : p1.1 ≤ p2.1
      · exact ⟨p1, p2, p0, h12, by omega, fun z => by constructor <;> rintro (h | h | h) <;> simp [h], by simp [perms3]⟩
      · exact ⟨p2, p1, p0, by omega, by omega, fun z => by constructor <;> rintro (h | h | h) <;> simp [h], by simp [perms3]⟩

private lemma insert_sorted3 {α : Type} (v : Nat × α) (q0 q1 q2 : Nat × α)
    (h01 : q0.1 ≤ q1.1) (h12 : q1.1 ≤ q2.1) :
    ∃ s0 s1 s2 s3 : Nat × α,
      s0.1 ≤ s1.1 ∧ s1.1 ≤ s2.1 ∧ s2.1 ≤ s3.1 ∧
      (∀ z, z = s0 ∨ z = s1 ∨ z = s2 ∨ z = s3 ↔ z = v ∨ z = q0 ∨ z = q1 ∨ z = q2) ∧
      (v.1, q0.1, q1.1, q2.1) ∈ picks1 (s0.1, s1.1, s2.1, s3.1) := by
  by_cases hv0 : v.1 ≤ q0.1
  · exact ⟨v, q0, q1, q2, hv0, h01, h12, fun _ => Iff.rfl, by simp [picks1]⟩
  · by_cases hv1 : v.1 ≤ q1.1
    · exact ⟨q0, v, q1, q2, by omega, hv1, h12, fun z => by constructor <;> rintro (h | h | h | h) <;> simp [h], by simp [picks1]⟩
    · by_cases hv2 : v.1 ≤ q2.1
      · exact ⟨q0, q1, v, q2, h01, by omega, hv2, fun z => by constructor <;> rintro (h | h | h | h) <;> simp [h], by simp [picks1]⟩
      · exact ⟨q0, q1, q2, v, h01, h12, by omega, fun z => by constructor <;> rintro (h | h | h | h) <;> simp [h], by simp [picks1]⟩

private lemma sort4_exists {α : Type} (p0 p1 p2 p3 : Nat × α) :
    ∃ s0 s1 s2 s3 : Nat × α,
      s0.1 ≤ s1.1 ∧ s1.1 ≤ s2.1 ∧ s2.1 ≤ s3.1 ∧
      (∀ z, z = s0 ∨ z = s1 ∨ z = s2 ∨ z = s3 ↔ z = p0 ∨ z = p1 ∨ z = p2 ∨ z = p3) := by
  rcases sort3_exists p1 p2 p3 with ⟨q0, q1, q2, h01, h12, hset3, _⟩
  rcases insert_sorted3 p0 q0 q1 q2 h01 h12 with ⟨s0, s1, s2, s3, hs0, hs1, hs2, hset4, _⟩
  refine ⟨s0, s1, s2, s3, hs0, hs1, hs2, fun z => ?_⟩
  rw [hset4]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr ((hset3 z).mp (Or.inl h))
    · exact Or.inr ((hset3 z).mp (Or.inr (Or.inl h)))
    · exact Or.inr ((hset3 z).mp (Or.inr (Or.inr h)))
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ((hset3 z).mpr h)

private lemma mem_perms4_of_sort (a0 a1 a2 a3 : Nat) :
    ∃ s0 s1 s2 s3 : Nat,
      s0 ≤ s1 ∧ s1 ≤ s2 ∧ s2 ≤ s3 ∧
      (∀ z, z = s0 ∨ z = s1 ∨ z = s2 ∨ z = s3 ↔ z = a0 ∨ z = a1 ∨ z = a2 ∨ z = a3) ∧
      (a0, a1, a2, a3) ∈ perms4 (s0, s1, s2, s3) := by
  rcases sort3_exists (a1, ()) (a2, ()) (a3, ()) with ⟨⟨q0, _⟩, ⟨q1, _⟩, ⟨q2, _⟩, h01, h12, hset3, hpm3⟩
  rcases insert_sorted3 (a0, ()) (q0, ()) (q1, ()) (q2, ()) h01 h12 with
    ⟨⟨s0, _⟩, ⟨s1, _⟩, ⟨s2, _⟩, ⟨s3, _⟩, hs0, hs1, hs2, hset4, hpk⟩
  refine ⟨s0, s1, s2, s3, hs0, hs1, hs2, ?_, ?_⟩
  · intro z
    have h4 := hset4 (z, ())
    have h3 := hset3 (z, ())
    simp only [Prod.mk.injEq, and_true] at h4 h3
    rw [h4]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (h3.mp h)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (h3.mpr h)
  · dsimp only [perms4]
    exact List.mem_flatMap.mpr ⟨(a0, q0, q1, q2), hpk, List.mem_map.mpr ⟨(a1, a2, a3), hpm3, rfl⟩⟩

private lemma finset_card_le_four {α : Type} [DecidableEq α] {R : Finset α} (x0 : α) (hR : R.card ≤ 4) :
    ∃ r0 r1 r2 r3 : α,
      (r0 = x0 ∨ r0 ∈ R) ∧ (r1 = x0 ∨ r1 ∈ R) ∧ (r2 = x0 ∨ r2 ∈ R) ∧ (r3 = x0 ∨ r3 ∈ R) ∧
      ∀ x ∈ R, x = r0 ∨ x = r1 ∨ x = r2 ∨ x = r3 := by
  have hlen : R.toList.length ≤ 4 := by rw [Finset.length_toList]; exact hR
  have hmem : ∀ x, x ∈ R ↔ x ∈ R.toList := fun x => Finset.mem_toList.symm
  cases hl : R.toList with
  | nil =>
    refine ⟨x0, x0, x0, x0, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, fun x hx => ?_⟩
    rw [hmem, hl] at hx; simp at hx
  | cons a l1 =>
    cases l1 with
    | nil =>
      refine ⟨a, x0, x0, x0, Or.inr ((hmem a).mpr (by simp [hl])), Or.inl rfl, Or.inl rfl, Or.inl rfl, fun x hx => ?_⟩
      rw [hmem, hl] at hx; simp at hx; left; exact hx
    | cons b l2 =>
      cases l2 with
      | nil =>
        refine ⟨a, b, x0, x0, Or.inr ((hmem a).mpr (by simp [hl])), Or.inr ((hmem b).mpr (by simp [hl])), Or.inl rfl, Or.inl rfl, fun x hx => ?_⟩
        rw [hmem, hl] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
      | cons c l3 =>
        cases l3 with
        | nil =>
          refine ⟨a, b, c, x0, Or.inr ((hmem a).mpr (by simp [hl])), Or.inr ((hmem b).mpr (by simp [hl])), Or.inr ((hmem c).mpr (by simp [hl])), Or.inl rfl, fun x hx => ?_⟩
          rw [hmem, hl] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl))
        | cons d l4 =>
          cases l4 with
          | nil =>
            refine ⟨a, b, c, d, Or.inr ((hmem a).mpr (by simp [hl])), Or.inr ((hmem b).mpr (by simp [hl])), Or.inr ((hmem c).mpr (by simp [hl])), Or.inr ((hmem d).mpr (by simp [hl])), fun x hx => ?_⟩
            rw [hmem, hl] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            exact hx
          | cons e l5 =>
            rw [hl] at hlen; simp at hlen; omega

private lemma finset_card_le_three {α : Type} [DecidableEq α] {R : Finset α} (x0 : α) (hR : R.card ≤ 3) :
    ∃ r0 r1 r2 : α,
      (r0 = x0 ∨ r0 ∈ R) ∧ (r1 = x0 ∨ r1 ∈ R) ∧ (r2 = x0 ∨ r2 ∈ R) ∧
      ∀ x ∈ R, x = r0 ∨ x = r1 ∨ x = r2 := by
  have hlen : R.toList.length ≤ 3 := by rw [Finset.length_toList]; exact hR
  have hmem : ∀ x, x ∈ R ↔ x ∈ R.toList := fun x => Finset.mem_toList.symm
  cases hl : R.toList with
  | nil =>
    refine ⟨x0, x0, x0, Or.inl rfl, Or.inl rfl, Or.inl rfl, fun x hx => ?_⟩
    rw [hmem, hl] at hx; simp at hx
  | cons a l1 =>
    cases l1 with
    | nil =>
      refine ⟨a, x0, x0, Or.inr ((hmem a).mpr (by simp [hl])), Or.inl rfl, Or.inl rfl, fun x hx => ?_⟩
      rw [hmem, hl] at hx; simp at hx; left; exact hx
    | cons b l2 =>
      cases l2 with
      | nil =>
        refine ⟨a, b, x0, Or.inr ((hmem a).mpr (by simp [hl])), Or.inr ((hmem b).mpr (by simp [hl])), Or.inl rfl, fun x hx => ?_⟩
        rw [hmem, hl] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
      | cons c l3 =>
        cases l3 with
        | nil =>
          refine ⟨a, b, c, Or.inr ((hmem a).mpr (by simp [hl])), Or.inr ((hmem b).mpr (by simp [hl])), Or.inr ((hmem c).mpr (by simp [hl])), fun x hx => ?_⟩
          rw [hmem, hl] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          exact hx
        | cons d l4 =>
          rw [hl] at hlen; simp at hlen; omega

private lemma k2_ok_of_cover (A : Finset (St 2))
    (hfn_nz : ∀ (h : Fin 2) (j : Nat), j < 6 → ∃ x ∈ A, bnNbFn2 h j x ≠ false)
    (hfn_ne : ∀ (h1 h2 : Fin 2) (j1 j2 : Nat), j1 < 6 → j2 < 6 → (h1 ≠ h2 ∨ j1 ≠ j2) →
      ∃ x ∈ A, bnNbFn2 h1 j1 x ≠ bnNbFn2 h2 j2 x)
    (h : Fin 2) (s0 s1 s2 s3 : Nat)
    (hcov : ∀ x ∈ A, mask2 h x = 0 ∨ mask2 h x = 15 ∨ mask2 h x = s0 ∨ mask2 h x = s1 ∨ mask2 h x = s2 ∨ mask2 h x = s3) :
    okSingle4 s0 s1 s2 s3 = true := by
  have hvnz : ∀ j, j < 6 → (vec4 s0 s1 s2 s3 j != 0) = true := by
    intro j hj
    rw [bne_iff_ne]
    intro h0
    rcases vec4_zero_imp s0 s1 s2 s3 j h0 with ⟨e0, e1, e2, e3⟩
    rcases hfn_nz h j hj with ⟨x, hxA, hdiff⟩
    rw [← bnNbBit_mask2 h x j hj] at hdiff
    rcases hcov x hxA with hm | hm | hm | hm | hm | hm <;> rw [hm] at hdiff
    · exact hdiff (bnNbBit_zero j)
    · exact hdiff (bnNbBit_15 j)
    · exact hdiff e0
    · exact hdiff e1
    · exact hdiff e2
    · exact hdiff e3
  have hvne : ∀ i j, i < 6 → j < 6 → i ≠ j → (vec4 s0 s1 s2 s3 i != vec4 s0 s1 s2 s3 j) = true := by
    intro i j hi hj hij
    rw [bne_iff_ne]
    intro hEq
    rcases vec4_eq_imp s0 s1 s2 s3 i s0 s1 s2 s3 j hEq with ⟨e0, e1, e2, e3⟩
    rcases hfn_ne h h i j hi hj (Or.inr hij) with ⟨x, hxA, hdiff⟩
    rw [← bnNbBit_mask2 h x i hi, ← bnNbBit_mask2 h x j hj] at hdiff
    rcases hcov x hxA with hm | hm | hm | hm | hm | hm <;> rw [hm] at hdiff
    · rw [bnNbBit_zero, bnNbBit_zero] at hdiff; exact hdiff rfl
    · rw [bnNbBit_15, bnNbBit_15] at hdiff; exact hdiff rfl
    · exact hdiff e0
    · exact hdiff e1
    · exact hdiff e2
    · exact hdiff e3
  dsimp only [okSingle4]
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvnz 0 (by omega), hvnz 1 (by omega)⟩, hvnz 2 (by omega)⟩, hvnz 3 (by omega)⟩, hvnz 4 (by omega)⟩, hvnz 5 (by omega)⟩,
    hvne 0 1 (by omega) (by omega) (by omega)⟩, hvne 0 2 (by omega) (by omega) (by omega)⟩, hvne 0 3 (by omega) (by omega) (by omega)⟩, hvne 0 4 (by omega) (by omega) (by omega)⟩, hvne 0 5 (by omega) (by omega) (by omega)⟩,
    hvne 1 2 (by omega) (by omega) (by omega)⟩, hvne 1 3 (by omega) (by omega) (by omega)⟩, hvne 1 4 (by omega) (by omega) (by omega)⟩, hvne 1 5 (by omega) (by omega) (by omega)⟩,
    hvne 2 3 (by omega) (by omega) (by omega)⟩, hvne 2 4 (by omega) (by omega) (by omega)⟩, hvne 2 5 (by omega) (by omega) (by omega)⟩,
    hvne 3 4 (by omega) (by omega) (by omega)⟩, hvne 3 5 (by omega) (by omega) (by omega)⟩,
    hvne 4 5 (by omega) (by omega) (by omega)⟩

private lemma k2_shared_false (A : Finset (St 2)) (hcard : A.card ≤ 7)
    (x0 y0 x1 y1 : St 2) (hx0A : x0 ∈ A) (hy0A : y0 ∈ A) (hx1A : x1 ∈ A) (hy1A : y1 ∈ A)
    (hm0_x0 : mask2 ⟨0, by omega⟩ x0 = 0) (hm0_y0 : mask2 ⟨0, by omega⟩ y0 = 15)
    (hm1_x0y0 : mask2 ⟨1, by omega⟩ x0 = mask2 ⟨1, by omega⟩ y0)
    (hm1_x1 : mask2 ⟨1, by omega⟩ x1 = 0) (hm1_y1 : mask2 ⟨1, by omega⟩ y1 = 15)
    (hm0_x1y1 : mask2 ⟨0, by omega⟩ x1 = mask2 ⟨0, by omega⟩ y1)
    (hfn_nz : ∀ (h : Fin 2) (j : Nat), j < 6 → ∃ x ∈ A, bnNbFn2 h j x ≠ false)
    (hfn_ne : ∀ (h1 h2 : Fin 2) (j1 j2 : Nat), j1 < 6 → j2 < 6 → (h1 ≠ h2 ∨ j1 ≠ j2) →
      ∃ x ∈ A, bnNbFn2 h1 j1 x ≠ bnNbFn2 h2 j2 x)
    (hshare : x0 = x1 ∨ x0 = y1 ∨ y0 = x1 ∨ y0 = y1) : False := by
  have hx0_ne_y0 : x0 ≠ y0 := fun hEq => by rw [hEq, hm0_y0] at hm0_x0; omega
  have hx1_ne_y1 : x1 ≠ y1 := fun hEq => by rw [hEq, hm1_y1] at hm1_x1; omega
  have h0ne1 : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
  let E : Finset (St 2) := {x0, y0, x1, y1}
  have hE_sub : E ⊆ A := by
    intro z hz; simp only [E, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz | hz | hz <;> rw [hz] <;> assumption
  have huv : (mask2 ⟨1, by omega⟩ x0 = 0 ∨ mask2 ⟨1, by omega⟩ x0 = 15) ∧
             (mask2 ⟨0, by omega⟩ x1 = 0 ∨ mask2 ⟨0, by omega⟩ x1 = 15) := by
    rcases hshare with hEq | hEq | hEq | hEq
    · exact ⟨Or.inl (by rw [hEq, hm1_x1]), Or.inl (by rw [← hEq, hm0_x0])⟩
    · exact ⟨Or.inr (by rw [hEq, hm1_y1]), Or.inl (by rw [hm0_x1y1, ← hEq, hm0_x0])⟩
    · exact ⟨Or.inl (by rw [hm1_x0y0, hEq, hm1_x1]), Or.inr (by rw [← hEq, hm0_y0])⟩
    · exact ⟨Or.inr (by rw [hm1_x0y0, hEq, hm1_y1]), Or.inr (by rw [hm0_x1y1, ← hEq, hm0_y0])⟩
  have hE_card : 3 ≤ E.card := by
    have hne_both : ¬(x1 ∈ ({x0, y0} : Finset (St 2)) ∧ y1 ∈ ({x0, y0} : Finset (St 2))) := by
      rintro ⟨hx1in, hy1in⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1in hy1in
      rcases hx1in with h1 | h1 <;> rcases hy1in with h2 | h2
      · exact hx1_ne_y1 (h1.trans h2.symm)
      · rw [h1] at hm1_x1; rw [h2] at hm1_y1; rw [hm1_x1, hm1_y1] at hm1_x0y0; omega
      · rw [h1] at hm1_x1; rw [h2] at hm1_y1; rw [hm1_x1, hm1_y1] at hm1_x0y0; omega
      · exact hx1_ne_y1 (h1.trans h2.symm)
    by_cases hx1in : x1 ∈ ({x0, y0} : Finset (St 2))
    · have hy1n : y1 ∉ ({x0, y0} : Finset (St 2)) := fun hy => hne_both ⟨hx1in, hy⟩
      have hsub3 : ({y1, x0, y0} : Finset (St 2)) ⊆ E := by
        intro z hz; simp only [E, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with hz | hz | hz
        · exact Or.inr (Or.inr (Or.inr hz))
        · exact Or.inl hz
        · exact Or.inr (Or.inl hz)
      have hc3 : ({y1, x0, y0} : Finset (St 2)).card = 3 := by
        rw [Finset.card_insert_of_notMem hy1n, Finset.card_insert_of_notMem (by simp [hx0_ne_y0]), Finset.card_singleton]
      linarith [Finset.card_le_card hsub3]
    · have hsub3 : ({x1, x0, y0} : Finset (St 2)) ⊆ E := by
        intro z hz; simp only [E, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with hz | hz | hz
        · exact Or.inr (Or.inr (Or.inl hz))
        · exact Or.inl hz
        · exact Or.inr (Or.inl hz)
      have hc3 : ({x1, x0, y0} : Finset (St 2)).card = 3 := by
        rw [Finset.card_insert_of_notMem hx1in, Finset.card_insert_of_notMem (by simp [hx0_ne_y0]), Finset.card_singleton]
      linarith [Finset.card_le_card hsub3]
  let R := A \ E
  have hR_card : R.card ≤ 4 := by
    have := Finset.card_sdiff_add_card_eq_card hE_sub; dsimp only [R]; omega
  rcases finset_card_le_four x0 hR_card with ⟨r0, r1, r2, r3, _, _, _, _, hRcov⟩
  let p0 := (mask2 ⟨0, by omega⟩ r0, mask2 ⟨1, by omega⟩ r0)
  let p1 := (mask2 ⟨0, by omega⟩ r1, mask2 ⟨1, by omega⟩ r1)
  let p2 := (mask2 ⟨0, by omega⟩ r2, mask2 ⟨1, by omega⟩ r2)
  let p3 := (mask2 ⟨0, by omega⟩ r3, mask2 ⟨1, by omega⟩ r3)
  rcases sort4_exists p0 p1 p2 p3 with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ha01, ha12, ha23, hset4⟩
  have hlt_ab : ∀ z : Nat × Nat, (z = (a0, b0) ∨ z = (a1, b1) ∨ z = (a2, b2) ∨ z = (a3, b3)) →
      z.1 < 16 ∧ z.2 < 16 := by
    intro z hz
    rw [hset4] at hz
    rcases hz with hz | hz | hz | hz <;> rw [hz] <;> exact ⟨mask2_lt _ _, mask2_lt _ _⟩
  have hRmem4 : ∀ x ∈ R,
      (mask2 ⟨0, by omega⟩ x, mask2 ⟨1, by omega⟩ x) = (a0, b0) ∨
      (mask2 ⟨0, by omega⟩ x, mask2 ⟨1, by omega⟩ x) = (a1, b1) ∨
      (mask2 ⟨0, by omega⟩ x, mask2 ⟨1, by omega⟩ x) = (a2, b2) ∨
      (mask2 ⟨0, by omega⟩ x, mask2 ⟨1, by omega⟩ x) = (a3, b3) := by
    intro x hxR
    rw [hset4]
    rcases hRcov x hxR with hx | hx | hx | hx <;> rw [hx]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hcov0 : ∀ x ∈ A, mask2 ⟨0, by omega⟩ x = 0 ∨ mask2 ⟨0, by omega⟩ x = 15 ∨
      mask2 ⟨0, by omega⟩ x = a0 ∨ mask2 ⟨0, by omega⟩ x = a1 ∨
      mask2 ⟨0, by omega⟩ x = a2 ∨ mask2 ⟨0, by omega⟩ x = a3 := by
    intro x hxA
    by_cases hxE : x ∈ E
    · simp only [E, Finset.mem_insert, Finset.mem_singleton] at hxE
      rcases hxE with hx | hx | hx | hx <;> rw [hx]
      · left; exact hm0_x0
      · right; left; exact hm0_y0
      · rcases huv.2 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
      · rw [← hm0_x1y1]; rcases huv.2 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
    · rcases hRmem4 x (Finset.mem_sdiff.mpr ⟨hxA, hxE⟩) with h | h | h | h <;>
        simp only [Prod.mk.injEq] at h
      · exact Or.inr (Or.inr (Or.inl h.1))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h.1)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.1))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h.1))))
  have ht0_v10 : (a0, a1, a2, a3) ∈ v10 :=
    sorted_mem_v10 (hlt_ab _ (Or.inl rfl)).1 (hlt_ab _ (Or.inr (Or.inl rfl))).1
      (hlt_ab _ (Or.inr (Or.inr (Or.inl rfl)))).1 (hlt_ab _ (Or.inr (Or.inr (Or.inr rfl)))).1
      ha01 ha12 ha23 (k2_ok_of_cover A hfn_nz hfn_ne ⟨0, by omega⟩ a0 a1 a2 a3 hcov0)
  rcases mem_perms4_of_sort b0 b1 b2 b3 with ⟨c0, c1, c2, c3, hc01, hc12, hc23, hcset, hbpm⟩
  have hcov1 : ∀ x ∈ A, mask2 ⟨1, by omega⟩ x = 0 ∨ mask2 ⟨1, by omega⟩ x = 15 ∨
      mask2 ⟨1, by omega⟩ x = c0 ∨ mask2 ⟨1, by omega⟩ x = c1 ∨
      mask2 ⟨1, by omega⟩ x = c2 ∨ mask2 ⟨1, by omega⟩ x = c3 := by
    intro x hxA
    by_cases hxE : x ∈ E
    · simp only [E, Finset.mem_insert, Finset.mem_singleton] at hxE
      rcases hxE with hx | hx | hx | hx <;> rw [hx]
      · rcases huv.1 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
      · rw [← hm1_x0y0]; rcases huv.1 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
      · left; exact hm1_x1
      · right; left; exact hm1_y1
    · have hb : mask2 ⟨1, by omega⟩ x = b0 ∨ mask2 ⟨1, by omega⟩ x = b1 ∨
                mask2 ⟨1, by omega⟩ x = b2 ∨ mask2 ⟨1, by omega⟩ x = b3 := by
        rcases hRmem4 x (Finset.mem_sdiff.mpr ⟨hxA, hxE⟩) with h | h | h | h <;>
          simp only [Prod.mk.injEq] at h
        · exact Or.inl h.2
        · exact Or.inr (Or.inl h.2)
        · exact Or.inr (Or.inr (Or.inl h.2))
        · exact Or.inr (Or.inr (Or.inr h.2))
      exact Or.inr (Or.inr ((hcset (mask2 ⟨1, by omega⟩ x)).mpr hb))
  have hclt : ∀ z, (z = c0 ∨ z = c1 ∨ z = c2 ∨ z = c3) → z < 16 := fun z hz => by
    rw [hcset] at hz
    rcases hz with hz | hz | hz | hz <;> rw [hz]
    · exact (hlt_ab _ (Or.inl rfl)).2
    · exact (hlt_ab _ (Or.inr (Or.inl rfl))).2
    · exact (hlt_ab _ (Or.inr (Or.inr (Or.inl rfl)))).2
    · exact (hlt_ab _ (Or.inr (Or.inr (Or.inr rfl)))).2
  have ht1_v10 : (c0, c1, c2, c3) ∈ v10 :=
    sorted_mem_v10 (hclt c0 (Or.inl rfl)) (hclt c1 (Or.inr (Or.inl rfl)))
      (hclt c2 (Or.inr (Or.inr (Or.inl rfl)))) (hclt c3 (Or.inr (Or.inr (Or.inr rfl))))
      hc01 hc12 hc23 (k2_ok_of_cover A hfn_nz hfn_ne ⟨1, by omega⟩ c0 c1 c2 c3 hcov1)
  have hnc : noCollision4 (a0, a1, a2, a3) (b0, b1, b2, b3) = true := by
    dsimp only [noCollision4]
    rw [List.all_eq_true]; intro i hi
    rw [List.all_eq_true]; intro j hj
    rw [List.mem_range] at hi hj
    rw [bne_iff_ne]; intro hEq
    rcases vec4_eq_imp a0 a1 a2 a3 i b0 b1 b2 b3 j hEq with ⟨e0, e1, e2, e3⟩
    rcases hfn_ne ⟨0, by omega⟩ ⟨1, by omega⟩ i j hi hj (Or.inl h0ne1) with ⟨x, hxA, hdiff⟩
    rw [← bnNbBit_mask2 ⟨0, by omega⟩ x i hi, ← bnNbBit_mask2 ⟨1, by omega⟩ x j hj] at hdiff
    by_cases hxE : x ∈ E
    · simp only [E, Finset.mem_insert, Finset.mem_singleton] at hxE
      rcases hxE with hx | hx | hx | hx
      · rw [hx, hm0_x0, bnNbBit_zero] at hdiff
        rcases huv.1 with h | h <;> rw [h] at hdiff
        · exact hdiff (bnNbBit_zero j).symm
        · exact hdiff (bnNbBit_15 j).symm
      · rw [hx, hm0_y0, bnNbBit_15, ← hm1_x0y0] at hdiff
        rcases huv.1 with h | h <;> rw [h] at hdiff
        · exact hdiff (bnNbBit_zero j).symm
        · exact hdiff (bnNbBit_15 j).symm
      · rw [hx, hm1_x1, bnNbBit_zero] at hdiff
        rcases huv.2 with h | h <;> rw [h] at hdiff
        · exact hdiff (bnNbBit_zero i)
        · exact hdiff (bnNbBit_15 i)
      · rw [hx, hm1_y1, bnNbBit_15, ← hm0_x1y1] at hdiff
        rcases huv.2 with h | h <;> rw [h] at hdiff
        · exact hdiff (bnNbBit_zero i)
        · exact hdiff (bnNbBit_15 i)
    · rcases hRmem4 x (Finset.mem_sdiff.mpr ⟨hxA, hxE⟩) with h | h | h | h <;>
        simp only [Prod.mk.injEq] at h
      · rw [h.1, h.2] at hdiff; exact hdiff e0
      · rw [h.1, h.2] at hdiff; exact hdiff e1
      · rw [h.1, h.2] at hdiff; exact hdiff e2
      · rw [h.1, h.2] at hdiff; exact hdiff e3
  exact shared_false ht0_v10 ht1_v10 hbpm hnc

private lemma k2_disj_false (A : Finset (St 2)) (hcard : A.card ≤ 7)
    (x0 y0 x1 y1 : St 2) (hx0A : x0 ∈ A) (hy0A : y0 ∈ A) (hx1A : x1 ∈ A) (hy1A : y1 ∈ A)
    (hm0_x0 : mask2 ⟨0, by omega⟩ x0 = 0) (hm0_y0 : mask2 ⟨0, by omega⟩ y0 = 15)
    (hm1_x0y0 : mask2 ⟨1, by omega⟩ x0 = mask2 ⟨1, by omega⟩ y0)
    (hm1_x1 : mask2 ⟨1, by omega⟩ x1 = 0) (hm1_y1 : mask2 ⟨1, by omega⟩ y1 = 15)
    (hm0_x1y1 : mask2 ⟨0, by omega⟩ x1 = mask2 ⟨0, by omega⟩ y1)
    (hfn_nz : ∀ (h : Fin 2) (j : Nat), j < 6 → ∃ x ∈ A, bnNbFn2 h j x ≠ false)
    (hfn_ne : ∀ (h1 h2 : Fin 2) (j1 j2 : Nat), j1 < 6 → j2 < 6 → (h1 ≠ h2 ∨ j1 ≠ j2) →
      ∃ x ∈ A, bnNbFn2 h1 j1 x ≠ bnNbFn2 h2 j2 x)
    (h01 : x0 ≠ x1) (h02 : x0 ≠ y1) (h03 : y0 ≠ x1) (h04 : y0 ≠ y1) : False := by
  have hx0_ne_y0 : x0 ≠ y0 := fun hEq => by rw [hEq, hm0_y0] at hm0_x0; omega
  have hx1_ne_y1 : x1 ≠ y1 := fun hEq => by rw [hEq, hm1_y1] at hm1_x1; omega
  have h0ne1 : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
  let E : Finset (St 2) := {x0, y0, x1, y1}
  have hE_sub : E ⊆ A := by
    intro z hz; simp only [E, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz | hz | hz <;> rw [hz] <;> assumption
  have hE_card : E.card = 4 := by
    dsimp only [E]
    rw [Finset.card_insert_of_notMem (by simp [hx0_ne_y0, h01, h02]),
        Finset.card_insert_of_notMem (by simp [h03, h04]),
        Finset.card_insert_of_notMem (by simp [hx1_ne_y1]),
        Finset.card_singleton]
  let R := A \ E
  have hR_card : R.card ≤ 3 := by
    have := Finset.card_sdiff_add_card_eq_card hE_sub; dsimp only [R]; omega
  rcases finset_card_le_three x0 hR_card with ⟨r0, r1, r2, _, _, _, hRcov⟩
  let u := mask2 ⟨1, by omega⟩ x0
  let v := mask2 ⟨0, by omega⟩ x1
  let p0 := (mask2 ⟨0, by omega⟩ r0, mask2 ⟨1, by omega⟩ r0)
  let p1 := (mask2 ⟨0, by omega⟩ r1, mask2 ⟨1, by omega⟩ r1)
  let p2 := (mask2 ⟨0, by omega⟩ r2, mask2 ⟨1, by omega⟩ r2)
  rcases sort3_exists p0 p1 p2 with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ha01, ha12, hset3, _⟩
  have hlt_ab : ∀ z : Nat × Nat, (z = (a0, b0) ∨ z = (a1, b1) ∨ z = (a2, b2)) → z.1 < 16 ∧ z.2 < 16 := by
    intro z hz; rw [hset3] at hz
    rcases hz with hz | hz | hz <;> rw [hz] <;> exact ⟨mask2_lt _ _, mask2_lt _ _⟩
  have hRmem3 : ∀ x ∈ R,
      (mask2 ⟨0, by omega⟩ x, mask2 ⟨1, by omega⟩ x) = (a0, b0) ∨
      (mask2 ⟨0, by omega⟩ x, mask2 ⟨1, by omega⟩ x) = (a1, b1) ∨
      (mask2 ⟨0, by omega⟩ x, mask2 ⟨1, by omega⟩ x) = (a2, b2) := by
    intro x hxR
    rw [hset3]
    rcases hRcov x hxR with hx | hx | hx <;> rw [hx]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases insert_sorted3 (v, ()) (a0, ()) (a1, ()) (a2, ()) ha01 ha12 with
    ⟨⟨s0, _⟩, ⟨s1, _⟩, ⟨s2, _⟩, ⟨s3, _⟩, hs01, hs12, hs23, hset0, hpk0⟩
  have hcov0 : ∀ x ∈ A, mask2 ⟨0, by omega⟩ x = 0 ∨ mask2 ⟨0, by omega⟩ x = 15 ∨
      mask2 ⟨0, by omega⟩ x = s0 ∨ mask2 ⟨0, by omega⟩ x = s1 ∨
      mask2 ⟨0, by omega⟩ x = s2 ∨ mask2 ⟨0, by omega⟩ x = s3 := by
    intro x hxA
    have h0s : ∀ z, z = v ∨ z = a0 ∨ z = a1 ∨ z = a2 → z = s0 ∨ z = s1 ∨ z = s2 ∨ z = s3 := by
      intro z hz; have := (hset0 (z, ())).mpr; simp only [Prod.mk.injEq, and_true] at this; exact this hz
    by_cases hxE : x ∈ E
    · simp only [E, Finset.mem_insert, Finset.mem_singleton] at hxE
      rcases hxE with hx | hx | hx | hx <;> rw [hx]
      · left; exact hm0_x0
      · right; left; exact hm0_y0
      · exact Or.inr (Or.inr (h0s v (Or.inl rfl)))
      · rw [← hm0_x1y1]; exact Or.inr (Or.inr (h0s v (Or.inl rfl)))
    · have ha : mask2 ⟨0, by omega⟩ x = v ∨ mask2 ⟨0, by omega⟩ x = a0 ∨
                mask2 ⟨0, by omega⟩ x = a1 ∨ mask2 ⟨0, by omega⟩ x = a2 := by
        rcases hRmem3 x (Finset.mem_sdiff.mpr ⟨hxA, hxE⟩) with h | h | h <;>
          simp only [Prod.mk.injEq] at h
        · exact Or.inr (Or.inl h.1)
        · exact Or.inr (Or.inr (Or.inl h.1))
        · exact Or.inr (Or.inr (Or.inr h.1))
      exact Or.inr (Or.inr (h0s _ ha))
  have hslt : ∀ z, (z = s0 ∨ z = s1 ∨ z = s2 ∨ z = s3) → z < 16 := fun z hz => by
    have h4 := (hset0 (z, ())).mp; simp only [Prod.mk.injEq, and_true] at h4
    rcases h4 hz with hz | hz | hz | hz <;> rw [hz]
    · exact mask2_lt _ _
    · exact (hlt_ab _ (Or.inl rfl)).1
    · exact (hlt_ab _ (Or.inr (Or.inl rfl))).1
    · exact (hlt_ab _ (Or.inr (Or.inr rfl))).1
  have ht0_v10 : (s0, s1, s2, s3) ∈ v10 :=
    sorted_mem_v10 (hslt s0 (Or.inl rfl)) (hslt s1 (Or.inr (Or.inl rfl)))
      (hslt s2 (Or.inr (Or.inr (Or.inl rfl)))) (hslt s3 (Or.inr (Or.inr (Or.inr rfl))))
      hs01 hs12 hs23 (k2_ok_of_cover A hfn_nz hfn_ne ⟨0, by omega⟩ s0 s1 s2 s3 hcov0)
  rcases sort3_exists (b0, ()) (b1, ()) (b2, ()) with ⟨⟨c0, _⟩, ⟨c1, _⟩, ⟨c2, _⟩, hc01, hc12, hsetb, hpm3⟩
  rcases insert_sorted3 (u, ()) (c0, ()) (c1, ()) (c2, ()) hc01 hc12 with
    ⟨⟨w0, _⟩, ⟨w1, _⟩, ⟨w2, _⟩, ⟨w3, _⟩, hw01, hw12, hw23, hset1, hpk1⟩
  have hcov1 : ∀ x ∈ A, mask2 ⟨1, by omega⟩ x = 0 ∨ mask2 ⟨1, by omega⟩ x = 15 ∨
      mask2 ⟨1, by omega⟩ x = w0 ∨ mask2 ⟨1, by omega⟩ x = w1 ∨
      mask2 ⟨1, by omega⟩ x = w2 ∨ mask2 ⟨1, by omega⟩ x = w3 := by
    intro x hxA
    have h1w : ∀ z, z = u ∨ z = b0 ∨ z = b1 ∨ z = b2 → z = w0 ∨ z = w1 ∨ z = w2 ∨ z = w3 := by
      intro z hz
      have hb3 := (hsetb (z, ())).mpr; simp only [Prod.mk.injEq, and_true] at hb3
      have hw4 := (hset1 (z, ())).mpr; simp only [Prod.mk.injEq, and_true] at hw4
      rcases hz with hz | hb
      · exact hw4 (Or.inl hz)
      · exact hw4 (Or.inr (hb3 hb))
    by_cases hxE : x ∈ E
    · simp only [E, Finset.mem_insert, Finset.mem_singleton] at hxE
      rcases hxE with hx | hx | hx | hx <;> rw [hx]
      · exact Or.inr (Or.inr (h1w u (Or.inl rfl)))
      · rw [← hm1_x0y0]; exact Or.inr (Or.inr (h1w u (Or.inl rfl)))
      · left; exact hm1_x1
      · right; left; exact hm1_y1
    · have hb : mask2 ⟨1, by omega⟩ x = u ∨ mask2 ⟨1, by omega⟩ x = b0 ∨
                mask2 ⟨1, by omega⟩ x = b1 ∨ mask2 ⟨1, by omega⟩ x = b2 := by
        rcases hRmem3 x (Finset.mem_sdiff.mpr ⟨hxA, hxE⟩) with h | h | h <;>
          simp only [Prod.mk.injEq] at h
        · exact Or.inr (Or.inl h.2)
        · exact Or.inr (Or.inr (Or.inl h.2))
        · exact Or.inr (Or.inr (Or.inr h.2))
      exact Or.inr (Or.inr (h1w _ hb))
  have hwlt : ∀ z, (z = w0 ∨ z = w1 ∨ z = w2 ∨ z = w3) → z < 16 := fun z hz => by
    have hw4 := (hset1 (z, ())).mp; simp only [Prod.mk.injEq, and_true] at hw4
    have hb3 := (hsetb (z, ())).mp; simp only [Prod.mk.injEq, and_true] at hb3
    rcases hw4 hz with hz | hc
    · rw [hz]; exact mask2_lt _ _
    · rcases hb3 hc with hz | hz | hz <;> rw [hz]
      · exact (hlt_ab _ (Or.inl rfl)).2
      · exact (hlt_ab _ (Or.inr (Or.inl rfl))).2
      · exact (hlt_ab _ (Or.inr (Or.inr rfl))).2
  have ht1_v10 : (w0, w1, w2, w3) ∈ v10 :=
    sorted_mem_v10 (hwlt w0 (Or.inl rfl)) (hwlt w1 (Or.inr (Or.inl rfl)))
      (hwlt w2 (Or.inr (Or.inr (Or.inl rfl)))) (hwlt w3 (Or.inr (Or.inr (Or.inr rfl))))
      hw01 hw12 hw23 (k2_ok_of_cover A hfn_nz hfn_ne ⟨1, by omega⟩ w0 w1 w2 w3 hcov1)
  have hnc : noCollision5 v a0 a1 a2 u b0 b1 b2 = true := by
    dsimp only [noCollision5]
    rw [List.all_eq_true]; intro i hi
    rw [List.all_eq_true]; intro j hj
    rw [List.mem_range] at hi hj
    rw [bne_iff_ne]; intro hEq
    rcases vec5_eq_imp 0 v a0 a1 a2 i u 0 b0 b1 b2 j hEq with ⟨e0, e1, e2, e3, e4⟩
    rcases hfn_ne ⟨0, by omega⟩ ⟨1, by omega⟩ i j hi hj (Or.inl h0ne1) with ⟨x, hxA, hdiff⟩
    rw [← bnNbBit_mask2 ⟨0, by omega⟩ x i hi, ← bnNbBit_mask2 ⟨1, by omega⟩ x j hj] at hdiff
    by_cases hxE : x ∈ E
    · simp only [E, Finset.mem_insert, Finset.mem_singleton] at hxE
      rcases hxE with hx | hx | hx | hx
      · rw [hx, hm0_x0] at hdiff; exact hdiff e0
      · rw [hx, hm0_y0, ← hm1_x0y0, bnNbBit_15] at hdiff; rw [bnNbBit_zero] at e0; exact hdiff e0
      · rw [hx, hm1_x1] at hdiff; exact hdiff e1
      · rw [hx, hm1_y1, ← hm0_x1y1, bnNbBit_15] at hdiff; rw [bnNbBit_zero] at e1; exact hdiff e1
    · rcases hRmem3 x (Finset.mem_sdiff.mpr ⟨hxA, hxE⟩) with h | h | h <;>
        simp only [Prod.mk.injEq] at h
      · rw [h.1, h.2] at hdiff; exact hdiff e2
      · rw [h.1, h.2] at hdiff; exact hdiff e3
      · rw [h.1, h.2] at hdiff; exact hdiff e4
  exact disj_false ht0_v10 hpk0 ht1_v10 hpk1 hpm3 hnc

private lemma lower_bound_k2 (A : Finset (St 2)) (hcard : A.card ≤ 7)
    (hkeeps_raw : ∀ (S : St 2) (p : Nat) (L : List (St 2 → Bool)),
      (∀ g, g ∈ L ↔ g ∈ pRaw 2 ∨ ∃ v ∈ S, pNeg v = g) →
      ((∃ C : Circuit, Monotone2 C ∧ ReadsBack L.length C ∧ C.output < L.length + C.size ∧
        C.size ≤ p ∧ ∀ f ∈ pNeed 2, ∃ j < L.length + C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      ((∀ h : Fin 2, ∃ v ∈ S, v.val / 4 = h.val) ∧ 13 * 2 - S.card ≤ p))) :
    False := by
  classical
  have hkeeps : ∀ (S : St 2) (p : Nat) (L : List (St 2 → Bool)),
      (∀ g, g ∈ L ↔ g ∈ pRaw 2 ∪ S.image (@pNeg 2)) →
      ((∃ C : Circuit, Monotone2 C ∧ ReadsBack L.length C ∧ C.output < L.length + C.size ∧
        C.size ≤ p ∧ ∀ f ∈ pNeed 2, ∃ j < L.length + C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      ((∀ h : Fin 2, ∃ v ∈ S, v.val / 4 = h.val) ∧ 13 * 2 - S.card ≤ p)) := by
    intro S p L hL
    apply hkeeps_raw S p L
    intro g; rw [hL, Finset.mem_union, Finset.mem_image]
  rcases keeps_implies_edge A hkeeps ⟨0, by omega⟩ with ⟨x0, hx0A, y0, hy0A, hx0y0_in, hx0y0_out⟩
  rcases keeps_implies_edge A hkeeps ⟨1, by omega⟩ with ⟨x1, hx1A, y1, hy1A, hx1y1_in, hx1y1_out⟩
  rcases keeps_implies_bn_nb_distinct (by omega : 0 < 2) A hkeeps with
    ⟨hbn_inj, hnb_inj, hbn_nb_ne, hbn_raw, _⟩
  have hf0_raw : (fun _ : St 2 => false) ∈ pRaw 2 :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))
  have hfn_nz : ∀ (h : Fin 2) (j : Nat), j < 6 → ∃ x ∈ A, bnNbFn2 h j x ≠ false := by
    intro h j hj
    rcases j with _ | _ | _ | _ | _ | _ | j'
    · exact (hbn_raw _ (mkE_mem_pEdges h ⟨0, by omega⟩) _ hf0_raw).1
    · exact (hbn_raw _ (mkE_mem_pEdges h ⟨1, by omega⟩) _ hf0_raw).1
    · exact (hbn_raw _ (mkE_mem_pEdges h ⟨2, by omega⟩) _ hf0_raw).1
    · exact (hbn_raw _ (mkE_mem_pEdges h ⟨0, by omega⟩) _ hf0_raw).2
    · exact (hbn_raw _ (mkE_mem_pEdges h ⟨1, by omega⟩) _ hf0_raw).2
    · exact (hbn_raw _ (mkE_mem_pEdges h ⟨2, by omega⟩) _ hf0_raw).2
    · omega
  have hmkE_inj : ∀ (h1 h2 : Fin 2) (r1 r2 : Fin 3), mkE h1 r1 = mkE h2 r2 → h1 = h2 ∧ r1 = r2 := by
    intro h1 h2 r1 r2 hEq
    have hv := congrArg (fun p : Vtx 2 × Vtx 2 => p.1.val) hEq
    dsimp [mkE] at hv
    have hr1 := r1.isLt; have hr2 := r2.isLt
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  have hfn_ne : ∀ (h1 h2 : Fin 2) (j1 j2 : Nat), j1 < 6 → j2 < 6 → (h1 ≠ h2 ∨ j1 ≠ j2) →
      ∃ x ∈ A, bnNbFn2 h1 j1 x ≠ bnNbFn2 h2 j2 x := by
    intro h1 h2 j1 j2 hj1 hj2 hne
    by_contra hall; push Not at hall
    have hbn_eq : ∀ r1 r2 : Fin 3, (∀ x ∈ A, pBN (mkE h1 r1) x = pBN (mkE h2 r2) x) → h1 = h2 ∧ r1 = r2 :=
      fun r1 r2 h => hmkE_inj h1 h2 r1 r2 (hbn_inj _ _ (mkE_mem_pEdges _ _) (mkE_mem_pEdges _ _) h)
    have hnb_eq : ∀ r1 r2 : Fin 3, (∀ x ∈ A, pNB (mkE h1 r1) x = pNB (mkE h2 r2) x) → h1 = h2 ∧ r1 = r2 :=
      fun r1 r2 h => hmkE_inj h1 h2 r1 r2 (hnb_inj _ _ (mkE_mem_pEdges _ _) (mkE_mem_pEdges _ _) h)
    have hbn_nb_abs : ∀ r1 r2 : Fin 3, (∀ x ∈ A, pBN (mkE h1 r1) x = pNB (mkE h2 r2) x) → False := by
      intro r1 r2 h; rcases hbn_nb_ne _ _ (mkE_mem_pEdges h1 r1) (mkE_mem_pEdges h2 r2) with ⟨x, hxA, hd⟩; exact hd (h x hxA)
    have hnb_bn_abs : ∀ r1 r2 : Fin 3, (∀ x ∈ A, pNB (mkE h1 r1) x = pBN (mkE h2 r2) x) → False := by
      intro r1 r2 h; rcases hbn_nb_ne _ _ (mkE_mem_pEdges h2 r2) (mkE_mem_pEdges h1 r1) with ⟨x, hxA, hd⟩; exact hd (h x hxA).symm
    rcases j1 with _ | _ | _ | _ | _ | _ | j1' <;> (try omega) <;>
    rcases j2 with _ | _ | _ | _ | _ | _ | j2' <;> (try omega) <;>
    dsimp only [bnNbFn2] at hall
    all_goals
      first
      | exact hbn_nb_abs _ _ hall
      | exact hnb_bn_abs _ _ hall
      | (rcases hbn_eq _ _ hall with ⟨hh, hr⟩; have hrv := congrArg Fin.val hr; dsimp only at hrv; rcases hne with hne | hne; exact hne hh; omega)
      | (rcases hnb_eq _ _ hall with ⟨hh, hr⟩; have hrv := congrArg Fin.val hr; dsimp only at hrv; rcases hne with hne | hne; exact hne hh; omega)
  have hm0_x0 : mask2 ⟨0, by omega⟩ x0 = 0 := by
    have h0 : ∀ r : Fin 4, pBit (mkV ⟨0, by omega⟩ r) x0 = false := fun r => by
      dsimp only [pBit]
      rw [decide_eq_false (hx0y0_in (mkV ⟨0, by omega⟩ r) (by have := r.isLt; dsimp [mkV]; omega)).1]
    simp only [mask2, h0]; rfl
  have hm0_y0 : mask2 ⟨0, by omega⟩ y0 = 15 := by
    have h1 : ∀ r : Fin 4, pBit (mkV ⟨0, by omega⟩ r) y0 = true := fun r => by
      dsimp only [pBit]
      rw [decide_eq_true (hx0y0_in (mkV ⟨0, by omega⟩ r) (by have := r.isLt; dsimp [mkV]; omega)).2]
    simp only [mask2, h1]; rfl
  have hm1_x0y0 : mask2 ⟨1, by omega⟩ x0 = mask2 ⟨1, by omega⟩ y0 := by
    have heq : ∀ r : Fin 4, pBit (mkV ⟨1, by omega⟩ r) x0 = pBit (mkV ⟨1, by omega⟩ r) y0 := fun r => by
      dsimp only [pBit]; congr 1
      exact propext (hx0y0_out (mkV ⟨1, by omega⟩ r) (by have := r.isLt; dsimp [mkV]; omega))
    simp only [mask2, heq]
  have hm1_x1 : mask2 ⟨1, by omega⟩ x1 = 0 := by
    have h0 : ∀ r : Fin 4, pBit (mkV ⟨1, by omega⟩ r) x1 = false := fun r => by
      dsimp only [pBit]
      rw [decide_eq_false (hx1y1_in (mkV ⟨1, by omega⟩ r) (by have := r.isLt; dsimp [mkV]; omega)).1]
    simp only [mask2, h0]; rfl
  have hm1_y1 : mask2 ⟨1, by omega⟩ y1 = 15 := by
    have h1 : ∀ r : Fin 4, pBit (mkV ⟨1, by omega⟩ r) y1 = true := fun r => by
      dsimp only [pBit]
      rw [decide_eq_true (hx1y1_in (mkV ⟨1, by omega⟩ r) (by have := r.isLt; dsimp [mkV]; omega)).2]
    simp only [mask2, h1]; rfl
  have hm0_x1y1 : mask2 ⟨0, by omega⟩ x1 = mask2 ⟨0, by omega⟩ y1 := by
    have heq : ∀ r : Fin 4, pBit (mkV ⟨0, by omega⟩ r) x1 = pBit (mkV ⟨0, by omega⟩ r) y1 := fun r => by
      dsimp only [pBit]; congr 1
      exact propext (hx1y1_out (mkV ⟨0, by omega⟩ r) (by have := r.isLt; dsimp [mkV]; omega))
    simp only [mask2, heq]
  by_cases hshare : x0 = x1 ∨ x0 = y1 ∨ y0 = x1 ∨ y0 = y1
  · exact k2_shared_false A hcard x0 y0 x1 y1 hx0A hy0A hx1A hy1A
      hm0_x0 hm0_y0 hm1_x0y0 hm1_x1 hm1_y1 hm0_x1y1 hfn_nz hfn_ne hshare
  · push Not at hshare
    rcases hshare with ⟨h01, h02, h03, h04⟩
    exact k2_disj_false A hcard x0 y0 x1 y1 hx0A hy0A hx1A hy1A
      hm0_x0 hm0_y0 hm1_x0y0 hm1_x1 hm1_y1 hm0_x1y1 hfn_nz hfn_ne h01 h02 h03 h04

end PEqualNP.Outside.L_lib_1542

theorem PEqualNP.Outside.L_lib_1542 :
    ∀ (k rowLimit : Nat), (k = 1 ∨ k = 2) →
      letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
      let V := Fin (4*k)
      let W := Finset V
      let edges : Finset (V × V) := Finset.univ.filter (fun e =>
        e.1.val / 4 = e.2.val / 4 ∧ e.2.val = e.1.val + 1)
      let bit := fun (v : V) (x : W) => decide (v ∈ x)
      let neg := fun (v : V) (x : W) => !(bit v x)
      let same := fun (e : V × V) (x : W) => bit e.1 x == bit e.2 x
      let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit ∪
        edges.image same ∪ edges.image (fun e x => !(same e x))
      let need := Finset.univ.image neg ∪ edges.image (fun e x => neg e.1 x && neg e.2 x) ∪
        edges.image (fun e x => bit e.1 x && neg e.2 x) ∪ edges.image (fun e x => neg e.1 x && bit e.2 x)
      let keeps := fun (A : Finset W) => ∀ (S : W) (p : Nat),
        let L := (raw ∪ S.image neg).toList
        (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
          C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
            ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
        (∀ h : Fin k, ∃ v ∈ S, v.val / 4 = h.val) ∧ 13*k-S.card ≤ p
      (∃ A : Finset W, A.card ≤ rowLimit ∧ keeps A) ↔ 2*k+4 ≤ rowLimit := by
  intro k rowLimit hk12
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  intro V W edges bit neg same raw need keeps
  have hconv_edges : edges = PEqualNP.Outside.L_lib_1542.pEdges k := by
    ext e; simp only [edges, PEqualNP.Outside.L_lib_1542.pEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  have hconv_bit : bit = @PEqualNP.Outside.L_lib_1542.pBit k := by
    funext v x; dsimp only [bit, PEqualNP.Outside.L_lib_1542.pBit]; congr 1
  have hconv_neg : neg = @PEqualNP.Outside.L_lib_1542.pNeg k := by
    funext v x; dsimp only [neg, PEqualNP.Outside.L_lib_1542.pNeg]; rw [hconv_bit]
  have hconv_same : same = @PEqualNP.Outside.L_lib_1542.pSame k := by
    funext e x
    dsimp only [same, PEqualNP.Outside.L_lib_1542.pSame]
    rw [hconv_bit]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
  have hconv_raw : raw = PEqualNP.Outside.L_lib_1542.pRaw k := by
    ext f
    simp only [raw, PEqualNP.Outside.L_lib_1542.pRaw, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, hconv_edges, hconv_bit, hconv_same]
    rfl
  have hconv_need : need = PEqualNP.Outside.L_lib_1542.pNeed k := by
    ext f
    simp only [need, PEqualNP.Outside.L_lib_1542.pNeed, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, hconv_edges, hconv_bit, hconv_neg]
    rfl
  have hL_iff : ∀ (S : W) (g : W → Bool),
      g ∈ (raw ∪ S.image neg).toList ↔
      g ∈ PEqualNP.Outside.L_lib_1542.pRaw k ∨ ∃ v ∈ S, PEqualNP.Outside.L_lib_1542.pNeg v = g := by
    intro S g
    rw [Finset.mem_toList]
    simp only [Finset.mem_union, Finset.mem_image, hconv_raw, hconv_neg]
  have hkeeps_iff : ∀ (A : Finset W), keeps A ↔
      ∀ (S : PEqualNP.Outside.L_lib_1542.St k) (p : Nat) (L : List (PEqualNP.Outside.L_lib_1542.St k → Bool)),
        (∀ g, g ∈ L ↔ g ∈ PEqualNP.Outside.L_lib_1542.pRaw k ∨ ∃ v ∈ S, PEqualNP.Outside.L_lib_1542.pNeg v = g) →
        ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
          C.output < L.length + C.size ∧ C.size ≤ p ∧
          ∀ f ∈ PEqualNP.Outside.L_lib_1542.pNeed k, ∃ j < L.length + C.size,
            ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
        ((∀ h : Fin k, ∃ v ∈ S, v.val / 4 = h.val) ∧ 13 * k - S.card ≤ p)) := by
    intro A
    constructor
    · intro hA S p L hL
      let L0 := (raw ∪ S.image neg).toList
      have h0 := hA S p
      dsimp only at h0
      rw [hconv_need] at h0
      constructor
      · intro hC
        exact h0.mp (PEqualNP.Outside.L_lib_1542.circuit_swap_inputs A p L L0
          (fun g => (hL g).trans (hL_iff S g).symm) hC)
      · intro hR
        exact PEqualNP.Outside.L_lib_1542.circuit_swap_inputs A p L0 L
          (fun g => (hL_iff S g).trans (hL g).symm) (h0.mpr hR)
    · intro hA S p
      dsimp only
      rw [hconv_need]
      exact hA S p (raw ∪ S.image neg).toList (hL_iff S)
  constructor
  · rintro ⟨A, hAcard, hAkeeps⟩
    have hAk := (hkeeps_iff A).mp hAkeeps
    rcases hk12 with rfl | rfl
    · by_contra hlt
      exact PEqualNP.Outside.L_lib_1542.lower_bound_k1 A (le_trans hAcard (Nat.le_of_lt_succ (Nat.lt_of_not_le hlt))) hAk
    · by_contra hlt
      exact PEqualNP.Outside.L_lib_1542.lower_bound_k2 A (le_trans hAcard (Nat.le_of_lt_succ (Nat.lt_of_not_le hlt))) hAk
  · intro hrl
    rcases hk12 with rfl | rfl
    · rcases PEqualNP.Outside.L_lib_1542.upper_bound_main (k := 1) (spare := 5) (Nat.zero_lt_one) (Nat.le_refl 5) (Nat.le_refl 1) with ⟨A, hAcard, hAk⟩
      exact ⟨A, le_trans hAcard hrl, (hkeeps_iff A).mpr hAk⟩
    · rcases PEqualNP.Outside.L_lib_1542.upper_bound_main (k := 2) (spare := 6) (Nat.zero_lt_succ 1) (Nat.le_succ 5) (Nat.le_refl 2) with ⟨A, hAcard, hAk⟩
      exact ⟨A, le_trans hAcard hrl, (hkeeps_iff A).mpr hAk⟩
