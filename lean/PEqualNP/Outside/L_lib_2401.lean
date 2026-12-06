import PEqualNP.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace PEqualNP.Outside.L_lib_2401

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open PEqualNP.NotBracket

-- =========================================================================
-- SECTION 1: Circuit evaluation basics & gate builders
-- =========================================================================

private def runGates (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w

private lemma runGates_length (gs : List Gate) (w : List Bool) :
    (runGates gs w).length = w.length + gs.length := by
  dsimp only [runGates]
  induction gs generalizing w with
  | nil => simp
  | cons g rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, List.length_append, List.length_singleton]; omega

private lemma wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.size :=
  runGates_length C.gates x

private lemma runGates_append (gs1 gs2 : List Gate) (w : List Bool) :
    runGates (gs1 ++ gs2) w = runGates gs2 (runGates gs1 w) :=
  List.foldl_append

private lemma runGates_initial_getD (gs : List Gate) (w : List Bool) (k : Nat) (hk : k < w.length) :
    (runGates gs w).getD k false = w.getD k false := by
  dsimp only [runGates]
  induction gs generalizing w with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ (by rw [List.length_append, List.length_singleton]; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private lemma wires_input_getD (C : Circuit) (x : List Bool) (k : Nat) (hk : k < x.length) :
    (C.wires x).getD k false = x.getD k false :=
  runGates_initial_getD C.gates x k hk

private lemma wires_gate_getD (C : Circuit) (n : Nat) (hback : ReadsBack n C)
    (x : List Bool) (hx : x.length = n) (j : Nat) (hj : j < C.size) :
    (C.wires x).getD (n + j) false =
    (gateAt C j).op.eval ((gateAt C j).inputs.map (fun i => (C.wires x).getD i false)) := by
  let front := C.gates.take j
  let rest := C.gates.drop (j + 1)
  let g := gateAt C j
  have hg : g = C.gates[j] := by
    simp [g, gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  have hsplit : C.gates = (front ++ [g]) ++ rest := by
    rw [hg, ← List.take_succ_eq_append_getElem hj, List.take_append_drop]
  have hwhole : C.wires x = runGates rest (runGates [g] (runGates front x)) := by
    change runGates C.gates x = _
    rw [hsplit, runGates_append, runGates_append]
  have hfw : (runGates front x).length = n + j := by
    dsimp only [Circuit.size] at hj
    rw [runGates_length, hx, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  have hsw : (runGates [g] (runGates front x)).length = n + j + 1 := by
    rw [runGates_length, hfw]; simp
  have hold : ∀ i ∈ g.inputs, (C.wires x).getD i false = (runGates front x).getD i false := by
    intro i hi
    have hlt : i < n + j := hback j hj i hi
    rw [hwhole, runGates_initial_getD rest _ i (by omega), runGates_initial_getD [g] _ i (by omega)]
  conv_lhs => rw [hwhole]
  rw [runGates_initial_getD rest _ (n + j) (by omega)]
  dsimp only [runGates]
  simp only [List.foldl_cons, List.foldl_nil]
  have hget_last : ∀ (l : List Bool) (b : Bool), (l ++ [b]).getD l.length false = b := by
    intro l b; simp [List.getD_eq_getElem?_getD]
  have hlen_eq : n + j = (runGates front x).length := hfw.symm
  dsimp only [runGates] at hlen_eq
  rw [hlen_eq, hget_last]
  congr 1
  refine List.map_congr_left (fun i hi => (hold i hi).symm)

private lemma notCount_eq (C : Circuit) :
    notCount C = (C.gates.filter (fun g => match g.op with | GateOp.not => true | _ => false)).length := by
  dsimp only [notCount]
  congr 1
  refine List.filter_congr (fun g _ => ?_)
  cases g.op <;> rfl

private lemma monotone_of_notCount_zero (C : Circuit) (n : Nat)
    (hF : FanInTwo C) (hB : ReadsBack n C) (h0 : notCount C = 0)
    (x y : List Bool) (hx : x.length = n) (hy : y.length = n)
    (hle : ∀ i < n, x.getD i false = true → y.getD i false = true) :
    ∀ w < n + C.size, (C.wires x).getD w false = true → (C.wires y).getD w false = true := by
  have hno_not : ∀ g ∈ C.gates, g.op ≠ GateOp.not := by
    intro g hg hnot
    rw [notCount_eq] at h0
    have hmem : g ∈ C.gates.filter (fun g => match g.op with | GateOp.not => true | _ => false) := by
      rw [List.mem_filter]; exact ⟨hg, by rw [hnot]⟩
    have hpos : 0 < (C.gates.filter (fun g => match g.op with | GateOp.not => true | _ => false)).length :=
      List.length_pos_of_mem hmem
    omega
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw htrue
    by_cases hwn : w < n
    · rw [wires_input_getD C x w (by omega)] at htrue
      rw [wires_input_getD C y w (by omega)]
      exact hle w hwn htrue
    · let j := w - n
      have hj : j < C.size := by omega
      have hw_eq : w = n + j := by omega
      rw [hw_eq] at htrue ⊢
      rw [wires_gate_getD C n hB x hx j hj] at htrue
      rw [wires_gate_getD C n hB y hy j hj]
      have hg_mem : gateAt C j ∈ C.gates := by
        have : gateAt C j = C.gates[j] := by simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        rw [this]; exact List.getElem_mem hj
      have hgm := (hF _ hg_mem).1
      have hne := hno_not _ hg_mem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgm
      rcases hgm with hop | hop | hop
      · rw [hop] at htrue ⊢
        simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq, forall_exists_index, and_imp,
                   forall_apply_eq_imp_iff₂] at htrue ⊢
        intro i hi
        have hlt : i < n + j := hB j hj i hi
        exact ih i (by omega) (by omega) (htrue i hi)
      · rw [hop] at htrue ⊢
        simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at htrue ⊢
        rcases htrue with ⟨_, ⟨i, hi, rfl⟩, hti⟩
        have hlt : i < n + j := hB j hj i hi
        exact ⟨true, ⟨i, hi, ih i (by omega) (by omega) hti⟩, rfl⟩
      · exact absurd hop hne

-- =========================================================================
-- SECTION 2: Markov's Lower Bound (drops < 2^(notCount C))
-- =========================================================================

private def chainDrops (f : List Bool → Bool) : List (List Bool) → Nat
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if f x = true ∧ f y = false then 1 else 0) + chainDrops f (y :: rest)

private def isMonoChain (n : Nat) : List (List Bool) → Prop
  | [] => True
  | [x] => x.length = n
  | x :: y :: rest =>
      x.length = n ∧ (∀ i < n, x.getD i false = true → y.getD i false = true) ∧
      isMonoChain n (y :: rest)

private lemma isMonoChain_mem_len {n : Nat} {xs : List (List Bool)} (hm : isMonoChain n xs) :
    ∀ x ∈ xs, x.length = n := by
  induction xs with
  | nil => intro x hx; exact absurd hx List.not_mem_nil
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hm
    | cons b rs =>
      intro x hx; rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hm.1
      · exact ih hm.2.2 x hx

private lemma isMonoChain_congr_drops {f g : List Bool → Bool} {xs : List (List Bool)}
    (heq : ∀ x ∈ xs, f x = g x) : chainDrops f xs = chainDrops g xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rs =>
      simp only [chainDrops]
      rw [heq a List.mem_cons_self, heq b (List.mem_cons_of_mem a List.mem_cons_self),
          ih (fun x hx => heq x (List.mem_cons_of_mem a hx))]

private lemma chainDrops_append_le (f : List Bool → Bool) (xs ys : List (List Bool)) :
    chainDrops f (xs ++ ys) ≤ chainDrops f xs + chainDrops f ys + 1 := by
  induction xs with
  | nil => simp [chainDrops]
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => simp [chainDrops]
      | cons b rs =>
        simp only [List.singleton_append, chainDrops]
        split_ifs <;> omega
    | cons b rs =>
      simp only [List.cons_append, chainDrops]
      have := ih
      simp only [List.cons_append] at this
      omega

private lemma chainDrops_zero_of_mono {n : Nat} {f : List Bool → Bool} {xs : List (List Bool)}
    (hm : isMonoChain n xs)
    (hf : ∀ x y : List Bool, x.length = n → y.length = n →
      (∀ i < n, x.getD i false = true → y.getD i false = true) → f x = true → f y = true) :
    chainDrops f xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rs =>
      simp only [chainDrops]
      have hb_len : b.length = n := isMonoChain_mem_len hm.2.2 b List.mem_cons_self
      have h0 : (if f a = true ∧ f b = false then 1 else 0) = 0 := by
        split_ifs with h
        · have := hf a b hm.1 hb_len hm.2.1 h.1
          rw [h.2] at this; cases this
        · rfl
      rw [h0, zero_add]
      exact ih hm.2.2

private lemma split_mono_chain {n : Nat} (p : List Bool → Bool) (xs : List (List Bool))
    (hm : isMonoChain n xs)
    (hp : ∀ x y : List Bool, x.length = n → y.length = n →
      (∀ i < n, x.getD i false = true → y.getD i false = true) → p x = true → p y = true) :
    ∃ xs1 xs2 : List (List Bool),
      xs = xs1 ++ xs2 ∧ isMonoChain n xs1 ∧ isMonoChain n xs2 ∧
      (∀ x ∈ xs1, p x = false) ∧ (∀ x ∈ xs2, p x = true) := by
  induction xs with
  | nil => exact ⟨[], [], rfl, trivial, trivial, by simp, by simp⟩
  | cons a rest ih =>
    cases hpa : p a with
    | true =>
      -- Since p is monotone along the chain, p x = true for ALL x in a :: rest!
      have hall : ∀ x ∈ a :: rest, p x = true := by
        clear ih
        induction rest generalizing a with
        | nil => intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hpa
        | cons b rs ih2 =>
          intro x hx; rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hpa
          · have hblen : b.length = n := isMonoChain_mem_len hm.2.2 b List.mem_cons_self
            have hpb : p b = true := hp a b hm.1 hblen hm.2.1 hpa
            exact ih2 b hm.2.2 hpb x hx
      exact ⟨[], a :: rest, rfl, trivial, hm, by simp, hall⟩
    | false =>
      cases rest with
      | nil =>
        exact ⟨[a], [], by simp, hm, trivial, by simp [hpa], by simp⟩
      | cons b rs =>
        rcases ih hm.2.2 with ⟨xs1, xs2, heq, hm1, hm2, h1, h2⟩
        refine ⟨a :: xs1, xs2, by rw [List.cons_append, heq], ?_, hm2, ?_, h2⟩
        · cases xs1 with
          | nil => exact hm.1
          | cons c cs =>
            have hbc : b = c := by
              have := congrArg List.head? heq
              simp at this; exact this
            subst hbc
            exact ⟨hm.1, hm.2.1, hm1⟩
        · intro x hx; simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hpa
          · exact h1 x hx

-- Replace a gate at index `j0` in `C` with a constant wire `c_wire < n` (false or true)!
private lemma replace_gate_with_const (C : Circuit) (n : Nat) (hF : FanInTwo C) (hB : ReadsBack n C)
    (j0 : Nat) (hj0 : j0 < C.size) (hnot : (gateAt C j0).op = GateOp.not)
    (c_wire : Nat) (hc_lt : c_wire < n) (b_val : Bool) :
    ∃ C' : Circuit,
      FanInTwo C' ∧ ReadsBack n C' ∧ C'.size = C.size ∧ notCount C' + 1 = notCount C ∧
      ∀ (x : List Bool), x.length = n → x.getD c_wire false = b_val →
        (C.wires x).getD (n + j0) false = b_val →
        ∀ w < n + C.size, (C'.wires x).getD w false = (C.wires x).getD w false := by
  -- Simply replace gate j0 with `⟨GateOp.or, [c_wire]⟩`! Same size, 1 fewer NOT gate!
  let g_rep : Gate := ⟨GateOp.or, [c_wire]⟩
  let gs' : List Gate := C.gates.set j0 g_rep
  let C' : Circuit := ⟨gs', C.output⟩
  have hlen' : C'.size = C.size := by dsimp only [C', Circuit.size, gs']; exact List.length_set
  have hF' : FanInTwo C' := by
    intro g hg
    dsimp only [C', gs'] at hg
    rcases List.mem_iff_getElem.mp hg with ⟨k, hk, rfl⟩
    by_cases hkj : k = j0
    · subst hkj; rw [List.getElem_set_self]; exact ⟨by simp [g_rep], by simp [g_rep]⟩
    · rw [List.getElem_set_ne (Ne.symm hkj)]; exact hF _ (List.getElem_mem _)
  have hB' : ReadsBack n C' := by
    intro j hj i hi
    dsimp only [C', Circuit.size, gateAt, gs'] at hi hj hlen'
    rw [hlen'] at hj
    by_cases hjj : j = j0
    · subst hjj
      have hget : (C.gates.set j g_rep).getD j ⟨GateOp.or, []⟩ = g_rep := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hj]
      rw [hget] at hi
      simp only [g_rep, List.mem_singleton] at hi; subst hi; omega
    · have hget : (C.gates.set j0 g_rep).getD j ⟨GateOp.or, []⟩ = C.gates.getD j ⟨GateOp.or, []⟩ := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjj)]
      rw [hget] at hi
      exact hB j hj i hi
  have hnotCount' : notCount C' + 1 = notCount C := by
    rw [notCount_eq, notCount_eq]
    dsimp only [C', gs']
    have hsplit : ∀ (l : List Gate) (k : Nat), k < l.length →
        (l.getD k ⟨GateOp.or, []⟩).op = GateOp.not →
        ((l.set k g_rep).filter (fun g => match g.op with | GateOp.not => true | _ => false)).length + 1 =
        (l.filter (fun g => match g.op with | GateOp.not => true | _ => false)).length := by
      intro l; induction l with
      | nil => intro k hk; simp at hk
      | cons a rest ih =>
        intro k hk hkn
        cases k with
        | zero =>
          simp only [List.getD_cons_zero] at hkn
          simp only [List.set_cons_zero, List.filter_cons, g_rep, hkn]
          simp
        | succ k' =>
          simp only [List.getD_cons_succ] at hkn
          simp only [List.length_cons] at hk
          simp only [List.set_cons_succ, List.filter_cons]
          have h1 := ih k' (by omega) hkn
          cases a.op <;> simp <;> omega
    exact hsplit C.gates j0 hj0 hnot
  refine ⟨C', hF', hB', hlen', hnotCount', ?_⟩
  intro x hx hcx hval w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases hwn : w < n
    · rw [wires_input_getD C' x w (by omega), wires_input_getD C x w (by omega)]
    · let j := w - n
      have hj : j < C.size := by omega
      have hj' : j < C'.size := by omega
      have hw_eq : w = n + j := by omega
      rw [hw_eq]
      rw [wires_gate_getD C' n hB' x hx j hj', wires_gate_getD C n hB x hx j hj]
      by_cases hjj : j = j0
      · subst hjj
        have hget : gateAt C' j = g_rep := by
          dsimp only [gateAt, C', gs']
          simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hj]
        rw [hget]
        conv_lhs => simp only [g_rep, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
        rw [wires_input_getD C' x c_wire (by omega), hcx]
        rw [← wires_gate_getD C n hB x hx j hj]
        exact hval.symm
      · have hget : gateAt C' j = gateAt C j := by
          dsimp only [gateAt, C', gs']
          simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjj)]
        rw [hget]
        congr 1
        refine List.map_congr_left (fun i hi => ?_)
        have hlt : i < n + j := hB j hj i hi
        exact ih i (by omega) (by omega)

private lemma markov_lower_bound (M : Nat) (C : Circuit)
    (hF : FanInTwo C) (hB : ReadsBack (M + 2) C)
    (xs : List (List Bool)) (hm : isMonoChain (M + 2) xs)
    (hconst : ∀ x ∈ xs, x.getD M false = false ∧ x.getD (M + 1) false = true) :
    ∀ w < M + 2 + C.size, chainDrops (fun x => (C.wires x).getD w false) xs < 2 ^ (notCount C) := by
  suffices ∀ (k : Nat) (C : Circuit), notCount C = k →
      FanInTwo C → ReadsBack (M + 2) C →
      ∀ (xs : List (List Bool)), isMonoChain (M + 2) xs →
      (∀ x ∈ xs, x.getD M false = false ∧ x.getD (M + 1) false = true) →
      ∀ w < M + 2 + C.size, chainDrops (fun x => (C.wires x).getD w false) xs < 2 ^ k from
    this (notCount C) C rfl hF hB xs hm hconst
  intro k
  induction k with
  | zero =>
    intro C h0 hF hB xs hm _ w hw
    have hdz : chainDrops (fun x => (C.wires x).getD w false) xs = 0 :=
      chainDrops_zero_of_mono hm (fun x y hx hy hle => monotone_of_notCount_zero C (M + 2) hF hB h0 x y hx hy hle w hw)
    omega
  | succ k ih =>
    intro C hnc hF hB xs hm hconst w hw
    -- Find the FIRST NOT gate j0 in C.gates!
    have hex_not : ∃ j0 < C.size, (gateAt C j0).op = GateOp.not ∧
        ∀ j < j0, (gateAt C j).op ≠ GateOp.not := by
      have hsome : ∃ j < C.size, (gateAt C j).op = GateOp.not := by
        rw [notCount_eq] at hnc
        have hpos : 0 < (C.gates.filter (fun g => match g.op with | GateOp.not => true | _ => false)).length := by omega
        rcases List.exists_mem_of_length_pos hpos with ⟨g, hg⟩
        rw [List.mem_filter] at hg
        rcases List.mem_iff_getElem.mp hg.1 with ⟨j, hj, rfl⟩
        refine ⟨j, hj, ?_⟩
        have hget : gateAt C j = C.gates[j] := by simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        rw [hget]
        cases h : C.gates[j].op <;> simp [h] at hg ⊢
      letI : DecidablePred (fun j => j < C.size ∧ (gateAt C j).op = GateOp.not) := Classical.decPred _
      let j0 := Nat.find hsome
      have hj0 := Nat.find_spec hsome
      exact ⟨j0, hj0.1, hj0.2, fun j hj hnot => Nat.find_min hsome hj ⟨by omega, hnot⟩⟩
    rcases hex_not with ⟨j0, hj0, hj0_not, hj0_first⟩
    -- The initial circuit C_pre := ⟨C.gates.take j0, 0⟩ has 0 NOT gates!
    let C_pre : Circuit := ⟨C.gates.take j0, 0⟩
    have hpre_sz : C_pre.size = j0 := by
      dsimp only [C_pre, Circuit.size, Circuit.size] at hj0 ⊢
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj0)]
    have hpre_F : FanInTwo C_pre := fun g hg => hF g (List.mem_of_mem_take hg)
    have hpre_B : ReadsBack (M + 2) C_pre := by
      intro j hj i hi
      change j < C_pre.size at hj; rw [hpre_sz] at hj
      have hget : gateAt C_pre j = gateAt C j := by
        dsimp only [gateAt, C_pre]
        simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]
      rw [hget] at hi
      exact hB j (by dsimp only [Circuit.size] at hj0 ⊢; omega) i hi
    have hpre_0 : notCount C_pre = 0 := by
      rw [notCount_eq]
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro g hg
      rcases List.mem_iff_getElem.mp hg with ⟨j, hj, rfl⟩
      have hlt : j < j0 := by
        change j < C_pre.size at hj; omega
      have hget : (C.gates.take j0)[j] = gateAt C j := by
        have hjC : j < C.gates.length := by dsimp only [Circuit.size] at hj0; omega
        simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjC]
      rw [hget]
      have hne := hj0_first j hlt
      cases h : (gateAt C j).op <;> simp [h] at hne ⊢
    -- The input to gate j0 is monotone! So `!(C.wires x).getD (M + 2 + j0) false` is monotone!
    let p : List Bool → Bool := fun x => !((C.wires x).getD (M + 2 + j0) false)
    have hp_mono : ∀ x y : List Bool, x.length = M + 2 → y.length = M + 2 →
        (∀ i < M + 2, x.getD i false = true → y.getD i false = true) → p x = true → p y = true := by
      intro x y hx hy hle hpx
      dsimp only [p] at hpx ⊢
      rw [wires_gate_getD C (M + 2) hB x hx j0 hj0, hj0_not] at hpx
      rw [wires_gate_getD C (M + 2) hB y hy j0 hj0, hj0_not]
      simp only [GateOp.eval, Bool.not_not] at hpx ⊢
      cases hin : (gateAt C j0).inputs with
      | nil => rw [hin] at hpx; simp at hpx
      | cons i0 rest =>
        rw [hin] at hpx
        simp only [List.map_cons, List.headD_cons] at hpx ⊢
        have hi0_lt : i0 < M + 2 + j0 := hB j0 hj0 i0 (by rw [hin]; exact List.mem_cons_self)
        have hpre_eq : ∀ z : List Bool, z.length = M + 2 →
            (C.wires z).getD i0 false = (C_pre.wires z).getD i0 false := by
          intro z hz
          have hsp : C.gates = C.gates.take j0 ++ C.gates.drop j0 := (List.take_append_drop j0 C.gates).symm
          have hcw : C.wires z = runGates (C.gates.drop j0) (C_pre.wires z) := by
            change runGates C.gates z = _
            conv_lhs => rw [hsp]
            rw [runGates_append]; rfl
          rw [hcw, runGates_initial_getD _ _ i0 (by rw [wires_length, hz, hpre_sz]; exact hi0_lt)]
        rw [hpre_eq x hx] at hpx
        rw [hpre_eq y hy]
        exact monotone_of_notCount_zero C_pre (M + 2) hpre_F hpre_B hpre_0 x y hx hy hle i0 (by rw [hpre_sz]; exact hi0_lt) hpx
    -- Split xs = xs1 ++ xs2 where gate j0 is `true` on xs1 and `false` on xs2!
    rcases split_mono_chain p xs hm hp_mono with ⟨xs1, xs2, hxs_eq, hm1, hm2, h1, h2⟩
    have hconst1 : ∀ x ∈ xs1, x.getD M false = false ∧ x.getD (M + 1) false = true :=
      fun x hx => hconst x (by rw [hxs_eq]; exact List.mem_append_left _ hx)
    have hconst2 : ∀ x ∈ xs2, x.getD M false = false ∧ x.getD (M + 1) false = true :=
      fun x hx => hconst x (by rw [hxs_eq]; exact List.mem_append_right _ hx)
    -- Replace gate j0 with `true` (wire M+1) on xs1, and with `false` (wire M) on xs2!
    rcases replace_gate_with_const C (M + 2) hF hB j0 hj0 hj0_not (M + 1) (by omega) true with
      ⟨C1, hF1, hB1, hsz1, hnc1, heq1⟩
    rcases replace_gate_with_const C (M + 2) hF hB j0 hj0 hj0_not M (by omega) false with
      ⟨C2, hF2, hB2, hsz2, hnc2, heq2⟩
    have hd1 : chainDrops (fun x => (C.wires x).getD w false) xs1 < 2 ^ k := by
      have hcongr : chainDrops (fun x => (C.wires x).getD w false) xs1 =
          chainDrops (fun x => (C1.wires x).getD w false) xs1 := by
        apply isMonoChain_congr_drops
        intro x hx
        have hpx : p x = false := h1 x hx
        dsimp only [p] at hpx
        have hval : (C.wires x).getD (M + 2 + j0) false = true := by
          cases h : (C.wires x).getD (M + 2 + j0) false
          · rw [h] at hpx; cases hpx
          · rfl
        exact (heq1 x (isMonoChain_mem_len hm1 x hx) (hconst1 x hx).2 hval w hw).symm
      rw [hcongr]
      exact ih C1 (by omega) hF1 hB1 xs1 hm1 hconst1 w (by omega)
    have hd2 : chainDrops (fun x => (C.wires x).getD w false) xs2 < 2 ^ k := by
      have hcongr : chainDrops (fun x => (C.wires x).getD w false) xs2 =
          chainDrops (fun x => (C2.wires x).getD w false) xs2 := by
        apply isMonoChain_congr_drops
        intro x hx
        have hpx : p x = true := h2 x hx
        dsimp only [p] at hpx
        have hval : (C.wires x).getD (M + 2 + j0) false = false := by
          cases h : (C.wires x).getD (M + 2 + j0) false
          · rfl
          · rw [h] at hpx; cases hpx
        exact (heq2 x (isMonoChain_mem_len hm2 x hx) (hconst2 x hx).1 hval w hw).symm
      rw [hcongr]
      exact ih C2 (by omega) hF2 hB2 xs2 hm2 hconst2 w (by omega)
    rw [hxs_eq]
    have hle := chainDrops_append_le (fun x => (C.wires x).getD w false) xs1 xs2
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

-- =========================================================================
-- SECTION 3: Markov's Upper Bound (altGe F (2^(r+1)) = False => notCount <= r)
-- =========================================================================

private abbrev leVec {M : Nat} (x y : Fin M → Bool) : Prop :=
  ∀ i : Fin M, x i = true → y i = true

private def altGe {M : Nat} (F : (Fin M → Bool) → Bool) : Nat → (Fin M → Bool) → Prop
  | 0, _ => True
  | k + 1, x => ∃ y : Fin M → Bool, leVec y x ∧ F y = decide (k % 2 = 0) ∧ altGe F k y

private lemma altGe_mono {M : Nat} (F : (Fin M → Bool) → Bool) (k : Nat)
    {x y : Fin M → Bool} (hxy : leVec x y) (hx : altGe F k x) : altGe F k y := by
  cases k with
  | zero => trivial
  | succ k =>
    rcases hx with ⟨z, hzx, hFz, hzk⟩
    exact ⟨z, fun i hi => hxy i (hzx i hi), hFz, hzk⟩

private lemma altGe_down {M : Nat} (F : (Fin M → Bool) → Bool) {k : Nat} {x : Fin M → Bool}
    (h : altGe F (k + 1) x) : altGe F k x := by
  rcases h with ⟨y, hyx, _, hyk⟩
  exact altGe_mono F k hyx hyk

private lemma altGe_le {M : Nat} (F : (Fin M → Bool) → Bool) {j k : Nat} (hjk : j ≤ k)
    {x : Fin M → Bool} (h : altGe F k x) : altGe F j x := by
  induction hjk with
  | refl => exact h
  | step _ ih => exact ih (altGe_down F h)

private lemma wt_lt_of_le_ne {M : Nat} {z y : Fin M → Bool} (hzy : leVec z y) (hne : z ≠ y) :
    (Finset.univ.filter (fun i => z i = true)).card <
    (Finset.univ.filter (fun i => y i = true)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hzy i hi, ?_⟩
  intro hEq
  apply hne; funext i
  have hiff : (z i = true) ↔ (y i = true) := by
    have := Finset.ext_iff.mp hEq i
    simpa using this
  cases hz : z i <;> cases hy : y i <;> simp_all

private lemma altGe_wt_strict {M : Nat} (F : (Fin M → Bool) → Bool)
    (hwt1 : ∀ y : Fin M → Bool, (Finset.univ.filter (fun i => y i = true)).card ≤ 1 → F y = true) :
    ∀ k : Nat, 2 ≤ k → ∀ y : Fin M → Bool, F y = decide ((k - 1) % 2 = 0) → altGe F (k - 1) y →
      k ≤ (Finset.univ.filter (fun i => y i = true)).card := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hk2 y hFy hyk
    by_cases hk1 : k = 1
    · subst hk1
      have hFy_f : F y = false := by simpa using hFy
      by_contra hlt
      have := hwt1 y (by omega)
      rw [hFy_f] at this; cases this
    · have hk_ge2 : 2 ≤ k := by omega
      cases k with
      | zero => omega
      | succ k' =>
        simp only [Nat.add_sub_cancel] at hFy hyk
        rcases hyk with ⟨z, hzy, hFz, hzk'⟩
        have hz_ge : k' + 1 ≤ (Finset.univ.filter (fun i => z i = true)).card :=
          ih hk_ge2 z (by simpa using hFz) (by simpa using hzk')
        have hne : z ≠ y := by
          intro hEq; subst hEq
          rw [hFz] at hFy
          have hmod : decide ((k' + 1) % 2 = 0) ≠ decide (k' % 2 = 0) := by
            have : k' % 2 = 0 ∨ k' % 2 = 1 := by omega
            rcases this with h | h <;> simp [Nat.add_mod, h]
          exact hmod hFy.symm
        have hlt := wt_lt_of_le_ne hzy hne
        omega

private lemma not_altGe_of_endpoints {M : Nat} (hM2 : 2 ≤ M) (hMeven : M % 2 = 0)
    (F : (Fin M → Bool) → Bool)
    (hwt1 : ∀ y : Fin M → Bool, (Finset.univ.filter (fun i => y i = true)).card ≤ 1 → F y = true)
    (hwtM1 : ∀ y : Fin M → Bool, M - 1 ≤ (Finset.univ.filter (fun i => y i = true)).card → F y = true)
    (x : Fin M → Bool) : ¬ altGe F M x := by
  intro hM
  cases M with
  | zero => omega
  | succ M' =>
    rcases hM with ⟨y, _, hFy, hyk⟩
    have hge : M' + 1 ≤ (Finset.univ.filter (fun i => y i = true)).card :=
      altGe_wt_strict F hwt1 (M' + 1) hM2 y (by simpa using hFy) (by simpa using hyk)
    have htrue : F y = true := hwtM1 y (by omega)
    have hmod : M' % 2 = 1 := by omega
    rw [htrue, hmod] at hFy
    cases hFy

-- Monotone fan-in-2 circuit builders (0 NOT gates!)
private def andChainAux (cur nextWire : Nat) : List Nat → List Gate × Nat
  | [] => ([], cur)
  | x :: rest =>
    let res := andChainAux nextWire (nextWire + 1) rest
    (⟨GateOp.and, [cur, x]⟩ :: res.1, res.2)

private def orChainAux (cur nextWire : Nat) : List Nat → List Gate × Nat
  | [] => ([], cur)
  | x :: rest =>
    let res := orChainAux nextWire (nextWire + 1) rest
    (⟨GateOp.or, [cur, x]⟩ :: res.1, res.2)

private lemma andChainAux_props (cur nextWire : Nat) (rest : List Nat)
    (hcur : cur < nextWire) (hrest : ∀ x ∈ rest, x < nextWire) :
    let res := andChainAux cur nextWire rest
    res.1.length = rest.length ∧
    res.2 < nextWire + rest.length ∧
    (∀ g ∈ res.1, g.op = GateOp.and ∧ g.inputs.length = 2) ∧
    (∀ j < res.1.length, ∀ i ∈ (res.1.getD j ⟨GateOp.or, []⟩).inputs, i < nextWire + j) ∧
    (∀ w : List Bool, w.length = nextWire →
      (runGates res.1 w).getD res.2 false = (w.getD cur false && rest.all (fun x => w.getD x false))) := by
  induction rest generalizing cur nextWire with
  | nil =>
    dsimp only [andChainAux, runGates]
    refine ⟨rfl, by omega, by simp, by simp, fun w _ => by simp⟩
  | cons x rest ih =>
    have hx : x < nextWire := hrest x List.mem_cons_self
    have hrest' : ∀ y ∈ rest, y < nextWire + 1 := fun y hy => by
      have := hrest y (List.mem_cons_of_mem x hy); omega
    rcases ih nextWire (nextWire + 1) (by omega) hrest' with ⟨hlen, hout, hM, hB, heval⟩
    dsimp only [andChainAux]
    refine ⟨by simp [hlen], by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
    · intro g hg; simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact ⟨rfl, rfl⟩
      · exact hM g hg
    · intro j hj i hi
      cases j with
      | zero =>
        simp only [List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> omega
      | succ j' =>
        simp only [List.length_cons] at hj; simp only [List.getD_cons_succ] at hi
        have := hB j' (by omega) i hi; omega
    · intro w hw
      dsimp only [runGates] at heval ⊢
      simp only [List.foldl_cons]
      set b : Bool := GateOp.and.eval ([cur, x].map fun i => w.getD i false)
      have hb : b = (w.getD cur false && w.getD x false) := by dsimp only [b, GateOp.eval]; simp
      have hw1 : (w ++ [b]).length = nextWire + 1 := by simp [hw]
      rw [heval (w ++ [b]) hw1]
      have hget_last : (w ++ [b]).getD nextWire false = b := by rw [← hw]; simp [List.getD_eq_getElem?_getD]
      have hall : ∀ l : List Nat, (∀ y ∈ l, y < nextWire) →
          l.all (fun y => (w ++ [b]).getD y false) = l.all (fun y => w.getD y false) := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons y ys ihl =>
          intro hl
          have hy : y < nextWire := hl y List.mem_cons_self
          have hgy : (w ++ [b]).getD y false = w.getD y false := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : y < w.length)]
          simp only [List.all_cons, hgy, ihl (fun z hz => hl z (List.mem_cons_of_mem y hz))]
      rw [hget_last, hall rest (fun y hy => hrest y (List.mem_cons_of_mem x hy)), hb]
      simp [List.all_cons, Bool.and_assoc]

private lemma orChainAux_props (cur nextWire : Nat) (rest : List Nat)
    (hcur : cur < nextWire) (hrest : ∀ x ∈ rest, x < nextWire) :
    let res := orChainAux cur nextWire rest
    res.1.length = rest.length ∧
    res.2 < nextWire + rest.length ∧
    (∀ g ∈ res.1, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
    (∀ j < res.1.length, ∀ i ∈ (res.1.getD j ⟨GateOp.or, []⟩).inputs, i < nextWire + j) ∧
    (∀ w : List Bool, w.length = nextWire →
      (runGates res.1 w).getD res.2 false = (w.getD cur false || rest.any (fun x => w.getD x false))) := by
  induction rest generalizing cur nextWire with
  | nil =>
    dsimp only [orChainAux, runGates]
    refine ⟨rfl, by omega, by simp, by simp, fun w _ => by simp⟩
  | cons x rest ih =>
    have hx : x < nextWire := hrest x List.mem_cons_self
    have hrest' : ∀ y ∈ rest, y < nextWire + 1 := fun y hy => by
      have := hrest y (List.mem_cons_of_mem x hy); omega
    rcases ih nextWire (nextWire + 1) (by omega) hrest' with ⟨hlen, hout, hM, hB, heval⟩
    dsimp only [orChainAux]
    refine ⟨by simp [hlen], by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
    · intro g hg; simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact ⟨rfl, rfl⟩
      · exact hM g hg
    · intro j hj i hi
      cases j with
      | zero =>
        simp only [List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> omega
      | succ j' =>
        simp only [List.length_cons] at hj; simp only [List.getD_cons_succ] at hi
        have := hB j' (by omega) i hi; omega
    · intro w hw
      dsimp only [runGates] at heval ⊢
      simp only [List.foldl_cons]
      set b : Bool := GateOp.or.eval ([cur, x].map fun i => w.getD i false)
      have hb : b = (w.getD cur false || w.getD x false) := by dsimp only [b, GateOp.eval]; simp
      have hw1 : (w ++ [b]).length = nextWire + 1 := by simp [hw]
      rw [heval (w ++ [b]) hw1]
      have hget_last : (w ++ [b]).getD nextWire false = b := by rw [← hw]; simp [List.getD_eq_getElem?_getD]
      have hany : ∀ l : List Nat, (∀ y ∈ l, y < nextWire) →
          l.any (fun y => (w ++ [b]).getD y false) = l.any (fun y => w.getD y false) := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons y ys ihl =>
          intro hl
          have hy : y < nextWire := hl y List.mem_cons_self
          have hgy : (w ++ [b]).getD y false = w.getD y false := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : y < w.length)]
          simp only [List.any_cons, hgy, ihl (fun z hz => hl z (List.mem_cons_of_mem y hz))]
      rw [hget_last, hany rest (fun y hy => hrest y (List.mem_cons_of_mem x hy)), hb]
      simp [List.any_cons, Bool.or_assoc]

-- Append a single gate `g` to an existing gate list
private lemma append_gates_readsBack (n : Nat) (gs1 gs2 : List Gate)
    (hB1 : ∀ j < gs1.length, ∀ i ∈ (gs1.getD j ⟨GateOp.or, []⟩).inputs, i < n + j)
    (hB2 : ∀ j < gs2.length, ∀ i ∈ (gs2.getD j ⟨GateOp.or, []⟩).inputs, i < (n + gs1.length) + j) :
    ∀ j < (gs1 ++ gs2).length, ∀ i ∈ ((gs1 ++ gs2).getD j ⟨GateOp.or, []⟩).inputs, i < n + j := by
  intro j hj i hi
  rw [List.length_append] at hj
  by_cases hlt : j < gs1.length
  · have hget : (gs1 ++ gs2).getD j ⟨GateOp.or, []⟩ = gs1.getD j ⟨GateOp.or, []⟩ := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    rw [hget] at hi; exact hB1 j hlt i hi
  · have hge : gs1.length ≤ j := Nat.le_of_not_lt hlt
    have hget : (gs1 ++ gs2).getD j ⟨GateOp.or, []⟩ = gs2.getD (j - gs1.length) ⟨GateOp.or, []⟩ := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]
    rw [hget] at hi
    have := hB2 (j - gs1.length) (by omega) i hi
    omega

private lemma no_not_append (gs1 gs2 : List Gate)
    (h1 : ∀ g ∈ gs1, g.op ≠ GateOp.not) (h2 : ∀ g ∈ gs2, g.op ≠ GateOp.not) :
    ∀ g ∈ gs1 ++ gs2, g.op ≠ GateOp.not := by
  intro g hg; simp only [List.mem_append] at hg
  rcases hg with hg | hg; exact h1 g hg; exact h2 g hg

-- Build a monotone wire (0 NOT gates) computing any monotone Boolean function `h` on `M` bits!
private lemma build_monotone_wire (M : Nat) (nextWire : Nat) (hge : M + 2 ≤ nextWire)
    (h : (Fin M → Bool) → Bool) (hmono : ∀ x y, leVec x y → h x = true → h y = true) :
    ∃ (gs : List Gate) (out : Nat),
      out < nextWire + gs.length ∧
      (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      (∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < nextWire + j) ∧
      ∀ (x : Fin M → Bool) (w : List Bool),
        w.length = nextWire →
        (∀ i : Fin M, w.getD i.val false = x i) →
        w.getD M false = false → w.getD (M + 1) false = true →
        (runGates gs w).getD out false = h x := by
  -- Build an AND-term for each `y` in `ys := (Finset.univ.filter (fun y => h y = true)).toList`, then OR them!
  have hbuild_list : ∀ (ys : List (Fin M → Bool)) (nw : Nat), M + 2 ≤ nw →
      ∃ (gs : List Gate) (outs : List Nat),
        (∀ o ∈ outs, o < nw + gs.length) ∧
        (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
        (∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < nw + j) ∧
        ∀ (x : Fin M → Bool) (w : List Bool),
          w.length = nw →
          (∀ i : Fin M, w.getD i.val false = x i) →
          w.getD M false = false → w.getD (M + 1) false = true →
          outs.any (fun o => (runGates gs w).getD o false) = ys.any (fun y => decide (leVec y x)) := by
    intro ys
    induction ys with
    | nil =>
      intro nw _
      exact ⟨[], [], by simp, by simp, by simp, fun _ _ _ _ _ _ => rfl⟩
    | cons y rest ih =>
      intro nw hnw
      let ones : List Nat := (List.finRange M).filterMap (fun i => if y i = true then some i.val else none)
      have hones_lt : ∀ k ∈ ones, k < nw := by
        intro k hk
        rcases List.mem_filterMap.mp hk with ⟨i, _, hi⟩
        split_ifs at hi with hyi
        injection hi with hEq; subst hEq; omega
      let term := andChainAux (M + 1) nw ones
      have hterm := andChainAux_props (M + 1) nw ones (by omega) hones_lt
      rcases ih (nw + term.1.length) (by omega) with ⟨gs2, outs2, houts2, hM2, hB2, hev2⟩
      refine ⟨term.1 ++ gs2, term.2 :: outs2, ?_, ?_, ?_, ?_⟩
      · intro o ho; simp only [List.mem_cons] at ho
        rcases ho with rfl | ho
        · have h1 : term.2 < nw + ones.length := hterm.2.1; have h2 : term.1.length = ones.length := hterm.1; simp only [List.length_append]; omega
        · have := houts2 o ho; simp only [List.length_append]; omega
      · intro g hg; simp only [List.mem_append] at hg
        rcases hg with hg | hg
        · have := hterm.2.2.1 g hg; exact ⟨Or.inl this.1, by omega⟩
        · exact hM2 g hg
      · exact append_gates_readsBack nw term.1 gs2 hterm.2.2.2.1 hB2
      · intro x w hlen hwx hwM hwM1
        rw [runGates_append]
        have hlen1 : (runGates term.1 w).length = nw + term.1.length := by rw [runGates_length, hlen]
        have hwx1 : ∀ i : Fin M, (runGates term.1 w).getD i.val false = x i := by
          intro i; rw [runGates_initial_getD _ _ i.val (by omega), hwx i]
        have hwM' : (runGates term.1 w).getD M false = false := by
          rw [runGates_initial_getD _ _ M (by omega), hwM]
        have hwM1' : (runGates term.1 w).getD (M + 1) false = true := by
          rw [runGates_initial_getD _ _ (M + 1) (by omega), hwM1]
        simp only [List.any_cons]
        have htail := hev2 x (runGates term.1 w) hlen1 hwx1 hwM' hwM1'
        rw [htail]
        congr 1
        have hterm_lt : term.2 < nw + term.1.length := by have h1 : term.2 < nw + ones.length := hterm.2.1; have h2 : term.1.length = ones.length := hterm.1; omega
        rw [runGates_initial_getD gs2 _ term.2 (by omega), hterm.2.2.2.2 w hlen, hwM1, Bool.true_and]
        cases hdec : decide (leVec y x) with
        | true =>
          have hle : leVec y x := of_decide_eq_true hdec
          rw [List.all_eq_true]
          intro k hk
          rcases List.mem_filterMap.mp hk with ⟨i, _, hi⟩
          split_ifs at hi with hyi
          injection hi with hEq; subst hEq
          rw [hwx i]; exact hle i hyi
        | false =>
          have hnle : ¬ leVec y x := of_decide_eq_false hdec
          rw [List.all_eq_false]
          dsimp only [leVec] at hnle; push Not at hnle
          rcases hnle with ⟨i, hyi, hxi⟩
          refine ⟨i.val, ?_, ?_⟩
          · exact List.mem_filterMap.mpr ⟨i, List.mem_finRange i, by simp [hyi]⟩
          · rw [hwx i]; exact hxi
  letI : DecidablePred (fun y : Fin M → Bool => h y = true) := fun y => inferInstance
  let ys := (Finset.univ.filter (fun y : Fin M → Bool => h y = true)).toList
  rcases hbuild_list ys nextWire hge with ⟨gs1, outs, houts, hM1, hB1, hev1⟩
  let orRes := orChainAux M (nextWire + gs1.length) outs
  have hor := orChainAux_props M (nextWire + gs1.length) outs (by omega) houts
  refine ⟨gs1 ++ orRes.1, orRes.2, ?_, ?_, ?_, ?_⟩
  · have h1 : orRes.2 < nextWire + gs1.length + outs.length := hor.2.1; have h2 : orRes.1.length = outs.length := hor.1; simp only [List.length_append]; omega
  · intro g hg; simp only [List.mem_append] at hg
    rcases hg with hg | hg
    · exact hM1 g hg
    · have := hor.2.2.1 g hg; exact ⟨Or.inr this.1, by omega⟩
  · exact append_gates_readsBack nextWire gs1 orRes.1 hB1 hor.2.2.2.1
  · intro x w hlen hwx hwM hwM1
    rw [runGates_append]
    have hlen1 : (runGates gs1 w).length = nextWire + gs1.length := by rw [runGates_length, hlen]
    rw [hor.2.2.2.2 (runGates gs1 w) hlen1]
    have hwM' : (runGates gs1 w).getD M false = false := by
      rw [runGates_initial_getD _ _ M (by omega), hwM]
    rw [hwM', Bool.false_or, hev1 x w hlen hwx hwM hwM1]
    cases hx : h x with
    | true =>
      rw [List.any_eq_true]
      refine ⟨x, ?_, decide_eq_true (fun _ hi => hi)⟩
      dsimp only [ys]; rw [Finset.mem_toList, Finset.mem_filter]; exact ⟨Finset.mem_univ x, hx⟩
    | false =>
      rw [List.any_eq_false]
      intro y hy
      dsimp only [ys] at hy; rw [Finset.mem_toList, Finset.mem_filter] at hy
      intro hdec
      have hle : leVec y x := of_decide_eq_true hdec
      have := hmono y x hle hy.2
      rw [hx] at this; cases this

-- Markov's Upper Bound: if `∀ x, ¬ altGe F (2^(r+1)) x`, then there is a `FanInTwo`, `ReadsBack (M+2)`
-- circuit `C` with `notCount C ≤ r` computing `F`!
private lemma markov_upper_bound (M r : Nat) (F : (Fin M → Bool) → Bool)
    (hbound : ∀ x : Fin M → Bool, ¬ altGe F (2 ^ (r + 1)) x) :
    ∃ C : Circuit,
      FanInTwo C ∧ ReadsBack (M + 2) C ∧ C.output < M + 2 + C.size ∧ notCount C ≤ r ∧
      ∀ x : Fin M → Bool, C.eval (List.ofFn x ++ [false, true]) = F x := by
  let altN0 : (Fin M → Bool) → Nat := fun x =>
    @Nat.find (fun k => ¬ altGe F k x) (Classical.decPred _) ⟨2 ^ (r + 1), hbound x⟩
  let altVal : (Fin M → Bool) → Nat := fun x => altN0 x - 1
  have halt_lt : ∀ x, altVal x < 2 ^ (r + 1) := by
    intro x
    have hspec : ¬ altGe F (altN0 x) x := @Nat.find_spec (fun k => ¬ altGe F k x) (Classical.decPred _) ⟨2 ^ (r + 1), hbound x⟩
    have hle : altN0 x ≤ 2 ^ (r + 1) := @Nat.find_min' (fun k => ¬ altGe F k x) (Classical.decPred _) ⟨2 ^ (r + 1), hbound x⟩ _ (hbound x)
    have hpos : 0 < altN0 x := by
      by_contra h0; have heq0 : altN0 x = 0 := by omega
      rw [heq0] at hspec; exact hspec trivial
    dsimp only [altVal]; omega
  have halt_iff : ∀ (k : Nat) (x : Fin M → Bool), altGe F k x ↔ k ≤ altVal x := by
    intro k x
    have hspec : ¬ altGe F (altN0 x) x := @Nat.find_spec (fun k => ¬ altGe F k x) (Classical.decPred _) ⟨2 ^ (r + 1), hbound x⟩
    have hpos : 0 < altN0 x := by
      by_contra h0; have heq0 : altN0 x = 0 := by omega
      rw [heq0] at hspec; exact hspec trivial
    change altGe F k x ↔ k ≤ altN0 x - 1
    constructor
    · intro h
      by_contra hgt
      have hge : altN0 x ≤ k := by omega
      exact hspec (altGe_le F hge h)
    · intro hle
      have hlt : k < altN0 x := by omega
      by_contra hno
      exact @Nat.find_min (fun m => ¬ altGe F m x) (Classical.decPred _) ⟨2 ^ (r + 1), hbound x⟩ k hlt hno
  have hF_iff : ∀ x : Fin M → Bool, F x = decide (altVal x % 2 = 1) := by
    intro x
    have hge_v : altGe F (altVal x) x := (halt_iff (altVal x) x).mpr le_rfl
    have hnot_v1 : ¬ altGe F (altVal x + 1) x := by
      intro h; have := (halt_iff (altVal x + 1) x).mp h; omega
    cases hFx : F x with
    | true =>
      symm; rw [decide_eq_true_eq]
      by_contra hne
      have hev : altVal x % 2 = 0 := by omega
      apply hnot_v1
      exact ⟨x, fun _ hi => hi, by simp [hFx, hev], hge_v⟩
    | false =>
      symm; rw [decide_eq_false_iff_not]
      intro hodd
      apply hnot_v1
      exact ⟨x, fun _ hi => hi, by simp [hFx, hodd], hge_v⟩
  -- Define `kVal x := altVal x / 2` (so `kVal x < 2 ^ r`!)
  let kVal : (Fin M → Bool) → Nat := fun x => altVal x / 2
  have hkVal_lt : ∀ x, kVal x < 2 ^ r := by
    intro x; have := halt_lt x; dsimp only [kVal]
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    omega
  -- Helper: given a initial of already-built gates `gs0` and negated higher bits `negBits : List (Nat × Nat)`
  -- (each `(bitIdx, wireIdx)` carrying `!(kVal x).testBit bitIdx`), combine a list of `(p, thresh)` terms
  -- `⋁ ( (⋀_{i in negBits : !p.testBit i} wire_i) ∧ [altVal x ≥ thresh] )` using ZERO NOT gates!
  have hbuild_combo : ∀ (gs0 : List Gate) (terms : List (List Nat × Nat)),
      (∀ t ∈ terms, ∀ w ∈ t.1, w < M + 2 + gs0.length) →
      ∃ (gs_add : List Gate) (out : Nat),
        out < M + 2 + gs0.length + gs_add.length ∧
        (∀ g ∈ gs_add, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
        (∀ j < gs_add.length, ∀ i ∈ (gs_add.getD j ⟨GateOp.or, []⟩).inputs, i < (M + 2 + gs0.length) + j) ∧
        ∀ (x : Fin M → Bool),
          let w0 := runGates gs0 (List.ofFn x ++ [false, true])
          (runGates gs_add w0).getD out false =
            terms.any (fun t => t.1.all (fun wi => w0.getD wi false) && decide (t.2 ≤ altVal x)) := by
    intro gs0 terms
    have hlist : ∀ (ts : List (List Nat × Nat)) (nw : Nat), M + 2 + gs0.length ≤ nw →
        (∀ t ∈ ts, ∀ wi ∈ t.1, wi < M + 2 + gs0.length) →
        ∃ (gs_add : List Gate) (outs : List Nat),
          (∀ o ∈ outs, o < nw + gs_add.length) ∧
          (∀ g ∈ gs_add, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
          (∀ j < gs_add.length, ∀ i ∈ (gs_add.getD j ⟨GateOp.or, []⟩).inputs, i < nw + j) ∧
          ∀ (x : Fin M → Bool) (w : List Bool),
            w.length = nw →
            (∀ k < M + 2 + gs0.length, w.getD k false = (runGates gs0 (List.ofFn x ++ [false, true])).getD k false) →
            outs.any (fun o => (runGates gs_add w).getD o false) =
              ts.any (fun t => t.1.all (fun wi => (runGates gs0 (List.ofFn x ++ [false, true])).getD wi false) &&
                decide (t.2 ≤ altVal x)) := by
      intro ts
      induction ts with
      | nil =>
        intro nw _ _
        exact ⟨[], [], by simp, by simp, by simp, fun _ _ _ _ => rfl⟩
      | cons t rest ih =>
        intro nw hnw hts
        have ht_lt : ∀ wi ∈ t.1, wi < M + 2 + gs0.length := hts t List.mem_cons_self
        have hmono_t : ∀ a b : Fin M → Bool, leVec a b → decide (t.2 ≤ altVal a) = true → decide (t.2 ≤ altVal b) = true := by
          intro a b hab ha
          rw [decide_eq_true_eq] at ha ⊢
          exact (halt_iff t.2 b).mp (altGe_mono F t.2 hab ((halt_iff t.2 a).mpr ha))
        rcases build_monotone_wire M nw (by omega) (fun a => decide (t.2 ≤ altVal a)) hmono_t with
          ⟨gs_m, out_m, hout_m, hM_m, hB_m, hev_m⟩
        let andRes := andChainAux out_m (nw + gs_m.length) t.1
        have hand := andChainAux_props out_m (nw + gs_m.length) t.1 hout_m (fun wi hwi => by have := ht_lt wi hwi; omega)
        let gs1 := gs_m ++ andRes.1
        have hlen1 : gs1.length = gs_m.length + andRes.1.length := List.length_append
        rcases ih (nw + gs1.length) (by omega) (fun u hu => hts u (List.mem_cons_of_mem t hu)) with
          ⟨gs2, outs2, houts2, hM2, hB2, hev2⟩
        refine ⟨gs1 ++ gs2, andRes.2 :: outs2, ?_, ?_, ?_, ?_⟩
        · intro o ho; simp only [List.mem_cons] at ho
          rcases ho with rfl | ho
          · have h1 : andRes.2 < nw + gs_m.length + t.1.length := hand.2.1; have h2 : andRes.1.length = t.1.length := hand.1; simp only [List.length_append, hlen1]; omega
          · have := houts2 o ho; simp only [List.length_append]; omega
        · intro g hg; simp only [List.mem_append, gs1] at hg
          rcases hg with (hg | hg) | hg
          · exact hM_m g hg
          · have := hand.2.2.1 g hg; exact ⟨Or.inl this.1, by omega⟩
          · exact hM2 g hg
        · refine append_gates_readsBack nw gs1 gs2 ?_ hB2
          exact append_gates_readsBack nw gs_m andRes.1 hB_m hand.2.2.2.1
        · intro x w hlen hpref
          rw [runGates_append]
          have hw0_len : (List.ofFn x ++ [false, true]).length = M + 2 := by simp
          have hwx : ∀ i : Fin M, w.getD i.val false = x i := by
            intro i; rw [hpref i.val (by omega), runGates_initial_getD _ _ i.val (by omega)]
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp : i.val < (List.ofFn x).length)]
          have hwM : w.getD M false = false := by
            rw [hpref M (by omega), runGates_initial_getD _ _ M (by omega)]
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp : (List.ofFn x).length ≤ M)]
          have hwM1 : w.getD (M + 1) false = true := by
            rw [hpref (M + 1) (by omega), runGates_initial_getD _ _ (M + 1) (by omega)]
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp : (List.ofFn x).length ≤ M + 1)]
          have hlen_w1 : (runGates gs1 w).length = nw + gs1.length := by rw [runGates_length, hlen]
          have hpref1 : ∀ k < M + 2 + gs0.length, (runGates gs1 w).getD k false =
              (runGates gs0 (List.ofFn x ++ [false, true])).getD k false := by
            intro k hk; rw [runGates_initial_getD gs1 w k (by omega), hpref k hk]
          simp only [List.any_cons]
          rw [hev2 x (runGates gs1 w) hlen_w1 hpref1]
          congr 1
          have hand_lt : andRes.2 < nw + gs1.length := by have h1 : andRes.2 < nw + gs_m.length + t.1.length := hand.2.1; have h2 : andRes.1.length = t.1.length := hand.1; omega
          rw [runGates_initial_getD gs2 _ andRes.2 (by omega)]
          dsimp only [gs1]; rw [runGates_append]
          have hlen_wm : (runGates gs_m w).length = nw + gs_m.length := by rw [runGates_length, hlen]
          rw [hand.2.2.2.2 (runGates gs_m w) hlen_wm, hev_m x w hlen hwx hwM hwM1]
          rw [Bool.and_comm]
          congr 1
          have hall_eq : ∀ l : List Nat, (∀ wi ∈ l, wi < M + 2 + gs0.length) →
              l.all (fun wi => (runGates gs_m w).getD wi false) =
              l.all (fun wi => (runGates gs0 (List.ofFn x ++ [false, true])).getD wi false) := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons wi ws ihw =>
              intro hl
              have hwi := hl wi List.mem_cons_self
              simp only [List.all_cons, runGates_initial_getD gs_m w wi (by omega), hpref wi hwi,
                         ihw (fun z hz => hl z (List.mem_cons_of_mem wi hz))]
          exact hall_eq t.1 ht_lt
    intro hterms
    rcases hlist terms (M + 2 + gs0.length) le_rfl hterms with ⟨gs1, outs, houts, hM1, hB1, hev1⟩
    let orRes := orChainAux M (M + 2 + gs0.length + gs1.length) outs
    have hor := orChainAux_props M (M + 2 + gs0.length + gs1.length) outs (by omega) houts
    refine ⟨gs1 ++ orRes.1, orRes.2, ?_, ?_, ?_, ?_⟩
    · have h1 : orRes.2 < M + 2 + gs0.length + gs1.length + outs.length := hor.2.1; have h2 : orRes.1.length = outs.length := hor.1; simp only [List.length_append]; omega
    · intro g hg; simp only [List.mem_append] at hg
      rcases hg with hg | hg
      · exact hM1 g hg
      · have := hor.2.2.1 g hg; exact ⟨Or.inr this.1, by omega⟩
    · exact append_gates_readsBack (M + 2 + gs0.length) gs1 orRes.1 hB1 hor.2.2.2.1
    · intro x
      dsimp only
      let w0 := runGates gs0 (List.ofFn x ++ [false, true])
      have hw0_len : w0.length = M + 2 + gs0.length := by dsimp only [w0]; rw [runGates_length]; simp
      rw [runGates_append]
      have hlen1 : (runGates gs1 w0).length = M + 2 + gs0.length + gs1.length := by rw [runGates_length, hw0_len]
      rw [hor.2.2.2.2 (runGates gs1 w0) hlen1]
      have hwM : (runGates gs1 w0).getD M false = false := by
        rw [runGates_initial_getD gs1 w0 M (by omega)]
        dsimp only [w0]; rw [runGates_initial_getD gs0 _ M (by simp)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp : (List.ofFn x).length ≤ M)]
      rw [hwM, Bool.false_or, hev1 x w0 hw0_len (fun _ _ => rfl)]
  -- Build the `r` negated bits `c_{r-1}, ..., c_0` of `kVal x` in `r` steps (1 NOT gate per step)!
  have hbuild_bits : ∀ s : Nat, s ≤ r →
      ∃ (gs : List Gate) (negW : Fin r → Nat),
        FanInTwo ⟨gs, 0⟩ ∧ ReadsBack (M + 2) ⟨gs, 0⟩ ∧ notCount ⟨gs, 0⟩ ≤ s ∧
        (∀ i : Fin r, r - s ≤ i.val → negW i < M + 2 + gs.length ∧
          ∀ x : Fin M → Bool, (runGates gs (List.ofFn x ++ [false, true])).getD (negW i) false =
            !((kVal x).testBit i.val)) := by
    intro s
    induction s with
    | zero =>
      intro _
      exact ⟨[], fun _ => 0, by simp [FanInTwo], by simp [ReadsBack, Circuit.size], by simp [notCount],
             fun i hi => by omega⟩
    | succ s ih =>
      intro hs
      rcases ih (by omega) with ⟨gs, negW, hF, hB, hnc, hbits⟩
      let j : Nat := r - (s + 1)
      have hj_lt : j < r := by omega
      -- For each initial p < 2^s (representing the top s bits `r - s .. r - 1` of kVal x),
      -- threshold = 2 * (p * 2^(j+1) + 2^j), and wires = negW(j + 1 + i) for i < s with !p.testBit i!
      let terms : List (List Nat × Nat) := (List.range (2 ^ s)).map (fun p =>
        let ws : List Nat := (List.range s).filterMap (fun i =>
          if h : j + 1 + i < r then
            if p.testBit i = false then some (negW ⟨j + 1 + i, h⟩) else none
          else none)
        (ws, 2 * (p * 2 ^ (j + 1) + 2 ^ j)))
      have hterms_lt : ∀ t ∈ terms, ∀ wi ∈ t.1, wi < M + 2 + gs.length := by
        intro t ht wi hwi
        rcases List.mem_map.mp ht with ⟨p, _, rfl⟩
        rcases List.mem_filterMap.mp hwi with ⟨i, hi_rng, hi_eq⟩
        split_ifs at hi_eq with h1 h2 <;> try cases hi_eq
        exact (hbits ⟨j + 1 + i, h1⟩ (by dsimp only [j]; omega)).1
      rcases hbuild_combo gs terms hterms_lt with ⟨gs_add, out_b, hout_b, hM_add, hB_add, hev_add⟩
      let g_not : Gate := ⟨GateOp.not, [out_b]⟩
      let gs' : List Gate := gs ++ gs_add ++ [g_not]
      let out_c : Nat := M + 2 + gs.length + gs_add.length
      let negW' : Fin r → Nat := fun i => if i.val = j then out_c else negW i
      have hF' : FanInTwo ⟨gs', 0⟩ := by
        intro g hg; dsimp only [gs'] at hg; simp only [List.mem_append, List.mem_singleton] at hg
        rcases hg with (hg | hg) | rfl
        · exact hF g hg
        · rcases (hM_add g hg).1 with h1 | h1 <;> exact ⟨by simp [h1], (hM_add g hg).2⟩
        · exact ⟨by simp [g_not], by simp [g_not]⟩
      have hB' : ReadsBack (M + 2) ⟨gs', 0⟩ := by
        have hB12 : ∀ idx < (gs ++ gs_add).length,
            ∀ i ∈ ((gs ++ gs_add).getD idx ⟨GateOp.or, []⟩).inputs, i < M + 2 + idx :=
          append_gates_readsBack (M + 2) gs gs_add hB hB_add
        have hB3 : ∀ idx < ([g_not] : List Gate).length,
            ∀ i ∈ (([g_not] : List Gate).getD idx ⟨GateOp.or, []⟩).inputs,
              i < (M + 2 + (gs ++ gs_add).length) + idx := by
          intro idx hidx i hi
          have h0 : idx = 0 := by simp at hidx; omega
          subst h0; simp only [List.getD_cons_zero, g_not, List.mem_singleton] at hi
          subst hi; rw [List.length_append]; omega
        exact append_gates_readsBack (M + 2) (gs ++ gs_add) [g_not] hB12 hB3
      have hnc' : notCount ⟨gs', 0⟩ ≤ s + 1 := by
        rw [notCount_eq] at hnc ⊢
        dsimp only [gs']
        rw [List.filter_append, List.filter_append, List.length_append, List.length_append]
        have h0 : (gs_add.filter (fun g => match g.op with | GateOp.not => true | _ => false)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro g hg; rcases (hM_add g hg).1 with h1 | h1 <;> simp [h1]
        have h1 : ([g_not].filter (fun g => match g.op with | GateOp.not => true | _ => false)).length = 1 := rfl
        dsimp only at hnc; omega
      refine ⟨gs', negW', hF', hB', hnc', ?_⟩
      intro i hi
      by_cases hij : i.val = j
      · dsimp only [negW']; rw [if_pos hij]
        refine ⟨by dsimp only [gs', out_c]; simp only [List.length_append, List.length_singleton]; omega, fun x => ?_⟩
        rw [hij]
        let w0 := runGates gs (List.ofFn x ++ [false, true])
        have hw0_len : w0.length = M + 2 + gs.length := by dsimp only [w0]; rw [runGates_length]; simp
        have hw1_len : (runGates gs_add w0).length = out_c := by rw [runGates_length, hw0_len]
        dsimp only [gs']
        rw [runGates_append, runGates_append]
        change (runGates [g_not] (runGates gs_add w0)).getD out_c false = _
        have hget_not : (runGates [g_not] (runGates gs_add w0)).getD out_c false = !((runGates gs_add w0).getD out_b false) := by
          have hstep : runGates [g_not] (runGates gs_add w0) =
              runGates gs_add w0 ++ [!((runGates gs_add w0).getD out_b false)] := by
            simp [runGates, g_not, GateOp.eval]
          rw [hstep, ← hw1_len]; simp [List.getD_eq_getElem?_getD]
        rw [hget_not, hev_add x]
        congr 1
        -- Key arithmetic: `terms.any ... = (kVal x).testBit j`!
        let p0 : Nat := kVal x / 2 ^ (j + 1)
        have hp0_lt : p0 < 2 ^ s := by
          have hk := hkVal_lt x
          have hpow : 2 ^ r = 2 ^ s * 2 ^ (j + 1) := by rw [← pow_add]; congr 1; omega
          dsimp only [p0]; rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
        have hp0_bits : ∀ i' < s, p0.testBit i' = (kVal x).testBit (j + 1 + i') := by
          intro i' _
          dsimp only [p0]
          rw [Nat.testBit_div_two_pow, Nat.add_comm]
        have hterm_eval : ∀ p < 2 ^ s,
            (((List.range s).filterMap (fun i' =>
              if h : j + 1 + i' < r then
                if p.testBit i' = false then some (negW ⟨j + 1 + i', h⟩) else none
              else none)).all (fun wi => w0.getD wi false) &&
             decide (2 * (p * 2 ^ (j + 1) + 2 ^ j) ≤ altVal x)) =
            (decide (∀ i' < s, p.testBit i' = false → p0.testBit i' = false) &&
             decide (p * 2 ^ (j + 1) + 2 ^ j ≤ kVal x)) := by
          intro p _
          have h2le : decide (2 * (p * 2 ^ (j + 1) + 2 ^ j) ≤ altVal x) =
              decide (p * 2 ^ (j + 1) + 2 ^ j ≤ kVal x) := by
            dsimp only [kVal]; simp only [decide_eq_decide]; omega
          rw [h2le]; congr 1
          cases hdec : decide (∀ i' < s, p.testBit i' = false → p0.testBit i' = false) with
          | true =>
            have hall := of_decide_eq_true hdec
            rw [List.all_eq_true]
            intro wi hwi
            rcases List.mem_filterMap.mp hwi with ⟨i', hi'_rng, hi'_eq⟩
            have hi'_lt : i' < s := List.mem_range.mp hi'_rng
            split_ifs at hi'_eq with h1 h2 <;> try cases hi'_eq
            have hb := (hbits ⟨j + 1 + i', h1⟩ (by dsimp only [j]; omega)).2 x
            change w0.getD (negW ⟨j + 1 + i', h1⟩) false = _ at hb
            rw [hb, ← hp0_bits i' hi'_lt, hall i' hi'_lt h2]; rfl
          | false =>
            have hnot := of_decide_eq_false hdec
            push Not at hnot
            rcases hnot with ⟨i', hi'_lt, hpf, hp0t⟩
            rw [List.all_eq_false]
            have h1 : j + 1 + i' < r := by omega
            refine ⟨negW ⟨j + 1 + i', h1⟩, ?_, ?_⟩
            · exact List.mem_filterMap.mpr ⟨i', List.mem_range.mpr hi'_lt, by simp [h1, hpf]⟩
            · have hb := (hbits ⟨j + 1 + i', h1⟩ (by dsimp only [j]; omega)).2 x
              change w0.getD (negW ⟨j + 1 + i', h1⟩) false = _ at hb
              rw [hb, ← hp0_bits i' hi'_lt]
              cases hp0v : p0.testBit i' <;> simp [hp0v] at hp0t ⊢
        -- Now prove `terms.any ... = (kVal x).testBit j`!
        -- Let's prove the exact lemma `lt_exists_bit_false_true`:
        have hlt_bit : ∀ a b : Nat, a < b → b < 2 ^ s → ∃ i' < s, a.testBit i' = false ∧ b.testBit i' = true := by
          intro a b hab hb
          by_contra hno; push Not at hno
          have hle_or : ∀ i' : Nat, b.testBit i' = true → a.testBit i' = true := by
            intro i' hbi
            by_cases his : i' < s
            · cases hai : a.testBit i'
              · exact absurd hbi (hno i' his hai)
              · rfl
            · have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega : s ≤ i')))
              rw [this] at hbi; cases hbi
          -- If every 1-bit of b is a 1-bit of a, then b <= a!
          have hle_ba : b ≤ a := by
            have hgen : ∀ n x y : Nat, x < 2 ^ n → (∀ k, x.testBit k = true → y.testBit k = true) → x ≤ y := by
              intro n; induction n with
              | zero => intro x y hx _; omega
              | succ n ihn =>
                intro x y hx hxy
                have hdiv : x / 2 ≤ y / 2 := ihn (x / 2) (y / 2) (by rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [pow_succ] at hx; omega)
                  (fun k hk => by
                    have h1 := hxy (k + 1) (by rwa [Nat.testBit_succ])
                    rwa [Nat.testBit_succ] at h1)
                have hmod : x % 2 ≤ y % 2 := by
                  have h0 := hxy 0
                  simp only [Nat.testBit_zero] at h0
                  by_cases hx1 : x % 2 = 1
                  · have := h0 (by simp [hx1]); simp at this; omega
                  · omega
                omega
            exact hgen s b a hb hle_or
          omega
        cases hkj : (kVal x).testBit j with
        | true =>
          rw [List.any_eq_true]
          refine ⟨_, List.mem_map.mpr ⟨p0, List.mem_range.mpr hp0_lt, rfl⟩, ?_⟩
          rw [hterm_eval p0 hp0_lt]
          have h1 : decide (∀ i' < s, p0.testBit i' = false → p0.testBit i' = false) = true :=
            decide_eq_true (fun _ _ h => h)
          have h2 : p0 * 2 ^ (j + 1) + 2 ^ j ≤ kVal x := by
            have hbit : (kVal x / 2 ^ j) % 2 = 1 := by
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at hkj
              simpa [Nat.and_one_is_mod] using hkj
            have hdiv : kVal x / 2 ^ j = 2 * p0 + 1 := by
              dsimp only [p0]
              have hq : kVal x / 2 ^ (j + 1) = (kVal x / 2 ^ j) / 2 := by
                rw [pow_succ, ← Nat.div_div_eq_div_mul]
              omega
            have hrem := Nat.div_add_mod (kVal x) (2 ^ j)
            rw [hdiv] at hrem
            have hpow : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
            have hmul : 2 ^ j * (2 * p0 + 1) = p0 * 2 ^ (j + 1) + 2 ^ j := by rw [hpow]; ring
            omega
          simp [h1, h2]
        | false =>
          rw [List.any_eq_false]
          intro t ht
          rcases List.mem_map.mp ht with ⟨p, hp_rng, rfl⟩
          have hp_lt : p < 2 ^ s := List.mem_range.mp hp_rng
          rw [hterm_eval p hp_lt]
          by_cases hlt : p < p0
          · rcases hlt_bit p p0 hlt hp0_lt with ⟨i', hi', hpf, hp0t⟩
            have hf : decide (∀ i' < s, p.testBit i' = false → p0.testBit i' = false) = false := by
              rw [decide_eq_false_iff_not]; intro hall
              have := hall i' hi' hpf; rw [hp0t] at this; cases this
            simp [hf]
          · have hge : p0 ≤ p := by omega
            have hgt : kVal x < p * 2 ^ (j + 1) + 2 ^ j := by
              have hbit : (kVal x / 2 ^ j) % 2 = 0 := by
                rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at hkj
                have : (kVal x / 2 ^ j) % 2 = 0 ∨ (kVal x / 2 ^ j) % 2 = 1 := by omega
                rcases this with h | h
                · exact h
                · simp [Nat.and_one_is_mod, h] at hkj
              have hdiv : kVal x / 2 ^ j = 2 * p0 := by
                dsimp only [p0]
                have hq : kVal x / 2 ^ (j + 1) = (kVal x / 2 ^ j) / 2 := by
                  rw [pow_succ, ← Nat.div_div_eq_div_mul]
                omega
              have hrem : kVal x % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
              have hdm := Nat.div_add_mod (kVal x) (2 ^ j)
              rw [hdiv] at hdm
              have hpow : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
              have hmul1 : 2 ^ j * (2 * p0) = p0 * 2 ^ (j + 1) := by rw [hpow]; ring
              have hmul2 : p0 * 2 ^ (j + 1) ≤ p * 2 ^ (j + 1) := Nat.mul_le_mul_right _ hge
              omega
            have hf : decide (p * 2 ^ (j + 1) + 2 ^ j ≤ kVal x) = false := by
              rw [decide_eq_false_iff_not]; omega
            simp [hf]
      · dsimp only [negW']; rw [if_neg hij]
        have hi_pre : r - s ≤ i.val := by omega
        have hb := hbits i hi_pre
        refine ⟨by dsimp only [gs']; simp only [List.length_append, List.length_singleton]; omega, fun x => ?_⟩
        dsimp only [gs']
        rw [runGates_append, runGates_append]
        have hw0_len : (runGates gs (List.ofFn x ++ [false, true])).length = M + 2 + gs.length := by
          rw [runGates_length]; simp
        have hw1_len : (runGates gs_add (runGates gs (List.ofFn x ++ [false, true]))).length =
            M + 2 + gs.length + gs_add.length := by rw [runGates_length, hw0_len]
        rw [runGates_initial_getD [g_not] _ (negW i) (by omega),
            runGates_initial_getD gs_add _ (negW i) (by omega)]
        exact hb.2 x
  -- Invoke `hbuild_bits r le_rfl`, then combine all `t < 2^r` with `O_t(x) := [2*t + 1 ≤ altVal x]`!
  rcases hbuild_bits r le_rfl with ⟨gs, negW, hF, hB, hnc, hbits⟩
  let finalTerms : List (List Nat × Nat) := (List.range (2 ^ r)).map (fun t =>
    let ws : List Nat := (List.range r).filterMap (fun i =>
      if h : i < r then
        if t.testBit i = false then some (negW ⟨i, h⟩) else none
      else none)
    (ws, 2 * t + 1))
  have hft_lt : ∀ u ∈ finalTerms, ∀ wi ∈ u.1, wi < M + 2 + gs.length := by
    intro u hu wi hwi
    rcases List.mem_map.mp hu with ⟨t, _, rfl⟩
    rcases List.mem_filterMap.mp hwi with ⟨i, _, hi_eq⟩
    split_ifs at hi_eq with h1 h2 <;> try cases hi_eq
    exact (hbits ⟨i, h1⟩ (by omega)).1
  rcases hbuild_combo gs finalTerms hft_lt with ⟨gs_fin, out_fin, hout_fin, hM_fin, hB_fin, hev_fin⟩
  let C : Circuit := ⟨gs ++ gs_fin, out_fin⟩
  have hCF : FanInTwo C := by
    intro g hg; dsimp only [C] at hg; simp only [List.mem_append] at hg
    rcases hg with hg | hg
    · exact hF g hg
    · rcases (hM_fin g hg).1 with h1 | h1 <;> exact ⟨by simp [h1], (hM_fin g hg).2⟩
  have hCB : ReadsBack (M + 2) C := append_gates_readsBack (M + 2) gs gs_fin hB hB_fin
  have hCnc : notCount C ≤ r := by
    rw [notCount_eq] at hnc ⊢
    dsimp only [C]; rw [List.filter_append, List.length_append]
    have h0 : (gs_fin.filter (fun g => match g.op with | GateOp.not => true | _ => false)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro g hg; rcases (hM_fin g hg).1 with h1 | h1 <;> simp [h1]
    dsimp only at hnc; omega
  refine ⟨C, hCF, hCB, by dsimp only [C, Circuit.size]; rw [List.length_append]; omega, hCnc, ?_⟩
  intro x
  dsimp only [Circuit.eval, C]
  change (runGates (gs ++ gs_fin) (List.ofFn x ++ [false, true])).getD out_fin false = F x
  rw [runGates_append, hev_fin x, hF_iff x]
  let w0 := runGates gs (List.ofFn x ++ [false, true])
  have hterm_eval : ∀ t < 2 ^ r,
      (((List.range r).filterMap (fun i =>
        if h : i < r then
          if t.testBit i = false then some (negW ⟨i, h⟩) else none
        else none)).all (fun wi => w0.getD wi false) &&
       decide (2 * t + 1 ≤ altVal x)) =
      (decide (∀ i < r, t.testBit i = false → (kVal x).testBit i = false) &&
       decide (2 * t + 1 ≤ altVal x)) := by
    intro t _
    congr 1
    cases hdec : decide (∀ i < r, t.testBit i = false → (kVal x).testBit i = false) with
    | true =>
      have hall := of_decide_eq_true hdec
      rw [List.all_eq_true]
      intro wi hwi
      rcases List.mem_filterMap.mp hwi with ⟨i, hi_rng, hi_eq⟩
      have hi_lt : i < r := List.mem_range.mp hi_rng
      rw [dif_pos hi_lt] at hi_eq
      split_ifs at hi_eq with h2 <;> try cases hi_eq
      have hb := (hbits ⟨i, hi_lt⟩ (by omega)).2 x
      change w0.getD (negW ⟨i, hi_lt⟩) false = _ at hb
      rw [hb, hall i hi_lt h2]; rfl
    | false =>
      have hnot := of_decide_eq_false hdec; push Not at hnot
      rcases hnot with ⟨i, hi_lt, htf, hkt⟩
      rw [List.all_eq_false]
      refine ⟨negW ⟨i, hi_lt⟩, ?_, ?_⟩
      · exact List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi_lt, by simp [hi_lt, htf]⟩
      · have hb := (hbits ⟨i, hi_lt⟩ (by omega)).2 x
        change w0.getD (negW ⟨i, hi_lt⟩) false = _ at hb
        rw [hb]; cases hv : (kVal x).testBit i <;> simp [hv] at hkt ⊢
  have hlt_bit : ∀ a b : Nat, a < b → b < 2 ^ r → ∃ i < r, a.testBit i = false ∧ b.testBit i = true := by
    intro a b hab hb
    by_contra hno; push Not at hno
    have hle_or : ∀ i : Nat, b.testBit i = true → a.testBit i = true := by
      intro i hbi
      by_cases hir : i < r
      · cases hai : a.testBit i
        · exact absurd hbi (hno i hir hai)
        · rfl
      · have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega : r ≤ i)))
        rw [this] at hbi; cases hbi
    have hle_ba : b ≤ a := by
      have hgen : ∀ n x y : Nat, x < 2 ^ n → (∀ k, x.testBit k = true → y.testBit k = true) → x ≤ y := by
        intro n; induction n with
        | zero => intro x y hx _; omega
        | succ n ihn =>
          intro x y hx hxy
          have hdiv : x / 2 ≤ y / 2 := ihn (x / 2) (y / 2) (by rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [pow_succ] at hx; omega)
            (fun k hk => by have h1 := hxy (k + 1) (by rwa [Nat.testBit_succ]); rwa [Nat.testBit_succ] at h1)
          have hmod : x % 2 ≤ y % 2 := by
            have h0 := hxy 0; simp only [Nat.testBit_zero] at h0
            by_cases hx1 : x % 2 = 1
            · have := h0 (by simp [hx1]); simp at this; omega
            · omega
          omega
      exact hgen r b a hb hle_or
    omega
  cases hodd : decide (altVal x % 2 = 1) with
  | true =>
    have h1 := of_decide_eq_true hodd
    rw [List.any_eq_true]
    refine ⟨_, List.mem_map.mpr ⟨kVal x, List.mem_range.mpr (hkVal_lt x), rfl⟩, ?_⟩
    rw [hterm_eval (kVal x) (hkVal_lt x)]
    have ha : decide (∀ i < r, (kVal x).testBit i = false → (kVal x).testBit i = false) = true :=
      decide_eq_true (fun _ _ h => h)
    have hb : 2 * kVal x + 1 ≤ altVal x := by dsimp only [kVal]; omega
    simp [ha, hb]
  | false =>
    have h0 := of_decide_eq_false hodd
    rw [List.any_eq_false]
    intro u hu
    rcases List.mem_map.mp hu with ⟨t, ht_rng, rfl⟩
    have ht_lt : t < 2 ^ r := List.mem_range.mp ht_rng
    rw [hterm_eval t ht_lt]
    by_cases hlt : t < kVal x
    · rcases hlt_bit t (kVal x) hlt (hkVal_lt x) with ⟨i, hi, htf, hkt⟩
      have hf : decide (∀ i < r, t.testBit i = false → (kVal x).testBit i = false) = false := by
        rw [decide_eq_false_iff_not]; intro hall
        have := hall i hi htf; rw [hkt] at this; cases this
      simp [hf]
    · have hgt : altVal x < 2 * t + 1 := by
        have : altVal x % 2 = 0 := by omega
        dsimp only [kVal] at hlt ⊢; omega
      have hf : decide (2 * t + 1 ≤ altVal x) = false := by rw [decide_eq_false_iff_not]; omega
      rw [hf, Bool.and_false]; decide

-- =========================================================================
-- SECTION 4: Endpoint affordability (wt <= 1 and wt >= M - 1 have size <= n)
-- =========================================================================

private def jointPred (w t s : Nat) (U : Fin t → (Fin w → Bool) → Bool) : Prop :=
  ∃ D : Circuit,
    FanInTwo D ∧ ReadsBack (w + 2) D ∧ D.size ≤ s ∧
    ∃ tap : Fin t → Fin (w + 2 + D.size), ∀ j x,
      (D.wires (List.ofFn x ++ [false, true])).getD (tap j).val false = U j x

-- Point indicator `fun x => decide (x = a)` has a FanInTwo ReadsBack (n+2) circuit of size <= n!
private lemma point_indicator_circuit (n : Nat) (hn : 1 ≤ n) (a : Fin n → Bool) :
    ∃ D : Circuit, FanInTwo D ∧ ReadsBack (n + 2) D ∧ D.size ≤ n ∧
      ∃ out : Fin (n + 2 + D.size), ∀ x : Fin n → Bool,
        (D.wires (List.ofFn x ++ [false, true])).getD out.val false = decide (x = a) := by
  let S0 : List Nat := (List.finRange n).filterMap (fun i => if a i = false then some i.val else none)
  let S1 : List Nat := (List.finRange n).filterMap (fun i => if a i = true then some i.val else none)
  have hS_sum : S0.length + S1.length = n := by
    have hgen : ∀ l : List (Fin n),
        (l.filterMap (fun i => if a i = false then some i.val else none)).length +
        (l.filterMap (fun i => if a i = true then some i.val else none)).length = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons i rest ih =>
        simp only [List.filterMap_cons, List.length_cons]
        cases a i <;> simp <;> omega
    simpa [S0, S1, List.length_finRange] using hgen (List.finRange n)
  have hS0_mem : ∀ k, k ∈ S0 ↔ ∃ h : k < n, a ⟨k, h⟩ = false := by
    intro k; simp only [S0, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨i, hi⟩; split_ifs at hi with h <;> try cases hi
      exact ⟨i.isLt, h⟩
    · rintro ⟨hk, h⟩; exact ⟨⟨k, hk⟩, by simp [h]⟩
  have hS1_mem : ∀ k, k ∈ S1 ↔ ∃ h : k < n, a ⟨k, h⟩ = true := by
    intro k; simp only [S1, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨i, hi⟩; split_ifs at hi with h <;> try cases hi
      exact ⟨i.isLt, h⟩
    · rintro ⟨hk, h⟩; exact ⟨⟨k, hk⟩, by simp [h]⟩
  have hS0_lt : ∀ k ∈ S0, k < n + 2 := fun k hk => by rcases (hS0_mem k).mp hk with ⟨h, _⟩; omega
  have hS1_lt : ∀ k ∈ S1, k < n + 2 := fun k hk => by rcases (hS1_mem k).mp hk with ⟨h, _⟩; omega
  have hget_in : ∀ (x : Fin n → Bool) (k : Nat) (hk : k < n),
      (List.ofFn x ++ [false, true]).getD k false = x ⟨k, hk⟩ := by
    intro x k hk
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; exact hk : k < (List.ofFn x).length), List.getElem?_ofFn, hk, ↓reduceDIte, Option.getD_some]
  have hlen_in : ∀ x : Fin n → Bool, (List.ofFn x ++ [false, true]).length = n + 2 := fun _ => by simp
  cases h0 : S0 with
  | nil =>
    -- All bits of a are true! So S1 is nonempty (length n >= 1): andChain over S1 has length n - 1 <= n!
    cases h1 : S1 with
    | nil => rw [h0, h1] at hS_sum; simp at hS_sum; omega
    | cons u rest =>
      let res := andChainAux u (n + 2) rest
      have hres := andChainAux_props u (n + 2) rest
        (hS1_lt u (by rw [h1]; exact List.mem_cons_self))
        (fun k hk => hS1_lt k (by rw [h1]; exact List.mem_cons_of_mem u hk))
      have hsz : res.1.length ≤ n := by rw [hres.1]; rw [h0, h1] at hS_sum; simp at hS_sum; omega
      refine ⟨⟨res.1, 0⟩, ?_, hres.2.2.2.1, hsz, ⟨res.2, by have h1 : res.2 < _ := hres.2.1; have h2 : res.1.length = _ := hres.1; dsimp [Circuit.size]; omega⟩, ?_⟩
      · intro g hg; have := hres.2.2.1 g hg; exact ⟨by simp [this.1], by omega⟩
      · intro x
        change (runGates res.1 (List.ofFn x ++ [false, true])).getD res.2 false = _
        rw [hres.2.2.2.2 _ (hlen_in x)]
        have hall : ((List.ofFn x ++ [false, true]).getD u false &&
            rest.all (fun k => (List.ofFn x ++ [false, true]).getD k false)) =
            S1.all (fun k => (List.ofFn x ++ [false, true]).getD k false) := by rw [h1]; rfl
        rw [hall]
        cases hdec : decide (x = a) with
        | true =>
          have hxa := of_decide_eq_true hdec; subst hxa
          rw [List.all_eq_true]; intro k hk
          rcases (hS1_mem k).mp hk with ⟨hkn, hak⟩
          rw [hget_in x k hkn, hak]
        | false =>
          have hne := of_decide_eq_false hdec
          rw [List.all_eq_false]
          have hex : ∃ i : Fin n, x i ≠ a i := by
            by_contra hall'; push Not at hall'; exact hne (funext hall')
          rcases hex with ⟨i, hxi⟩
          have hai : a i = true := by
            cases h : a i
            · have : i.val ∈ S0 := (hS0_mem i.val).mpr ⟨i.isLt, h⟩
              rw [h0] at this; exact absurd this List.not_mem_nil
            · rfl
          refine ⟨i.val, (hS1_mem i.val).mpr ⟨i.isLt, hai⟩, ?_⟩
          rw [hget_in x i.val i.isLt]; rw [hai] at hxi; exact hxi
  | cons u0 r0 =>
    cases h1 : S1 with
    | nil =>
      -- All bits of a are false! orChain over S0 (length n - 1) + 1 NOT gate = n gates!
      let res := orChainAux u0 (n + 2) r0
      have hres := orChainAux_props u0 (n + 2) r0
        (hS0_lt u0 (by rw [h0]; exact List.mem_cons_self))
        (fun k hk => hS0_lt k (by rw [h0]; exact List.mem_cons_of_mem u0 hk))
      let g_not : Gate := ⟨GateOp.not, [res.2]⟩
      let gs := res.1 ++ [g_not]
      have hsz : gs.length ≤ n := by
        dsimp only [gs]; rw [List.length_append, List.length_singleton, hres.1]
        rw [h0, h1] at hS_sum; simp at hS_sum; omega
      have hB : ReadsBack (n + 2) ⟨gs, 0⟩ := by
        refine append_gates_readsBack (n + 2) res.1 [g_not] hres.2.2.2.1 ?_
        intro j hj i hi
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0; simp only [List.getD_cons_zero, g_not, List.mem_singleton] at hi
        subst hi; have h1 : res.2 < _ := hres.2.1; have h2 : res.1.length = _ := hres.1; omega
      refine ⟨⟨gs, 0⟩, ?_, hB, hsz, ⟨n + 2 + res.1.length, by dsimp [Circuit.size, gs]; rw [List.length_append, List.length_singleton]; omega⟩, ?_⟩
      · intro g hg; dsimp only [gs] at hg; simp only [List.mem_append, List.mem_singleton] at hg
        rcases hg with hg | rfl
        · have := hres.2.2.1 g hg; exact ⟨by simp [this.1], by omega⟩
        · exact ⟨by simp [g_not], by simp [g_not]⟩
      · intro x
        change (runGates (res.1 ++ [g_not]) (List.ofFn x ++ [false, true])).getD (n + 2 + res.1.length) false = _
        rw [runGates_append]
        have hlen1 : (runGates res.1 (List.ofFn x ++ [false, true])).length = n + 2 + res.1.length := by
          rw [runGates_length, hlen_in x]
        have hnot : (runGates [g_not] (runGates res.1 (List.ofFn x ++ [false, true]))).getD (n + 2 + res.1.length) false =
            !((runGates res.1 (List.ofFn x ++ [false, true])).getD res.2 false) := by
          have hstep : runGates [g_not] (runGates res.1 (List.ofFn x ++ [false, true])) =
              runGates res.1 (List.ofFn x ++ [false, true]) ++ [!((runGates res.1 (List.ofFn x ++ [false, true])).getD res.2 false)] := by
            simp [runGates, g_not, GateOp.eval]
          rw [hstep, ← hlen1]; simp [List.getD_eq_getElem?_getD]
        rw [hnot, hres.2.2.2.2 _ (hlen_in x)]
        have hany : ((List.ofFn x ++ [false, true]).getD u0 false ||
            r0.any (fun k => (List.ofFn x ++ [false, true]).getD k false)) =
            S0.any (fun k => (List.ofFn x ++ [false, true]).getD k false) := by rw [h0]; rfl
        rw [hany]
        cases hdec : decide (x = a) with
        | true =>
          have hxa := of_decide_eq_true hdec; subst hxa
          have hfalse : S0.any (fun k => (List.ofFn x ++ [false, true]).getD k false) = false := by
            rw [List.any_eq_false]; intro k hk
            rcases (hS0_mem k).mp hk with ⟨hkn, hak⟩
            rw [hget_in x k hkn, hak]; decide
          rw [hfalse]; rfl
        | false =>
          have hne := of_decide_eq_false hdec
          have htrue : S0.any (fun k => (List.ofFn x ++ [false, true]).getD k false) = true := by
            rw [List.any_eq_true]
            have hex : ∃ i : Fin n, x i ≠ a i := by
              by_contra hall'; push Not at hall'; exact hne (funext hall')
            rcases hex with ⟨i, hxi⟩
            have hai : a i = false := by
              cases h : a i
              · rfl
              · have : i.val ∈ S1 := (hS1_mem i.val).mpr ⟨i.isLt, h⟩
                rw [h1] at this; exact absurd this List.not_mem_nil
            refine ⟨i.val, (hS0_mem i.val).mpr ⟨i.isLt, hai⟩, ?_⟩
            rw [hget_in x i.val i.isLt]; rw [hai] at hxi
            cases hx : x i <;> simp [hx] at hxi ⊢
          rw [htrue]; rfl
    | cons u1 r1 =>
      -- Both S0 and S1 nonempty: orChain(S0) + NOT + andChain(S1) + AND = (|S0|-1)+1+(|S1|-1)+1 = n gates!
      let res0 := orChainAux u0 (n + 2) r0
      have hres0 := orChainAux_props u0 (n + 2) r0
        (hS0_lt u0 (by rw [h0]; exact List.mem_cons_self))
        (fun k hk => hS0_lt k (by rw [h0]; exact List.mem_cons_of_mem u0 hk))
      let g_not : Gate := ⟨GateOp.not, [res0.2]⟩
      let w_not : Nat := n + 2 + res0.1.length
      let res1 := andChainAux u1 (w_not + 1) r1
      have hres1 := andChainAux_props u1 (w_not + 1) r1
        (by have := hS1_lt u1 (by rw [h1]; exact List.mem_cons_self); omega)
        (fun k hk => by have := hS1_lt k (by rw [h1]; exact List.mem_cons_of_mem u1 hk); omega)
      let g_and : Gate := ⟨GateOp.and, [w_not, res1.2]⟩
      let gs := res0.1 ++ [g_not] ++ res1.1 ++ [g_and]
      let outW : Nat := n + 2 + res0.1.length + 1 + res1.1.length
      have hsz : gs.length ≤ n := by
        dsimp only [gs]; simp only [List.length_append, List.length_singleton]
        rw [hres0.1, hres1.1]; rw [h0, h1] at hS_sum; simp at hS_sum; omega
      have hB : ReadsBack (n + 2) ⟨gs, 0⟩ := by
        have hB1 : ∀ j < (res0.1 ++ [g_not]).length,
            ∀ i ∈ ((res0.1 ++ [g_not]).getD j ⟨GateOp.or, []⟩).inputs, i < n + 2 + j := by
          refine append_gates_readsBack (n + 2) res0.1 [g_not] hres0.2.2.2.1 ?_
          intro j hj i hi; have hj0 : j = 0 := by simp at hj; omega
          subst hj0; simp only [List.getD_cons_zero, g_not, List.mem_singleton] at hi
          subst hi; have h1 : res0.2 < _ := hres0.2.1; have h2 : res0.1.length = _ := hres0.1; omega
        have hB2 : ∀ j < (res0.1 ++ [g_not] ++ res1.1).length,
            ∀ i ∈ ((res0.1 ++ [g_not] ++ res1.1).getD j ⟨GateOp.or, []⟩).inputs, i < n + 2 + j := by
          refine append_gates_readsBack (n + 2) (res0.1 ++ [g_not]) res1.1 hB1 ?_
          intro j hj i hi
          have := hres1.2.2.2.1 j hj i hi
          rw [List.length_append, List.length_singleton]; omega
        refine append_gates_readsBack (n + 2) (res0.1 ++ [g_not] ++ res1.1) [g_and] hB2 ?_
        intro j hj i hi
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0; simp only [List.getD_cons_zero, g_and, List.mem_cons, List.not_mem_nil, or_false] at hi
        simp only [List.length_append, List.length_singleton]
        rcases hi with rfl | rfl
        · dsimp only [w_not]; omega
        · have h1 : res1.2 < _ := hres1.2.1; have h2 : res1.1.length = _ := hres1.1; dsimp only [w_not] at *; omega
      refine ⟨⟨gs, 0⟩, ?_, hB, hsz, ⟨outW, by dsimp [Circuit.size, gs, outW]; simp only [List.length_append, List.length_singleton]; omega⟩, ?_⟩
      · intro g hg; dsimp only [gs] at hg; simp only [List.mem_append, List.mem_singleton] at hg
        rcases hg with ((hg | rfl) | hg) | rfl
        · have := hres0.2.2.1 g hg; exact ⟨by simp [this.1], by omega⟩
        · exact ⟨by simp [g_not], by simp [g_not]⟩
        · have := hres1.2.2.1 g hg; exact ⟨by simp [this.1], by omega⟩
        · exact ⟨by simp [g_and], by simp [g_and]⟩
      · intro x
        let x0 := List.ofFn x ++ [false, true]
        let w1 := runGates res0.1 x0
        let w2 := runGates [g_not] w1
        let w3 := runGates res1.1 w2
        have hw1_len : w1.length = n + 2 + res0.1.length := by dsimp only [w1]; rw [runGates_length, hlen_in x]
        have hw2_len : w2.length = w_not + 1 := by dsimp only [w2, w_not]; rw [runGates_length, hw1_len]; simp
        have hw3_len : w3.length = outW := by dsimp only [w3, outW, w_not]; rw [runGates_length, hw2_len]
        change (runGates gs x0).getD outW false = _
        dsimp only [gs]; rw [runGates_append, runGates_append, runGates_append]
        change (runGates [g_and] w3).getD outW false = _
        have hand_val : (runGates [g_and] w3).getD outW false = (w3.getD w_not false && w3.getD res1.2 false) := by
          dsimp only [runGates, g_and]
          simp only [List.foldl_cons, List.foldl_nil, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
          rw [← hw3_len]; simp [List.getD_eq_getElem?_getD]
        rw [hand_val]
        have hnot_val : w3.getD w_not false = !(w1.getD res0.2 false) := by
          dsimp only [w3]; rw [runGates_initial_getD res1.1 w2 w_not (by omega)]
          dsimp only [w2, runGates, g_not]
          simp only [List.foldl_cons, List.foldl_nil, GateOp.eval, List.map_cons, List.map_nil, List.headD_cons]
          have : w_not = w1.length := hw1_len.symm
          rw [this]; simp [List.getD_eq_getElem?_getD]
        have hres0_val : w1.getD res0.2 false = S0.any (fun k => x0.getD k false) := by
          dsimp only [w1]; rw [hres0.2.2.2.2 x0 (hlen_in x), h0]; rfl
        have hres1_val : w3.getD res1.2 false = S1.all (fun k => x0.getD k false) := by
          dsimp only [w3]; rw [hres1.2.2.2.2 w2 hw2_len]
          have hpre_x : ∀ k < n + 2, w2.getD k false = x0.getD k false := fun k hk => by
            dsimp only [w2, w1]
            rw [runGates_initial_getD [g_not] _ k (by change k < w1.length; omega), runGates_initial_getD res0.1 x0 k (by rw [hlen_in x]; omega)]
          have hall_eq : ∀ l : List Nat, (∀ k ∈ l, k < n + 2) →
              l.all (fun k => w2.getD k false) = l.all (fun k => x0.getD k false) := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons k ks ihk =>
              intro hl; simp only [List.all_cons, hpre_x k (hl k List.mem_cons_self),
                                   ihk (fun z hz => hl z (List.mem_cons_of_mem k hz))]
          rw [hpre_x u1 (hS1_lt u1 (by rw [h1]; exact List.mem_cons_self)),
              hall_eq r1 (fun k hk => hS1_lt k (by rw [h1]; exact List.mem_cons_of_mem u1 hk)), h1]; rfl
        rw [hnot_val, hres0_val, hres1_val]
        cases hdec : decide (x = a) with
        | true =>
          have hxa := of_decide_eq_true hdec; subst hxa
          have hf0 : S0.any (fun k => x0.getD k false) = false := by
            rw [List.any_eq_false]; intro k hk
            rcases (hS0_mem k).mp hk with ⟨hkn, hak⟩
            rw [hget_in x k hkn, hak]; decide
          have ht1 : S1.all (fun k => x0.getD k false) = true := by
            rw [List.all_eq_true]; intro k hk
            rcases (hS1_mem k).mp hk with ⟨hkn, hak⟩
            rw [hget_in x k hkn, hak]
          rw [hf0, ht1]; rfl
        | false =>
          have hne := of_decide_eq_false hdec
          have hex : ∃ i : Fin n, x i ≠ a i := by
            by_contra hall'; push Not at hall'; exact hne (funext hall')
          rcases hex with ⟨i, hxi⟩
          cases hai : a i with
          | false =>
            have ht0 : S0.any (fun k => x0.getD k false) = true := by
              rw [List.any_eq_true]
              refine ⟨i.val, (hS0_mem i.val).mpr ⟨i.isLt, hai⟩, ?_⟩
              rw [hget_in x i.val i.isLt]; rw [hai] at hxi; cases hx : x i <;> simp [hx] at hxi ⊢
            rw [ht0]; simp
          | true =>
            have hf1 : S1.all (fun k => x0.getD k false) = false := by
              rw [List.all_eq_false]
              refine ⟨i.val, (hS1_mem i.val).mpr ⟨i.isLt, hai⟩, ?_⟩
              rw [hget_in x i.val i.isLt]; rw [hai] at hxi; exact hxi
            rw [hf1]; simp

-- Negated point indicator `fun x => decide (x ≠ a)` ALSO has size <= n (exact dual: OR/AND/NOT)!
private lemma neg_point_indicator_circuit (n : Nat) (hn : 1 ≤ n) (a : Fin n → Bool) :
    ∃ D : Circuit, FanInTwo D ∧ ReadsBack (n + 2) D ∧ D.size ≤ n ∧
      ∃ out : Fin (n + 2 + D.size), ∀ x : Fin n → Bool,
        (D.wires (List.ofFn x ++ [false, true])).getD out.val false = decide (x ≠ a) := by
  let S0 : List Nat := (List.finRange n).filterMap (fun i => if a i = false then some i.val else none)
  let S1 : List Nat := (List.finRange n).filterMap (fun i => if a i = true then some i.val else none)
  have hS_sum : S0.length + S1.length = n := by
    have hgen : ∀ l : List (Fin n),
        (l.filterMap (fun i => if a i = false then some i.val else none)).length +
        (l.filterMap (fun i => if a i = true then some i.val else none)).length = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons i rest ih =>
        simp only [List.filterMap_cons, List.length_cons]
        cases a i <;> simp <;> omega
    simpa [S0, S1, List.length_finRange] using hgen (List.finRange n)
  have hS0_mem : ∀ k, k ∈ S0 ↔ ∃ h : k < n, a ⟨k, h⟩ = false := by
    intro k; simp only [S0, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨i, hi⟩; split_ifs at hi with h <;> try cases hi
      exact ⟨i.isLt, h⟩
    · rintro ⟨hk, h⟩; exact ⟨⟨k, hk⟩, by simp [h]⟩
  have hS1_mem : ∀ k, k ∈ S1 ↔ ∃ h : k < n, a ⟨k, h⟩ = true := by
    intro k; simp only [S1, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨i, hi⟩; split_ifs at hi with h <;> try cases hi
      exact ⟨i.isLt, h⟩
    · rintro ⟨hk, h⟩; exact ⟨⟨k, hk⟩, by simp [h]⟩
  have hS0_lt : ∀ k ∈ S0, k < n + 2 := fun k hk => by rcases (hS0_mem k).mp hk with ⟨h, _⟩; omega
  have hS1_lt : ∀ k ∈ S1, k < n + 2 := fun k hk => by rcases (hS1_mem k).mp hk with ⟨h, _⟩; omega
  have hget_in : ∀ (x : Fin n → Bool) (k : Nat) (hk : k < n),
      (List.ofFn x ++ [false, true]).getD k false = x ⟨k, hk⟩ := by
    intro x k hk
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; exact hk : k < (List.ofFn x).length), List.getElem?_ofFn, hk, ↓reduceDIte, Option.getD_some]
  have hlen_in : ∀ x : Fin n → Bool, (List.ofFn x ++ [false, true]).length = n + 2 := fun _ => by simp
  cases h1 : S1 with
  | nil =>
    -- All bits of a are false! So x ≠ a ↔ OR(S0), size n - 1 <= n!
    cases h0 : S0 with
    | nil => rw [h0, h1] at hS_sum; simp at hS_sum; omega
    | cons u r =>
      let res := orChainAux u (n + 2) r
      have hres := orChainAux_props u (n + 2) r
        (hS0_lt u (by rw [h0]; exact List.mem_cons_self))
        (fun k hk => hS0_lt k (by rw [h0]; exact List.mem_cons_of_mem u hk))
      have hsz : res.1.length ≤ n := by rw [hres.1]; rw [h0, h1] at hS_sum; simp at hS_sum; omega
      refine ⟨⟨res.1, 0⟩, ?_, hres.2.2.2.1, hsz, ⟨res.2, by have h1 : res.2 < _ := hres.2.1; have h2 : res.1.length = _ := hres.1; dsimp [Circuit.size]; omega⟩, ?_⟩
      · intro g hg; have := hres.2.2.1 g hg; exact ⟨by simp [this.1], by omega⟩
      · intro x
        change (runGates res.1 (List.ofFn x ++ [false, true])).getD res.2 false = _
        rw [hres.2.2.2.2 _ (hlen_in x)]
        have hany : ((List.ofFn x ++ [false, true]).getD u false ||
            r.any (fun k => (List.ofFn x ++ [false, true]).getD k false)) =
            S0.any (fun k => (List.ofFn x ++ [false, true]).getD k false) := by rw [h0]; rfl
        rw [hany]
        cases hdec : decide (x ≠ a) with
        | true =>
          have hne := of_decide_eq_true hdec
          rw [List.any_eq_true]
          have hex : ∃ i : Fin n, x i ≠ a i := by by_contra hall; push Not at hall; exact hne (funext hall)
          rcases hex with ⟨i, hxi⟩
          have hai : a i = false := by
            cases h : a i; · rfl
            · have : i.val ∈ S1 := (hS1_mem i.val).mpr ⟨i.isLt, h⟩; rw [h1] at this; exact absurd this List.not_mem_nil
          refine ⟨i.val, (hS0_mem i.val).mpr ⟨i.isLt, hai⟩, ?_⟩
          rw [hget_in x i.val i.isLt]; rw [hai] at hxi; cases hx : x i <;> simp [hx] at hxi ⊢
        | false =>
          have hxa : x = a := by have := of_decide_eq_false hdec; simpa using this
          subst hxa; rw [List.any_eq_false]; intro k hk
          rcases (hS0_mem k).mp hk with ⟨hkn, hak⟩
          rw [hget_in x k hkn, hak]; decide
  | cons u1 r1 =>
    cases h0 : S0 with
    | nil =>
      -- All bits of a are true! So x ≠ a ↔ NOT(AND(S1)), size n!
      let res := andChainAux u1 (n + 2) r1
      have hres := andChainAux_props u1 (n + 2) r1
        (hS1_lt u1 (by rw [h1]; exact List.mem_cons_self))
        (fun k hk => hS1_lt k (by rw [h1]; exact List.mem_cons_of_mem u1 hk))
      let g_not : Gate := ⟨GateOp.not, [res.2]⟩
      let gs := res.1 ++ [g_not]
      have hsz : gs.length ≤ n := by
        dsimp only [gs]; rw [List.length_append, List.length_singleton, hres.1]
        rw [h0, h1] at hS_sum; simp at hS_sum; omega
      have hB : ReadsBack (n + 2) ⟨gs, 0⟩ := by
        refine append_gates_readsBack (n + 2) res.1 [g_not] hres.2.2.2.1 ?_
        intro j hj i hi; have hj0 : j = 0 := by simp at hj; omega
        subst hj0; simp only [List.getD_cons_zero, g_not, List.mem_singleton] at hi
        subst hi; have h1 : res.2 < _ := hres.2.1; have h2 : res.1.length = _ := hres.1; omega
      refine ⟨⟨gs, 0⟩, ?_, hB, hsz, ⟨n + 2 + res.1.length, by dsimp [Circuit.size, gs]; rw [List.length_append, List.length_singleton]; omega⟩, ?_⟩
      · intro g hg; dsimp only [gs] at hg; simp only [List.mem_append, List.mem_singleton] at hg
        rcases hg with hg | rfl
        · have := hres.2.2.1 g hg; exact ⟨by simp [this.1], by omega⟩
        · exact ⟨by simp [g_not], by simp [g_not]⟩
      · intro x
        change (runGates (res.1 ++ [g_not]) (List.ofFn x ++ [false, true])).getD (n + 2 + res.1.length) false = _
        rw [runGates_append]
        have hlen1 : (runGates res.1 (List.ofFn x ++ [false, true])).length = n + 2 + res.1.length := by
          rw [runGates_length, hlen_in x]
        have hnot : (runGates [g_not] (runGates res.1 (List.ofFn x ++ [false, true]))).getD (n + 2 + res.1.length) false =
            !((runGates res.1 (List.ofFn x ++ [false, true])).getD res.2 false) := by
          have hstep : runGates [g_not] (runGates res.1 (List.ofFn x ++ [false, true])) =
              runGates res.1 (List.ofFn x ++ [false, true]) ++ [!((runGates res.1 (List.ofFn x ++ [false, true])).getD res.2 false)] := by
            simp [runGates, g_not, GateOp.eval]
          rw [hstep, ← hlen1]; simp [List.getD_eq_getElem?_getD]
        rw [hnot, hres.2.2.2.2 _ (hlen_in x)]
        have hall : ((List.ofFn x ++ [false, true]).getD u1 false &&
            r1.all (fun k => (List.ofFn x ++ [false, true]).getD k false)) =
            S1.all (fun k => (List.ofFn x ++ [false, true]).getD k false) := by rw [h1]; rfl
        rw [hall]
        cases hdec : decide (x ≠ a) with
        | true =>
          have hne := of_decide_eq_true hdec
          have hfalse : S1.all (fun k => (List.ofFn x ++ [false, true]).getD k false) = false := by
            rw [List.all_eq_false]
            have hex : ∃ i : Fin n, x i ≠ a i := by by_contra hall'; push Not at hall'; exact hne (funext hall')
            rcases hex with ⟨i, hxi⟩
            have hai : a i = true := by
              cases h : a i
              · have : i.val ∈ S0 := (hS0_mem i.val).mpr ⟨i.isLt, h⟩; rw [h0] at this; exact absurd this List.not_mem_nil
              · rfl
            refine ⟨i.val, (hS1_mem i.val).mpr ⟨i.isLt, hai⟩, ?_⟩
            rw [hget_in x i.val i.isLt]; rw [hai] at hxi; exact hxi
          rw [hfalse]; rfl
        | false =>
          have hxa : x = a := by have := of_decide_eq_false hdec; simpa using this
          subst hxa
          have htrue : S1.all (fun k => (List.ofFn x ++ [false, true]).getD k false) = true := by
            rw [List.all_eq_true]; intro k hk
            rcases (hS1_mem k).mp hk with ⟨hkn, hak⟩
            rw [hget_in x k hkn, hak]
          rw [htrue]; rfl
    | cons u0 r0 =>
      -- Both nonempty: andChain(S1) + NOT + orChain(S0) + OR = n gates!
      let res1 := andChainAux u1 (n + 2) r1
      have hres1 := andChainAux_props u1 (n + 2) r1
        (hS1_lt u1 (by rw [h1]; exact List.mem_cons_self))
        (fun k hk => hS1_lt k (by rw [h1]; exact List.mem_cons_of_mem u1 hk))
      let g_not : Gate := ⟨GateOp.not, [res1.2]⟩
      let w_not : Nat := n + 2 + res1.1.length
      let res0 := orChainAux u0 (w_not + 1) r0
      have hres0 := orChainAux_props u0 (w_not + 1) r0
        (by have := hS0_lt u0 (by rw [h0]; exact List.mem_cons_self); omega)
        (fun k hk => by have := hS0_lt k (by rw [h0]; exact List.mem_cons_of_mem u0 hk); omega)
      let g_or : Gate := ⟨GateOp.or, [w_not, res0.2]⟩
      let gs := res1.1 ++ [g_not] ++ res0.1 ++ [g_or]
      let outW : Nat := n + 2 + res1.1.length + 1 + res0.1.length
      have hsz : gs.length ≤ n := by
        dsimp only [gs]; simp only [List.length_append, List.length_singleton]
        rw [hres1.1, hres0.1]; rw [h0, h1] at hS_sum; simp at hS_sum; omega
      have hB : ReadsBack (n + 2) ⟨gs, 0⟩ := by
        have hB1 : ∀ j < (res1.1 ++ [g_not]).length,
            ∀ i ∈ ((res1.1 ++ [g_not]).getD j ⟨GateOp.or, []⟩).inputs, i < n + 2 + j := by
          refine append_gates_readsBack (n + 2) res1.1 [g_not] hres1.2.2.2.1 ?_
          intro j hj i hi; have hj0 : j = 0 := by simp at hj; omega
          subst hj0; simp only [List.getD_cons_zero, g_not, List.mem_singleton] at hi
          subst hi; have h1 : res1.2 < _ := hres1.2.1; have h2 : res1.1.length = _ := hres1.1; omega
        have hB2 : ∀ j < (res1.1 ++ [g_not] ++ res0.1).length,
            ∀ i ∈ ((res1.1 ++ [g_not] ++ res0.1).getD j ⟨GateOp.or, []⟩).inputs, i < n + 2 + j := by
          refine append_gates_readsBack (n + 2) (res1.1 ++ [g_not]) res0.1 hB1 ?_
          intro j hj i hi; have := hres0.2.2.2.1 j hj i hi
          rw [List.length_append, List.length_singleton]; omega
        refine append_gates_readsBack (n + 2) (res1.1 ++ [g_not] ++ res0.1) [g_or] hB2 ?_
        intro j hj i hi; have hj0 : j = 0 := by simp at hj; omega
        subst hj0; simp only [List.getD_cons_zero, g_or, List.mem_cons, List.not_mem_nil, or_false] at hi
        simp only [List.length_append, List.length_singleton]
        rcases hi with rfl | rfl
        · dsimp only [w_not]; omega
        · have h1 : res0.2 < _ := hres0.2.1; have h2 : res0.1.length = _ := hres0.1; dsimp only [w_not] at *; omega
      refine ⟨⟨gs, 0⟩, ?_, hB, hsz, ⟨outW, by dsimp [Circuit.size, gs, outW]; simp only [List.length_append, List.length_singleton]; omega⟩, ?_⟩
      · intro g hg; dsimp only [gs] at hg; simp only [List.mem_append, List.mem_singleton] at hg
        rcases hg with ((hg | rfl) | hg) | rfl
        · have := hres1.2.2.1 g hg; exact ⟨by simp [this.1], by omega⟩
        · exact ⟨by simp [g_not], by simp [g_not]⟩
        · have := hres0.2.2.1 g hg; exact ⟨by simp [this.1], by omega⟩
        · exact ⟨by simp [g_or], by simp [g_or]⟩
      · intro x
        let x0 := List.ofFn x ++ [false, true]
        let w1 := runGates res1.1 x0
        let w2 := runGates [g_not] w1
        let w3 := runGates res0.1 w2
        have hw1_len : w1.length = n + 2 + res1.1.length := by dsimp only [w1]; rw [runGates_length, hlen_in x]
        have hw2_len : w2.length = w_not + 1 := by dsimp only [w2, w_not]; rw [runGates_length, hw1_len]; simp
        have hw3_len : w3.length = outW := by dsimp only [w3, outW, w_not]; rw [runGates_length, hw2_len]
        change (runGates gs x0).getD outW false = _
        dsimp only [gs]; rw [runGates_append, runGates_append, runGates_append]
        change (runGates [g_or] w3).getD outW false = _
        have hor_val : (runGates [g_or] w3).getD outW false = (w3.getD w_not false || w3.getD res0.2 false) := by
          dsimp only [runGates, g_or]
          simp only [List.foldl_cons, List.foldl_nil, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
          rw [← hw3_len]; simp [List.getD_eq_getElem?_getD]
        rw [hor_val]
        have hnot_val : w3.getD w_not false = !(w1.getD res1.2 false) := by
          dsimp only [w3]; rw [runGates_initial_getD res0.1 w2 w_not (by omega)]
          dsimp only [w2, runGates, g_not]
          simp only [List.foldl_cons, List.foldl_nil, GateOp.eval, List.map_cons, List.map_nil, List.headD_cons]
          have : w_not = w1.length := hw1_len.symm
          rw [this]; simp [List.getD_eq_getElem?_getD]
        have hres1_val : w1.getD res1.2 false = S1.all (fun k => x0.getD k false) := by
          dsimp only [w1]; rw [hres1.2.2.2.2 x0 (hlen_in x), h1]; rfl
        have hres0_val : w3.getD res0.2 false = S0.any (fun k => x0.getD k false) := by
          dsimp only [w3]; rw [hres0.2.2.2.2 w2 hw2_len]
          have hpre_x : ∀ k < n + 2, w2.getD k false = x0.getD k false := fun k hk => by
            dsimp only [w2, w1]
            rw [runGates_initial_getD [g_not] _ k (by change k < w1.length; omega), runGates_initial_getD res1.1 x0 k (by rw [hlen_in x]; omega)]
          have hany_eq : ∀ l : List Nat, (∀ k ∈ l, k < n + 2) →
              l.any (fun k => w2.getD k false) = l.any (fun k => x0.getD k false) := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons k ks ihk =>
              intro hl; simp only [List.any_cons, hpre_x k (hl k List.mem_cons_self),
                                   ihk (fun z hz => hl z (List.mem_cons_of_mem k hz))]
          rw [hpre_x u0 (hS0_lt u0 (by rw [h0]; exact List.mem_cons_self)),
              hany_eq r0 (fun k hk => hS0_lt k (by rw [h0]; exact List.mem_cons_of_mem u0 hk)), h0]; rfl
        rw [hnot_val, hres1_val, hres0_val]
        cases hdec : decide (x ≠ a) with
        | true =>
          have hne := of_decide_eq_true hdec
          have hex : ∃ i : Fin n, x i ≠ a i := by by_contra hall; push Not at hall; exact hne (funext hall)
          rcases hex with ⟨i, hxi⟩
          cases hai : a i with
          | false =>
            have ht0 : S0.any (fun k => x0.getD k false) = true := by
              rw [List.any_eq_true]; refine ⟨i.val, (hS0_mem i.val).mpr ⟨i.isLt, hai⟩, ?_⟩
              rw [hget_in x i.val i.isLt]; rw [hai] at hxi; cases hx : x i <;> simp [hx] at hxi ⊢
            rw [ht0]; simp
          | true =>
            have hf1 : S1.all (fun k => x0.getD k false) = false := by
              rw [List.all_eq_false]; refine ⟨i.val, (hS1_mem i.val).mpr ⟨i.isLt, hai⟩, ?_⟩
              rw [hget_in x i.val i.isLt]; rw [hai] at hxi; exact hxi
            rw [hf1]; simp
        | false =>
          have hxa : x = a := by have := of_decide_eq_false hdec; simpa using this
          subst hxa
          have hf0 : S0.any (fun k => x0.getD k false) = false := by
            rw [List.any_eq_false]; intro k hk
            rcases (hS0_mem k).mp hk with ⟨hkn, hak⟩
            rw [hget_in x k hkn, hak]; decide
          have ht1 : S1.all (fun k => x0.getD k false) = true := by
            rw [List.all_eq_true]; intro k hk
            rcases (hS1_mem k).mp hk with ⟨hkn, hak⟩
            rw [hget_in x k hkn, hak]
          rw [hf0, ht1]; rfl

-- =========================================================================
-- SECTION 5: Lower bound chain (gate elimination + xor2 size >= 4)
-- =========================================================================

-- 5A. Strip extra inputs from NOT gates (since GateOp.not.eval only uses headD false!)
private def stripNotGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

private lemma strip_not_circuit (n : Nat) (D : Circuit) (hF : FanInTwo D) (hB : ReadsBack n D) :
    ∃ D' : Circuit,
      FanInTwo D' ∧ ReadsBack n D' ∧ D'.size = D.size ∧
      (∀ g ∈ D'.gates, g.op = GateOp.not → g.inputs.length ≤ 1) ∧
      ∀ x : List Bool, x.length = n → ∀ w < n + D.size,
        (D'.wires x).getD w false = (D.wires x).getD w false := by
  let D' : Circuit := ⟨D.gates.map stripNotGate, D.output⟩
  have hsz : D'.size = D.size := List.length_map _
  have hF' : FanInTwo D' := by
    intro g hg; rcases List.mem_map.mp hg with ⟨g0, hg0, rfl⟩
    have h0 := hF g0 hg0
    dsimp only [stripNotGate]
    cases hop : g0.op
    · exact h0
    · exact h0
    · exact ⟨by simp, by simp⟩
    · rw [hop] at h0; simp at h0
    · rw [hop] at h0; simp at h0
  have hB' : ReadsBack n D' := by
    intro j hj i hi
    dsimp only [Circuit.size] at hj hsz
    rw [hsz] at hj
    have hget : gateAt D' j = stripNotGate (gateAt D j) := by
      dsimp only [gateAt, D']
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_eq_getElem hj]
      rfl
    rw [hget] at hi
    have hi0 : i ∈ (gateAt D j).inputs := by
      dsimp only [stripNotGate] at hi
      cases hop : (gateAt D j).op <;> rw [hop] at hi <;> dsimp only at hi
      · exact hi
      · exact hi
      · exact List.mem_of_mem_take hi
      · exact hi
      · exact hi
    exact hB j hj i hi0
  have hnot1 : ∀ g ∈ D'.gates, g.op = GateOp.not → g.inputs.length ≤ 1 := by
    intro g hg hnot; rcases List.mem_map.mp hg with ⟨g0, _, rfl⟩
    dsimp only [stripNotGate] at hnot ⊢
    cases hop : g0.op <;> simp [hop] at hnot ⊢
  refine ⟨D', hF', hB', hsz, hnot1, ?_⟩
  intro x hx w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases hwn : w < n
    · rw [wires_input_getD D' x w (by omega), wires_input_getD D x w (by omega)]
    · let j := w - n
      have hj : j < D.size := by omega
      have hj' : j < D'.size := by omega
      have hw_eq : w = n + j := by omega
      rw [hw_eq, wires_gate_getD D' n hB' x hx j hj', wires_gate_getD D n hB x hx j hj]
      have hget : gateAt D' j = stripNotGate (gateAt D j) := by
        dsimp only [gateAt, D']
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_map, List.getElem?_eq_getElem hj]
        rfl
      rw [hget]
      have hmap : ∀ l : List Nat, (∀ i ∈ l, i < n + j) →
          l.map (fun i => (D'.wires x).getD i false) = l.map (fun i => (D.wires x).getD i false) := by
        intro l hl; refine List.map_congr_left (fun i hi => ih i (by have := hl i hi; omega) (by have := hl i hi; omega))
      dsimp only [stripNotGate]
      cases hop : (gateAt D j).op
      · rw [hop]; congr 1; exact hmap _ (fun i hi => hB j hj i hi)
      · rw [hop]; congr 1; exact hmap _ (fun i hi => hB j hj i hi)
      · simp only [GateOp.eval]
        cases hin : (gateAt D j).inputs with
        | nil => simp
        | cons a rest =>
          have ha : a < n + j := hB j hj a (by rw [hin]; exact List.mem_cons_self)
          simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.headD_cons, ih a (by omega) (by omega)]
      · rw [hop]; congr 1; exact hmap _ (fun i hi => hB j hj i hi)
      · rw [hop]; congr 1; exact hmap _ (fun i hi => hB j hj i hi)

-- 5B. Fixing a single input `i_fix : Fin (w + 1)` to constant `c_val : Bool` eliminates >= 1 gate!
private lemma wires_ignore_unused_fan2 (D : Circuit) (n : Nat) (hB : ReadsBack n D)
    (k_ign : Nat) (hk_lt : k_ign < n) (hunused : ∀ j < D.size, k_ign ∉ (gateAt D j).inputs)
    (x y : List Bool) (hx : x.length = n) (hy : y.length = n)
    (heq : ∀ k < n, k ≠ k_ign → x.getD k false = y.getD k false) :
    ∀ w < n + D.size, w ≠ k_ign → (D.wires x).getD w false = (D.wires y).getD w false := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hne
    by_cases hwn : w < n
    · rw [wires_input_getD D x w (by omega), wires_input_getD D y w (by omega)]
      exact heq w hwn hne
    · let j := w - n
      have hj : j < D.size := by omega
      have hw_eq : w = n + j := by omega
      rw [hw_eq, wires_gate_getD D n hB x hx j hj, wires_gate_getD D n hB y hy j hj]
      congr 1
      refine List.map_congr_left (fun i hi => ?_)
      have hlt : i < n + j := hB j hj i hi
      have hne_i : i ≠ k_ign := fun h => hunused j hj (h ▸ hi)
      exact ih i (by omega) (by omega) hne_i

-- Fix input `i_fix : Fin (w + 1)` to `c_val` inside `D` (on `w + 3` inputs: `x ++ [false, true]`),
-- producing `D'` (on `w + 2` inputs: `x' ++ [false, true]`) with `D'.size + 1 ≤ D.size`!
private lemma shrink_const_circuit {w : Nat} (i_fix : Fin (w + 1)) (c_val : Bool)
    (D : Circuit) (hF : FanInTwo D) (hB : ReadsBack (w + 1 + 2) D)
    (hnot1 : ∀ g ∈ D.gates, g.op = GateOp.not → g.inputs.length ≤ 1)
    (hused : ∃ j < D.size, i_fix.val ∈ (gateAt D j).inputs) :
    ∃ (D' : Circuit) (mp : Nat → Nat),
      FanInTwo D' ∧ ReadsBack (w + 2) D' ∧ D'.size + 1 ≤ D.size ∧
      (∀ u < w + 1 + 2 + D.size, mp u < w + 2 + D'.size ∧
        ∀ x : Fin w → Bool,
          (D'.wires (List.ofFn x ++ [false, true])).getD (mp u) false =
          (D.wires (List.ofFn (i_fix.insertNth c_val x) ++ [false, true])).getD u false) := by
  let inOld : (Fin w → Bool) → List Bool := fun x => List.ofFn (i_fix.insertNth c_val x) ++ [false, true]
  let inNew : (Fin w → Bool) → List Bool := fun x => List.ofFn x ++ [false, true]
  have hinOld_len : ∀ x, (inOld x).length = w + 1 + 2 := fun _ => by simp [inOld]
  have hinNew_len : ∀ x, (inNew x).length = w + 2 := fun _ => by simp [inNew]
  have hbuild : ∀ (gs : List Gate),
      (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
      (∀ g ∈ gs, g.op = GateOp.not → g.inputs.length ≤ 1) →
      (∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < (w + 1 + 2) + j) →
      ∃ (gs' : List Gate) (mp : Nat → Sum Bool Nat),
        (∀ g ∈ gs', g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
        (∀ j < gs'.length, ∀ i ∈ (gs'.getD j ⟨GateOp.or, []⟩).inputs, i < (w + 2) + j) ∧
        gs'.length ≤ gs.length ∧
        ((∃ j < gs.length, i_fix.val ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs) → gs'.length + 1 ≤ gs.length) ∧
        mp i_fix.val = Sum.inl c_val ∧
        (∀ u < (w + 1 + 2) + gs.length, match mp u with
          | Sum.inl b => ∀ x : Fin w → Bool, (runGates gs (inOld x)).getD u false = b
          | Sum.inr u' => u' < (w + 2) + gs'.length ∧
              ∀ x : Fin w → Bool, (runGates gs' (inNew x)).getD u' false =
                (runGates gs (inOld x)).getD u false) := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil =>
      intro _ _ _
      let mp0 : Nat → Sum Bool Nat := fun u =>
        if u < i_fix.val then Sum.inr u
        else if u = i_fix.val then Sum.inl c_val
        else if u < w + 1 then Sum.inr (u - 1)
        else if u = w + 1 then Sum.inl false
        else Sum.inl true
      refine ⟨[], mp0, by simp, by simp, le_rfl, by simp, by simp [mp0], ?_⟩
      intro u hu
      have hu' : u < w + 3 := by simpa using hu
      dsimp only [mp0]
      split_ifs with h1 h2 h3 h4
      · refine ⟨by omega, fun x => ?_⟩
        dsimp only [runGates, inNew, inOld]; simp only [List.foldl_nil]
        simp only [List.getD_eq_getElem?_getD,
                   List.getElem?_append_left (by simp; omega : u < (List.ofFn x).length),
                   List.getElem?_append_left (by simp; omega : u < (List.ofFn (i_fix.insertNth c_val x)).length),
                   List.getElem?_ofFn, (by omega : u < w), (by omega : u < w + 1), ↓reduceDIte, Option.getD_some]
        have hlt_fin : (⟨u, by omega⟩ : Fin (w + 1)) < i_fix := h1
        have hsucc : i_fix.succAbove ⟨u, by omega⟩ = ⟨u, by omega⟩ := by
          unfold Fin.succAbove; rw [if_pos]; rfl; simpa [Fin.lt_def] using h1
        rw [← hsucc, Fin.insertNth_apply_succAbove]
      · intro x
        dsimp only [runGates, inOld]; simp only [List.foldl_nil]
        rw [h2]
        simp only [List.getD_eq_getElem?_getD,
                   List.getElem?_append_left (by rw [List.length_ofFn]; exact i_fix.isLt : i_fix.val < (List.ofFn (i_fix.insertNth c_val x)).length),
                   List.getElem?_ofFn, i_fix.isLt, ↓reduceDIte, Option.getD_some]
        have : (⟨i_fix.val, i_fix.isLt⟩ : Fin (w + 1)) = i_fix := Fin.ext rfl
        rw [this, Fin.insertNth_apply_same]
      · refine ⟨by omega, fun x => ?_⟩
        dsimp only [runGates, inNew, inOld]; simp only [List.foldl_nil]
        simp only [List.getD_eq_getElem?_getD,
                   List.getElem?_append_left (by simp; omega : u - 1 < (List.ofFn x).length),
                   List.getElem?_append_left (by simp; omega : u < (List.ofFn (i_fix.insertNth c_val x)).length),
                   List.getElem?_ofFn, (by omega : u - 1 < w), h3, ↓reduceDIte, Option.getD_some]
        have hsucc : i_fix.succAbove ⟨u - 1, by omega⟩ = ⟨u, h3⟩ := by
          unfold Fin.succAbove
          rw [if_neg]
          · ext; simp; omega
          · simp [Fin.lt_def]; omega
        rw [← hsucc, Fin.insertNth_apply_succAbove]
      · intro x
        dsimp only [runGates, inOld]; simp only [List.foldl_nil]
        subst h4
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp : (List.ofFn (i_fix.insertNth c_val x)).length ≤ w + 1)]
      · intro x
        have hu2 : u = w + 2 := by omega
        subst hu2
        dsimp only [runGates, inOld]; simp only [List.foldl_nil]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp : (List.ofFn (i_fix.insertNth c_val x)).length ≤ w + 2)]
    | append_singleton gs g ih =>
      intro hFg hN1g hBg
      have hF_pre : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
        fun g' hg' => hFg g' (List.mem_append_left _ hg')
      have hN1_pre : ∀ g' ∈ gs, g'.op = GateOp.not → g'.inputs.length ≤ 1 :=
        fun g' hg' => hN1g g' (List.mem_append_left _ hg')
      have hB_pre : ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < (w + 1 + 2) + j := by
        intro j hj i hi
        have h1 := hBg j (by simp; omega) i
        have hget : (gs ++ [g]).getD j ⟨GateOp.or, []⟩ = gs.getD j ⟨GateOp.or, []⟩ := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
        rw [hget] at h1; exact h1 hi
      rcases ih hF_pre hN1_pre hB_pre with ⟨gs', mp, hFg', hBg', hlen_le, hdrop, hmp_fix, hsem⟩
      have hFg_last := hFg g (List.mem_append_right _ List.mem_cons_self)
      have hN1_last := hN1g g (List.mem_append_right _ List.mem_cons_self)
      have hBg_last : ∀ i ∈ g.inputs, i < (w + 1 + 2) + gs.length := by
        intro i hi
        have h1 := hBg gs.length (by simp) i
        have hget : (gs ++ [g]).getD gs.length ⟨GateOp.or, []⟩ = g := by simp [List.getD_eq_getElem?_getD]
        rw [hget] at h1; exact h1 hi
      have hlast_val : ∀ x : Fin w → Bool,
          (runGates (gs ++ [g]) (inOld x)).getD ((w + 1 + 2) + gs.length) false =
          g.op.eval (g.inputs.map (fun i => (runGates gs (inOld x)).getD i false)) := by
        intro x
        have hlen_pre : (runGates gs (inOld x)).length = (w + 1 + 2) + gs.length := by
          rw [runGates_length, hinOld_len x]
        have hstep : runGates (gs ++ [g]) (inOld x) =
            runGates gs (inOld x) ++ [g.op.eval (g.inputs.map (fun i => (runGates gs (inOld x)).getD i false))] := by
          rw [runGates_append]; simp [runGates]
        rw [hstep, ← hlen_pre]; simp [List.getD_eq_getElem?_getD]
      have hpre_eq : ∀ u < (w + 1 + 2) + gs.length, ∀ x : Fin w → Bool,
          (runGates (gs ++ [g]) (inOld x)).getD u false = (runGates gs (inOld x)).getD u false := by
        intro u hu x
        have hlen_pre : (runGates gs (inOld x)).length = (w + 1 + 2) + gs.length := by
          rw [runGates_length, hinOld_len x]
        rw [runGates_append]; exact runGates_initial_getD [g] _ u (by omega)
      have hpre_eq' : ∀ (g' : Gate) (u' : Nat), u' < (w + 2) + gs'.length → ∀ x : Fin w → Bool,
          (runGates (gs' ++ [g']) (inNew x)).getD u' false = (runGates gs' (inNew x)).getD u' false := by
        intro g' u' hu' x
        have hlen_pre : (runGates gs' (inNew x)).length = (w + 2) + gs'.length := by
          rw [runGates_length, hinNew_len x]
        rw [runGates_append]; exact runGates_initial_getD [g'] _ u' (by omega)
      have h_used_split : (∃ j < (gs ++ [g]).length, i_fix.val ∈ ((gs ++ [g]).getD j ⟨GateOp.or, []⟩).inputs) →
          (∃ j < gs.length, i_fix.val ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs) ∨ i_fix.val ∈ g.inputs := by
        rintro ⟨j, hj, hmem⟩
        simp only [List.length_append, List.length_singleton] at hj
        by_cases hlt : j < gs.length
        · left
          have hget : (gs ++ [g]).getD j ⟨GateOp.or, []⟩ = gs.getD j ⟨GateOp.or, []⟩ := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          rw [hget] at hmem; exact ⟨j, hlt, hmem⟩
        · right
          have heq : j = gs.length := by omega
          subst heq
          have hget : (gs ++ [g]).getD gs.length ⟨GateOp.or, []⟩ = g := by simp [List.getD_eq_getElem?_getD]
          rw [hget] at hmem; exact hmem
      let isConst : Nat → Bool := fun i => match mp i with | Sum.inl _ => true | Sum.inr _ => false
      by_cases hhc : g.inputs.any isConst = true
      · -- At least one input of g is a constant -> ELIMINATE g!
        have hex_c : ∃ i0 ∈ g.inputs, ∃ b0, mp i0 = Sum.inl b0 := by
          rw [List.any_eq_true] at hhc
          rcases hhc with ⟨i0, hi0, hci0⟩
          dsimp only [isConst] at hci0
          cases hmi : mp i0 with
          | inl b0 => exact ⟨i0, hi0, b0, hmi⟩
          | inr _ => simp [hmi] at hci0
        -- Determine the exact replacement `rep : Sum Bool Nat`!
        have hrep_ex : ∃ rep : Sum Bool Nat,
            match rep with
            | Sum.inl b => ∀ x : Fin w → Bool, g.op.eval (g.inputs.map (fun i => (runGates gs (inOld x)).getD i false)) = b
            | Sum.inr u' => u' < (w + 2) + gs'.length ∧
                ∀ x : Fin w → Bool, (runGates gs' (inNew x)).getD u' false =
                  g.op.eval (g.inputs.map (fun i => (runGates gs (inOld x)).getD i false)) := by
          rcases hex_c with ⟨i0, hi0_in, b0, hi0_mp⟩
          have hop_cases := hFg_last.1
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop_cases
          have hlen2 := hFg_last.2
          rcases hop_cases with hop | hop | hop
          · -- g.op = .and
            rw [hop]
            cases hin : g.inputs with
            | nil => rw [hin] at hi0_in; exact absurd hi0_in List.not_mem_nil
            | cons a l1 =>
              cases l1 with
              | nil =>
                rw [hin] at hi0_in; simp only [List.mem_singleton] at hi0_in; rw [hi0_in] at hi0_mp
                have ha := hsem a (hBg_last a (by rw [hin]; exact List.mem_cons_self))
                rw [hi0_mp] at ha
                exact ⟨Sum.inl b0, fun x => by simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq, Bool.and_true, Bool.or_false]; exact ha x⟩
              | cons b l2 =>
                cases l2 with
                | nil =>
                  have ha_sem := hsem a (hBg_last a (by rw [hin]; exact List.mem_cons_self))
                  have hb_sem := hsem b (hBg_last b (by rw [hin]; exact List.mem_cons_of_mem a List.mem_cons_self))
                  cases hma : mp a with
                  | inl ba =>
                    rw [hma] at ha_sem
                    cases ba with
                    | false => exact ⟨Sum.inl false, fun x => by simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, ha_sem x, Bool.false_and]⟩
                    | true =>
                      cases hmb : mp b with
                      | inl bb => rw [hmb] at hb_sem; exact ⟨Sum.inl bb, fun x => by simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, ha_sem x, hb_sem x, Bool.true_and, Bool.and_true]⟩
                      | inr ub => rw [hmb] at hb_sem; exact ⟨Sum.inr ub, hb_sem.1, fun x => by simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, ha_sem x, Bool.true_and, Bool.and_true]; exact hb_sem.2 x⟩
                  | inr ua =>
                    rw [hma] at ha_sem
                    cases hmb : mp b with
                    | inl bb =>
                      rw [hmb] at hb_sem
                      cases bb with
                      | false => exact ⟨Sum.inl false, fun x => by simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, hb_sem x, Bool.and_false, Bool.false_and]⟩
                      | true => exact ⟨Sum.inr ua, ha_sem.1, fun x => by simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, hb_sem x, Bool.and_true]; exact ha_sem.2 x⟩
                    | inr ub =>
                      rw [hin] at hi0_in; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi0_in
                      rcases hi0_in with h0 | h0 <;> rw [h0] at hi0_mp
                      · rw [hma] at hi0_mp; cases hi0_mp
                      · rw [hmb] at hi0_mp; cases hi0_mp
                | cons c l3 => rw [hin] at hlen2; simp at hlen2
          · -- g.op = .or
            rw [hop]
            cases hin : g.inputs with
            | nil => rw [hin] at hi0_in; exact absurd hi0_in List.not_mem_nil
            | cons a l1 =>
              cases l1 with
              | nil =>
                rw [hin] at hi0_in; simp only [List.mem_singleton] at hi0_in; rw [hi0_in] at hi0_mp
                have ha := hsem a (hBg_last a (by rw [hin]; exact List.mem_cons_self))
                rw [hi0_mp] at ha
                exact ⟨Sum.inl b0, fun x => by simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq, Bool.and_true, Bool.or_false]; exact ha x⟩
              | cons b l2 =>
                cases l2 with
                | nil =>
                  have ha_sem := hsem a (hBg_last a (by rw [hin]; exact List.mem_cons_self))
                  have hb_sem := hsem b (hBg_last b (by rw [hin]; exact List.mem_cons_of_mem a List.mem_cons_self))
                  cases hma : mp a with
                  | inl ba =>
                    rw [hma] at ha_sem
                    cases ba with
                    | true => exact ⟨Sum.inl true, fun x => by simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, ha_sem x, Bool.true_or]⟩
                    | false =>
                      cases hmb : mp b with
                      | inl bb => rw [hmb] at hb_sem; exact ⟨Sum.inl bb, fun x => by simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, ha_sem x, hb_sem x, Bool.false_or, Bool.or_false]⟩
                      | inr ub => rw [hmb] at hb_sem; exact ⟨Sum.inr ub, hb_sem.1, fun x => by simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, ha_sem x, Bool.false_or, Bool.or_false]; exact hb_sem.2 x⟩
                  | inr ua =>
                    rw [hma] at ha_sem
                    cases hmb : mp b with
                    | inl bb =>
                      rw [hmb] at hb_sem
                      cases bb with
                      | true => exact ⟨Sum.inl true, fun x => by simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, hb_sem x, Bool.or_true, Bool.true_or]⟩
                      | false => exact ⟨Sum.inr ua, ha_sem.1, fun x => by simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, hb_sem x, Bool.or_false]; exact ha_sem.2 x⟩
                    | inr ub =>
                      rw [hin] at hi0_in; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi0_in
                      rcases hi0_in with h0 | h0 <;> rw [h0] at hi0_mp
                      · rw [hma] at hi0_mp; cases hi0_mp
                      · rw [hmb] at hi0_mp; cases hi0_mp
                | cons c l3 => rw [hin] at hlen2; simp at hlen2
          · -- g.op = .not (and g.inputs.length <= 1!)
            have hn1 := hN1_last hop
            rw [hop]
            cases hin : g.inputs with
            | nil => rw [hin] at hi0_in; exact absurd hi0_in List.not_mem_nil
            | cons a l1 =>
              cases l1 with
              | nil =>
                rw [hin] at hi0_in; simp only [List.mem_singleton] at hi0_in; rw [hi0_in] at hi0_mp
                have ha := hsem a (hBg_last a (by rw [hin]; exact List.mem_cons_self))
                rw [hi0_mp] at ha
                exact ⟨Sum.inl (!b0), fun x => by simp only [GateOp.eval, List.map_cons, List.map_nil, List.headD_cons, ha x]⟩
              | cons b l2 => rw [hin] at hn1; simp at hn1
        rcases hrep_ex with ⟨rep, hrep⟩
        let mp' : Nat → Sum Bool Nat := fun u => if u = (w + 1 + 2) + gs.length then rep else mp u
        refine ⟨gs', mp', hFg', hBg', by simp; omega, fun _ => by simp; omega, ?_, ?_⟩
        · dsimp only [mp']; rw [if_neg (by omega)]; exact hmp_fix
        · intro u hu; simp only [List.length_append, List.length_singleton] at hu
          by_cases hueq : u = (w + 1 + 2) + gs.length
          · subst hueq; dsimp only [mp']; rw [if_pos rfl]
            cases rep with
            | inl b => intro x; rw [hlast_val x]; exact hrep x
            | inr u' => exact ⟨hrep.1, fun x => by rw [hlast_val x]; exact hrep.2 x⟩
          · have hu_pre : u < (w + 1 + 2) + gs.length := by omega
            dsimp only [mp']; rw [if_neg hueq]
            have h1 := hsem u hu_pre
            cases hmu : mp u with
            | inl b => rw [hmu] at h1; intro x; rw [hpre_eq u hu_pre x]; exact h1 x
            | inr u' => rw [hmu] at h1; exact ⟨h1.1, fun x => by rw [hpre_eq u hu_pre x]; exact h1.2 x⟩
      · -- No input of g is a constant -> keep g with remapped inputs!
        have hall_inr : ∀ i ∈ g.inputs, ∃ u', mp i = Sum.inr u' ∧ u' < (w + 2) + gs'.length ∧
            ∀ x : Fin w → Bool, (runGates gs' (inNew x)).getD u' false = (runGates gs (inOld x)).getD i false := by
          intro i hi
          cases hmi : mp i with
          | inl b =>
            exfalso; apply hhc; rw [List.any_eq_true]
            exact ⟨i, hi, by simp [isConst, hmi]⟩
          | inr u' =>
            have h1 := hsem i (hBg_last i hi); rw [hmi] at h1
            exact ⟨u', rfl, h1.1, h1.2⟩
        have hfix_not_in : i_fix.val ∉ g.inputs := by
          intro hin; rcases hall_inr i_fix.val hin with ⟨u', hu', _⟩
          rw [hmp_fix] at hu'; cases hu'
        let remap : Nat → Nat := fun i => match mp i with | Sum.inl _ => 0 | Sum.inr u' => u'
        let g' : Gate := ⟨g.op, g.inputs.map remap⟩
        let mp' : Nat → Sum Bool Nat := fun u =>
          if u = (w + 1 + 2) + gs.length then Sum.inr ((w + 2) + gs'.length) else mp u
        refine ⟨gs' ++ [g'], mp', ?_, ?_, by simp; omega, ?_, ?_, ?_⟩
        · intro g1 hg1; simp only [List.mem_append, List.mem_singleton] at hg1
          rcases hg1 with hg1 | rfl
          · exact hFg' g1 hg1
          · exact ⟨hFg_last.1, by simp [g', hFg_last.2]⟩
        · intro j hj i hi; simp only [List.length_append, List.length_singleton] at hj
          by_cases hlt : j < gs'.length
          · have hget : (gs' ++ [g']).getD j ⟨GateOp.or, []⟩ = gs'.getD j ⟨GateOp.or, []⟩ := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
            rw [hget] at hi; exact hBg' j hlt i hi
          · have heq : j = gs'.length := by omega
            subst heq
            have hget : (gs' ++ [g']).getD gs'.length ⟨GateOp.or, []⟩ = g' := by simp [List.getD_eq_getElem?_getD]
            rw [hget] at hi
            rcases List.mem_map.mp hi with ⟨i0, hi0_in, rfl⟩
            rcases hall_inr i0 hi0_in with ⟨u', hu', hu'_lt, _⟩
            dsimp only [remap]; rw [hu']; exact hu'_lt
        · intro hused'
          rcases h_used_split hused' with hpre | hin
          · have := hdrop hpre; simp; omega
          · exact absurd hin hfix_not_in
        · dsimp only [mp']; rw [if_neg (by omega)]; exact hmp_fix
        · intro u hu; simp only [List.length_append, List.length_singleton] at hu
          by_cases hueq : u = (w + 1 + 2) + gs.length
          · subst hueq; dsimp only [mp']; rw [if_pos rfl]
            refine ⟨by simp, fun x => ?_⟩
            rw [hlast_val x]
            have hlen_pre' : (runGates gs' (inNew x)).length = (w + 2) + gs'.length := by
              rw [runGates_length, hinNew_len x]
            have hstep : runGates (gs' ++ [g']) (inNew x) =
                runGates gs' (inNew x) ++ [g'.op.eval (g'.inputs.map (fun i => (runGates gs' (inNew x)).getD i false))] := by
              rw [runGates_append]; simp [runGates]
            rw [hstep, ← hlen_pre']
            simp only [List.getD_eq_getElem?_getD, List.getElem?_concat_length, Option.getD_some]
            dsimp only [g']; congr 1
            rw [List.map_map]
            refine List.map_congr_left (fun i hi => ?_)
            rcases hall_inr i hi with ⟨u', hu', _, heq⟩
            dsimp only [Function.comp, remap]; rw [hu']; exact heq x
          · have hu_pre : u < (w + 1 + 2) + gs.length := by omega
            dsimp only [mp']; rw [if_neg hueq]
            have h1 := hsem u hu_pre
            cases hmu : mp u with
            | inl b => rw [hmu] at h1; intro x; rw [hpre_eq u hu_pre x]; exact h1 x
            | inr u' =>
              rw [hmu] at h1
              refine ⟨by simp; omega, fun x => ?_⟩
              rw [hpre_eq' g' u' h1.1 x, hpre_eq u hu_pre x]; exact h1.2 x
  rcases hbuild D.gates hF hnot1 hB with ⟨gs', mp, hFg', hBg', _, hdrop, _, hsem⟩
  let D' : Circuit := ⟨gs', 0⟩
  let mpNat : Nat → Nat := fun u => match mp u with
    | Sum.inl false => w
    | Sum.inl true => w + 1
    | Sum.inr u' => u'
  refine ⟨D', mpNat, hFg', hBg', hdrop hused, ?_⟩
  intro u hu
  have h1 := hsem u hu
  dsimp only [mpNat]
  cases hmu : mp u with
  | inl b =>
    rw [hmu] at h1
    cases b with
    | false =>
      refine ⟨by dsimp [D', Circuit.size]; omega, fun x => ?_⟩
      change (runGates gs' (inNew x)).getD w false = (runGates D.gates (inOld x)).getD u false
      rw [runGates_initial_getD gs' (inNew x) w (by rw [hinNew_len x]; omega), h1 x]
      simp [inNew, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp : (List.ofFn x).length ≤ w)]
    | true =>
      refine ⟨by dsimp [D', Circuit.size]; omega, fun x => ?_⟩
      change (runGates gs' (inNew x)).getD (w + 1) false = (runGates D.gates (inOld x)).getD u false
      rw [runGates_initial_getD gs' (inNew x) (w + 1) (by rw [hinNew_len x]; omega), h1 x]
      simp [inNew, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp : (List.ofFn x).length ≤ w + 1)]
  | inr u' =>
    rw [hmu] at h1
    exact ⟨h1.1, h1.2⟩

-- 5C. XOR on 2 variables requires >= 4 FanInTwo gates (fast 4-bit truth-table check via decide!)
private def mask2 (f : (Fin 2 → Bool) → Bool) : Nat :=
  (if f ![false, false] then 1 else 0) +
  (if f ![false, true] then 2 else 0) +
  (if f ![true, false] then 4 else 0) +
  (if f ![true, true] then 8 else 0)

private def oneStepMask (S : List Nat) : List Nat :=
  ((0 :: 15 :: S) ++ S.map (fun a => 15 - a) ++
   S.flatMap (fun a => S.map (fun b => a &&& b)) ++
   S.flatMap (fun a => S.map (fun b => a ||| b))).eraseDups

private lemma xor2_not_in_3_steps :
    let S0 := [12, 10, 0, 15]
    (oneStepMask S0).all (fun t0 =>
      (oneStepMask (t0 :: S0)).all (fun t1 =>
        !(oneStepMask (t1 :: t0 :: S0)).contains 6)) = true := by
  decide

private def mask2Bits (b0 b1 b2 b3 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)

private lemma mask2_and (f g : (Fin 2 → Bool) → Bool) :
    mask2 (fun x => f x && g x) = mask2 f &&& mask2 g := by
  have haux : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Bool,
      mask2Bits (a0 && b0) (a1 && b1) (a2 && b2) (a3 && b3) =
      mask2Bits a0 a1 a2 a3 &&& mask2Bits b0 b1 b2 b3 := by decide
  exact haux _ _ _ _ _ _ _ _

private lemma mask2_or (f g : (Fin 2 → Bool) → Bool) :
    mask2 (fun x => f x || g x) = mask2 f ||| mask2 g := by
  have haux : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Bool,
      mask2Bits (a0 || b0) (a1 || b1) (a2 || b2) (a3 || b3) =
      mask2Bits a0 a1 a2 a3 ||| mask2Bits b0 b1 b2 b3 := by decide
  exact haux _ _ _ _ _ _ _ _

private lemma mask2_not (f : (Fin 2 → Bool) → Bool) :
    mask2 (fun x => !(f x)) = 15 - mask2 f := by
  have haux : ∀ a0 a1 a2 a3 : Bool,
      mask2Bits (!a0) (!a1) (!a2) (!a3) = 15 - mask2Bits a0 a1 a2 a3 := by decide
  exact haux _ _ _ _

private lemma mem_oneStepMask_of_gate (S : List Nat) (g : Gate)
    (hF : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (eval : Nat → (Fin 2 → Bool) → Bool)
    (hS : ∀ i ∈ g.inputs, mask2 (eval i) ∈ S) :
    mask2 (fun x => g.op.eval (g.inputs.map (fun i => eval i x))) ∈ oneStepMask S := by
  rw [oneStepMask, List.mem_eraseDups]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
  rcases hF.1 with hop | hop | hop
  · rw [hop]
    cases hin : g.inputs with
    | nil =>
      simp only [hin, List.map_nil]
      have : mask2 (fun _ => GateOp.and.eval []) = 15 := rfl
      rw [this]; simp
    | cons a l1 =>
      cases l1 with
      | nil =>
        have ha : mask2 (eval a) ∈ S := hS a (by rw [hin]; exact List.mem_cons_self)
        have : (fun x => GateOp.and.eval [eval a x]) = eval a := by funext x; simp [GateOp.eval]
        simp only [hin, List.map_cons, List.map_nil]; rw [this]; simp [ha]
      | cons b l2 =>
        cases l2 with
        | nil =>
          have ha : mask2 (eval a) ∈ S := hS a (by rw [hin]; exact List.mem_cons_self)
          have hb : mask2 (eval b) ∈ S := hS b (by rw [hin]; exact List.mem_cons_of_mem a List.mem_cons_self)
          have : (fun x => GateOp.and.eval [eval a x, eval b x]) = (fun x => eval a x && eval b x) := by
            funext x; simp [GateOp.eval]
          simp only [hin, List.map_cons, List.map_nil]; rw [this, mask2_and]
          simp only [List.mem_append, List.mem_flatMap, List.mem_map]
          left; right; exact ⟨mask2 (eval a), ha, mask2 (eval b), hb, rfl⟩
        | cons c l3 => rw [hin] at hF; simp at hF
  · rw [hop]
    cases hin : g.inputs with
    | nil =>
      simp only [hin, List.map_nil]
      have : mask2 (fun _ => GateOp.or.eval []) = 0 := rfl
      rw [this]; simp
    | cons a l1 =>
      cases l1 with
      | nil =>
        have ha : mask2 (eval a) ∈ S := hS a (by rw [hin]; exact List.mem_cons_self)
        have : (fun x => GateOp.or.eval [eval a x]) = eval a := by funext x; simp [GateOp.eval]
        simp only [hin, List.map_cons, List.map_nil]; rw [this]; simp [ha]
      | cons b l2 =>
        cases l2 with
        | nil =>
          have ha : mask2 (eval a) ∈ S := hS a (by rw [hin]; exact List.mem_cons_self)
          have hb : mask2 (eval b) ∈ S := hS b (by rw [hin]; exact List.mem_cons_of_mem a List.mem_cons_self)
          have : (fun x => GateOp.or.eval [eval a x, eval b x]) = (fun x => eval a x || eval b x) := by
            funext x; simp [GateOp.eval]
          simp only [hin, List.map_cons, List.map_nil]; rw [this, mask2_or]
          simp only [List.mem_append, List.mem_flatMap, List.mem_map]
          right; exact ⟨mask2 (eval a), ha, mask2 (eval b), hb, rfl⟩
        | cons c l3 => rw [hin] at hF; simp at hF
  · rw [hop]
    cases hin : g.inputs with
    | nil =>
      simp only [hin, List.map_nil]
      have : mask2 (fun _ => GateOp.not.eval []) = 15 := rfl
      rw [this]; simp
    | cons a l1 =>
      have ha : mask2 (eval a) ∈ S := hS a (by rw [hin]; exact List.mem_cons_self)
      have : (fun x => GateOp.not.eval (eval a x :: l1.map (fun i => eval i x))) = (fun x => !(eval a x)) := by
        funext x; simp [GateOp.eval]
      simp only [hin, List.map_cons]; rw [this, mask2_not]
      simp only [List.mem_append, List.mem_map]
      left; left; right; exact ⟨mask2 (eval a), ha, rfl⟩

private lemma xor2_size_ge_4 (D : Circuit) (hF : FanInTwo D) (hB : ReadsBack 4 D)
    (out : Fin (4 + D.size))
    (hout : ∀ x : Fin 2 → Bool, (D.wires (List.ofFn x ++ [false, true])).getD out.val false = Bool.xor (x 0) (x 1)) :
    4 ≤ D.size := by
  by_contra hlt
  have hle3 : D.size ≤ 3 := by omega
  let ev : Nat → (Fin 2 → Bool) → Bool := fun w x => (D.wires (List.ofFn x ++ [false, true])).getD w false
  have hlen4 : ∀ x : Fin 2 → Bool, (List.ofFn x ++ [false, true]).length = 4 := fun _ => by simp
  have hin_mask : ∀ w < 4, mask2 (ev w) ∈ ([12, 10, 0, 15] : List Nat) := by
    intro w hw
    have hev_in : ∀ x : Fin 2 → Bool, ev w x = (List.ofFn x ++ [false, true]).getD w false :=
      fun x => wires_input_getD D _ w (by rw [hlen4 x]; exact hw)
    have : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · have : mask2 (ev 0) = 12 := by simp [mask2, hev_in, List.ofFn_succ, List.getD_eq_getElem?_getD]
      rw [this]; simp
    · have : mask2 (ev 1) = 10 := by simp [mask2, hev_in, List.ofFn_succ, List.getD_eq_getElem?_getD]
      rw [this]; simp
    · have : mask2 (ev 2) = 0 := by simp [mask2, hev_in, List.ofFn_succ, List.getD_eq_getElem?_getD]
      rw [this]; simp
    · have : mask2 (ev 3) = 15 := by simp [mask2, hev_in, List.ofFn_succ, List.getD_eq_getElem?_getD]
      rw [this]; simp
  have hgate_step : ∀ (j : Nat) (hj : j < D.size) (S : List Nat),
      (∀ w < 4 + j, mask2 (ev w) ∈ S) → mask2 (ev (4 + j)) ∈ oneStepMask S := by
    intro j hj S hS
    have hfun : ev (4 + j) = (fun x => (gateAt D j).op.eval ((gateAt D j).inputs.map (fun i => ev i x))) := by
      funext x; exact wires_gate_getD D 4 hB _ (hlen4 x) j hj
    rw [hfun]
    have hg_mem : gateAt D j ∈ D.gates := by
      have : gateAt D j = D.gates[j] := by simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      rw [this]; exact List.getElem_mem hj
    exact mem_oneStepMask_of_gate S (gateAt D j) (hF _ hg_mem) ev (fun i hi => hS i (hB j hj i hi))
  have hmem_self : ∀ (S : List Nat) (x : Nat), x ∈ S → x ∈ oneStepMask S := by
    intro S x hx; rw [oneStepMask, List.mem_eraseDups]; simp [hx]
  have hout_6 : mask2 (ev out.val) = 6 := by
    have : ev out.val = (fun x => Bool.xor (x 0) (x 1)) := funext hout
    rw [this]; rfl
  -- Pad missing gates (if D.size < 3) with 0 ∈ oneStepMask!
  have h0_mem : ∀ S : List Nat, 0 ∈ oneStepMask S := by
    intro S; rw [oneStepMask, List.mem_eraseDups]; simp
  let t0 : Nat := if h0 : 0 < D.size then mask2 (ev 4) else 0
  let t1 : Nat := if h1 : 1 < D.size then mask2 (ev 5) else 0
  have ht0 : t0 ∈ oneStepMask [12, 10, 0, 15] := by
    dsimp only [t0]; split_ifs with h0
    · exact hgate_step 0 h0 [12, 10, 0, 15] hin_mask
    · exact h0_mem _
  have ht1 : t1 ∈ oneStepMask (t0 :: [12, 10, 0, 15]) := by
    dsimp only [t1]; split_ifs with h1
    · refine hgate_step 1 h1 (t0 :: [12, 10, 0, 15]) (fun w hw => ?_)
      by_cases hw4 : w < 4
      · exact List.mem_cons_of_mem t0 (hin_mask w hw4)
      · have hw_eq : w = 4 := by omega
        subst hw_eq
        have h0 : 0 < D.size := by omega
        simp [t0, h0]
    · exact h0_mem _
  have hout_in : mask2 (ev out.val) ∈ oneStepMask (t1 :: t0 :: [12, 10, 0, 15]) := by
    have hout_lt : out.val < 4 + D.size := out.isLt
    by_cases hw4 : out.val < 4
    · exact hmem_self _ _ (List.mem_cons_of_mem t1 (List.mem_cons_of_mem t0 (hin_mask out.val hw4)))
    · by_cases hw5 : out.val = 4
      · rw [hw5]; have h0 : 0 < D.size := by omega
        have : mask2 (ev 4) = t0 := by simp [t0, h0]
        rw [this]; exact hmem_self _ _ (List.mem_cons_of_mem t1 List.mem_cons_self)
      · by_cases hw6 : out.val = 5
        · rw [hw6]; have h1 : 1 < D.size := by omega
          have : mask2 (ev 5) = t1 := by simp [t1, h1]
          rw [this]; exact hmem_self _ _ List.mem_cons_self
        · have hw7 : out.val = 6 := by omega
          have h2 : 2 < D.size := by omega
          rw [hw7]
          refine hgate_step 2 h2 (t1 :: t0 :: [12, 10, 0, 15]) (fun w hw => ?_)
          by_cases h4 : w < 4
          · exact List.mem_cons_of_mem t1 (List.mem_cons_of_mem t0 (hin_mask w h4))
          · by_cases h5 : w = 4
            · rw [h5]; have h0 : 0 < D.size := by omega
              have : mask2 (ev 4) = t0 := by simp [t0, h0]
              rw [this]; exact List.mem_cons_of_mem t1 List.mem_cons_self
            · have h6 : w = 5 := by omega
              rw [h6]; have h1 : 1 < D.size := by omega
              have : mask2 (ev 5) = t1 := by simp [t1, h1]
              rw [this]; exact List.mem_cons_self
  rw [hout_6] at hout_in
  have hdec := xor2_not_in_3_steps
  rw [List.all_eq_true] at hdec
  have h1 := hdec t0 ht0
  rw [List.all_eq_true] at h1
  have h2 := h1 t1 ht1
  have hcont : (oneStepMask (t1 :: t0 :: [12, 10, 0, 15])).contains 6 = true :=
    List.contains_iff_mem.mpr hout_in
  simp [hcont] at h2
  exact h2 hout_in

-- 5D. The single-table alternating family f_t (size <= n - 2) and g_t (size >= n + 2)!
private def hiVal {n : Nat} (x : Fin n → Bool) : Nat :=
  ∑ i : Fin (n - 2), if x ⟨i.val + 2, by omega⟩ then 2 ^ i.val else 0

private lemma hiVal_lt {n : Nat} (x : Fin n → Bool) : hiVal x < 2 ^ (n - 2) := by
  dsimp only [hiVal]
  have hgen : ∀ (d : Nat) (b : Fin d → Bool), (∑ i : Fin d, if b i then 2 ^ i.val else 0) < 2 ^ d := by
    intro d; induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro b; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      have h1 := ih (fun i => b i.castSucc)
      have h2 : (if b (Fin.last d) then 2 ^ d else 0) ≤ 2 ^ d := by split_ifs <;> omega
      have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      omega
  exact hgen (n - 2) (fun i => x ⟨i.val + 2, by omega⟩)

private def fChain (n t : Nat) (x : Fin n → Bool) : Bool :=
  decide (t ≤ hiVal x)

private def gChain (n : Nat) (hn : 2 ≤ n) (t : Nat) (x : Fin n → Bool) : Bool :=
  decide (t + 1 ≤ hiVal x) || (decide (hiVal x = t) && Bool.xor (x ⟨0, by omega⟩) (x ⟨1, by omega⟩))

private lemma fChain_circuit (n : Nat) (hn : 2 ≤ n) (t : Nat) :
    ∃ D : Circuit, FanInTwo D ∧ ReadsBack (n + 2) D ∧ D.size ≤ n - 2 ∧
      ∃ out : Fin (n + 2 + D.size), ∀ x : Fin n → Bool,
        (D.wires (List.ofFn x ++ [false, true])).getD out.val false = fChain n t x := by
  -- Prove by induction on d = n - 2 that `fun x : Fin n → Bool => decide (t ≤ ∑ i : Fin d, if x ⟨i.val + 2, _⟩ then 2^i.val else 0)` has size <= d!
  have hgen : ∀ (d : Nat) (hd : d + 2 ≤ n) (t : Nat),
      ∃ D : Circuit, FanInTwo D ∧ ReadsBack (n + 2) D ∧ D.size ≤ d ∧
        ∃ out : Fin (n + 2 + D.size), ∀ x : Fin n → Bool,
          (D.wires (List.ofFn x ++ [false, true])).getD out.val false =
          decide (t ≤ ∑ i : Fin d, if x ⟨i.val + 2, by omega⟩ then 2 ^ i.val else 0) := by
    intro d
    induction d with
    | zero =>
      intro _ t
      by_cases ht0 : t = 0
      · subst ht0
        refine ⟨⟨[], 0⟩, by simp [FanInTwo], by simp [ReadsBack, Circuit.size], Nat.zero_le _, ⟨n + 1, by simp [Circuit.size]⟩, ?_⟩
        intro x; simp [Circuit.wires, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp : (List.ofFn x).length ≤ n + 1)]
      · refine ⟨⟨[], 0⟩, by simp [FanInTwo], by simp [ReadsBack, Circuit.size], Nat.zero_le _, ⟨n, by simp [Circuit.size]⟩, ?_⟩
        intro x
        have hlt : ¬ (t ≤ 0) := by omega
        simp [Circuit.wires, hlt, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp : (List.ofFn x).length ≤ n)]
    | succ d ih =>
      intro hd t
      have hlen_in : ∀ x : Fin n → Bool, (List.ofFn x ++ [false, true]).length = n + 2 := fun _ => by simp
      have hget_top : ∀ x : Fin n → Bool, (List.ofFn x ++ [false, true]).getD (d + 2) false = x ⟨d + 2, by omega⟩ := by
        intro x
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega : d + 2 < (List.ofFn x).length), (by omega : d + 2 < n)]
      have hlow_lt : ∀ x : Fin n → Bool,
          (∑ i : Fin d, if x ⟨i.val + 2, by omega⟩ then 2 ^ i.val else 0) < 2 ^ d := by
        intro x
        have haux : ∀ (k : Nat) (b : Fin k → Bool), (∑ i : Fin k, if b i then 2 ^ i.val else 0) < 2 ^ k := by
          intro k; induction k with
          | zero => intro _; simp
          | succ k ihk =>
            intro b; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
            have h1 := ihk (fun i => b i.castSucc)
            have h2 : (if b (Fin.last k) then 2 ^ k else 0) ≤ 2 ^ k := by split_ifs <;> omega
            have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
            omega
        exact haux d (fun i => x ⟨i.val + 2, by omega⟩)
      by_cases ht_ge : 2 ^ d ≤ t
      · -- t >= 2^d: need top bit true AND low >= t - 2^d!
        rcases ih (by omega) (t - 2 ^ d) with ⟨D0, hF0, hB0, hsz0, out0, hout0⟩
        let g_and : Gate := ⟨GateOp.and, [d + 2, out0.val]⟩
        let D : Circuit := ⟨D0.gates ++ [g_and], 0⟩
        have hsz : D.size ≤ d + 1 := by dsimp [D, Circuit.size]; dsimp [Circuit.size] at hsz0; rw [List.length_append, List.length_singleton]; omega
        have hF : FanInTwo D := by
          intro g hg; dsimp only [D] at hg; simp only [List.mem_append, List.mem_singleton] at hg
          rcases hg with hg | rfl
          · exact hF0 g hg
          · exact ⟨by simp [g_and], by simp [g_and]⟩
        have hB : ReadsBack (n + 2) D := by
          refine append_gates_readsBack (n + 2) D0.gates [g_and] hB0 ?_
          intro j hj i hi; have hj0 : j = 0 := by simp at hj; omega
          subst hj0; simp only [List.getD_cons_zero, g_and, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · omega
          · have := out0.isLt; dsimp [Circuit.size] at this ⊢; omega
        refine ⟨D, hF, hB, hsz, ⟨n + 2 + D0.size, by dsimp [D, Circuit.size]; rw [List.length_append, List.length_singleton]; omega⟩, ?_⟩
        intro x
        change (runGates (D0.gates ++ [g_and]) (List.ofFn x ++ [false, true])).getD (n + 2 + D0.size) false = _
        rw [runGates_append]
        have hlen0 : (runGates D0.gates (List.ofFn x ++ [false, true])).length = n + 2 + D0.size := by
          rw [runGates_length, hlen_in x]; rfl
        have hand : (runGates [g_and] (runGates D0.gates (List.ofFn x ++ [false, true]))).getD (n + 2 + D0.size) false =
            ((runGates D0.gates (List.ofFn x ++ [false, true])).getD (d + 2) false &&
             (runGates D0.gates (List.ofFn x ++ [false, true])).getD out0.val false) := by
          have hstep : runGates [g_and] (runGates D0.gates (List.ofFn x ++ [false, true])) =
              runGates D0.gates (List.ofFn x ++ [false, true]) ++
              [((runGates D0.gates (List.ofFn x ++ [false, true])).getD (d + 2) false &&
                (runGates D0.gates (List.ofFn x ++ [false, true])).getD out0.val false)] := by
            simp [runGates, g_and, GateOp.eval]
          rw [hstep]
          have hget : ∀ (L : List Bool) (v : Bool) (idx : Nat), idx = L.length → (L ++ [v]).getD idx false = v :=
            fun L v idx h => by subst h; simp [List.getD_eq_getElem?_getD]
          exact hget _ _ _ hlen0.symm
        rw [hand, runGates_initial_getD D0.gates _ (d + 2) (by rw [hlen_in x]; omega), hget_top x]
        change (x ⟨d + 2, by omega⟩ && (D0.wires (List.ofFn x ++ [false, true])).getD out0.val false) = _
        rw [hout0 x, Fin.sum_univ_castSucc]
        have hlt := hlow_lt x
        cases htop : x ⟨d + 2, by omega⟩ <;> simp [htop, decide_eq_decide] <;> omega
      · -- t < 2^d: top bit true OR low >= t!
        rcases ih (by omega) t with ⟨D0, hF0, hB0, hsz0, out0, hout0⟩
        let g_or : Gate := ⟨GateOp.or, [d + 2, out0.val]⟩
        let D : Circuit := ⟨D0.gates ++ [g_or], 0⟩
        have hsz : D.size ≤ d + 1 := by dsimp [D, Circuit.size]; dsimp [Circuit.size] at hsz0; rw [List.length_append, List.length_singleton]; omega
        have hF : FanInTwo D := by
          intro g hg; dsimp only [D] at hg; simp only [List.mem_append, List.mem_singleton] at hg
          rcases hg with hg | rfl
          · exact hF0 g hg
          · exact ⟨by simp [g_or], by simp [g_or]⟩
        have hB : ReadsBack (n + 2) D := by
          refine append_gates_readsBack (n + 2) D0.gates [g_or] hB0 ?_
          intro j hj i hi; have hj0 : j = 0 := by simp at hj; omega
          subst hj0; simp only [List.getD_cons_zero, g_or, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · omega
          · have := out0.isLt; dsimp [Circuit.size] at this ⊢; omega
        refine ⟨D, hF, hB, hsz, ⟨n + 2 + D0.size, by dsimp [D, Circuit.size]; rw [List.length_append, List.length_singleton]; omega⟩, ?_⟩
        intro x
        change (runGates (D0.gates ++ [g_or]) (List.ofFn x ++ [false, true])).getD (n + 2 + D0.size) false = _
        rw [runGates_append]
        have hlen0 : (runGates D0.gates (List.ofFn x ++ [false, true])).length = n + 2 + D0.size := by
          rw [runGates_length, hlen_in x]; rfl
        have hor : (runGates [g_or] (runGates D0.gates (List.ofFn x ++ [false, true]))).getD (n + 2 + D0.size) false =
            ((runGates D0.gates (List.ofFn x ++ [false, true])).getD (d + 2) false ||
             (runGates D0.gates (List.ofFn x ++ [false, true])).getD out0.val false) := by
          have hstep : runGates [g_or] (runGates D0.gates (List.ofFn x ++ [false, true])) =
              runGates D0.gates (List.ofFn x ++ [false, true]) ++
              [((runGates D0.gates (List.ofFn x ++ [false, true])).getD (d + 2) false ||
                (runGates D0.gates (List.ofFn x ++ [false, true])).getD out0.val false)] := by
            simp [runGates, g_or, GateOp.eval]
          rw [hstep]
          have hget : ∀ (L : List Bool) (v : Bool) (idx : Nat), idx = L.length → (L ++ [v]).getD idx false = v :=
            fun L v idx h => by subst h; simp [List.getD_eq_getElem?_getD]
          exact hget _ _ _ hlen0.symm
        rw [hor, runGates_initial_getD D0.gates _ (d + 2) (by rw [hlen_in x]; omega), hget_top x]
        change (x ⟨d + 2, by omega⟩ || (D0.wires (List.ofFn x ++ [false, true])).getD out0.val false) = _
        rw [hout0 x, Fin.sum_univ_castSucc]
        cases htop : x ⟨d + 2, by omega⟩ <;> simp [htop, decide_eq_decide] <;> omega
  exact hgen (n - 2) (by omega) t

-- Helper: build a vector `x : Fin (d + 2) → Bool` with `hiVal x = t` and `x 0 = b0, x 1 = b1`!
private def mkVec (d t : Nat) (b0 b1 : Bool) : Fin (d + 2) → Bool :=
  fun i => if i.val = 0 then b0 else if i.val = 1 then b1 else t.testBit (i.val - 2)

private lemma hiVal_mkVec (d t : Nat) (ht : t < 2 ^ d) (b0 b1 : Bool) :
    hiVal (mkVec d t b0 b1) = t := by
  dsimp only [hiVal, mkVec]
  have hgen : ∀ (k : Nat) (m : Nat), m < 2 ^ k →
      (∑ i : Fin k, if m.testBit i.val then 2 ^ i.val else 0) = m := by
    intro k; induction k with
    | zero => intro m hm; simp at hm ⊢; omega
    | succ k ih =>
      intro m hm
      rw [Fin.sum_univ_succ]
      have hdiv : m / 2 < 2 ^ k := by rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [pow_succ'] at hm; omega
      have hrest : (∑ i : Fin k, if m.testBit i.succ.val then 2 ^ i.succ.val else 0) = 2 * (m / 2) := by
        have h1 : ∀ i : Fin k, (if m.testBit i.succ.val then 2 ^ i.succ.val else 0) =
            2 * (if (m / 2).testBit i.val then 2 ^ i.val else 0) := by
          intro i; simp only [Fin.val_succ, Nat.testBit_succ, pow_succ']; split_ifs <;> ring
        simp_rw [h1, ← Finset.mul_sum, ih (m / 2) hdiv]
      rw [hrest]; simp only [Fin.val_zero, pow_zero, Nat.testBit_zero]
      by_cases hm1 : m % 2 = 1
      · simp [hm1]; omega
      · have hm0 : m % 2 = 0 := by omega
        simp [hm0]; omega
  have heq : (∑ i : Fin (d + 2 - 2),
      if (if i.val + 2 = 0 then b0 else if i.val + 2 = 1 then b1 else t.testBit (i.val + 2 - 2))
      then 2 ^ i.val else 0) =
      ∑ i : Fin d, if t.testBit i.val then 2 ^ i.val else 0 := by
    refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (congrArg Fin.val h))
      (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, rfl⟩) (fun i _ => by simp)
  exact heq.trans (hgen d t ht)

private lemma hiVal_insertNth_last (d : Nat) (c : Bool) (x : Fin (d + 2) → Bool) :
    hiVal ((Fin.last (d + 2)).insertNth (α := fun _ => Bool) c x) = hiVal x + (if c then 2 ^ d else 0) := by
  dsimp only [hiVal]
  let y : Fin (d + 3) → Bool := (Fin.last (d + 2)).insertNth (α := fun _ => Bool) c x
  change (∑ i : Fin (d + 3 - 2), if y ⟨i.val + 2, by omega⟩ then 2 ^ i.val else 0) = _
  have hlhs : (∑ i : Fin (d + 3 - 2), if y ⟨i.val + 2, by omega⟩ then 2 ^ i.val else 0) =
      ∑ i : Fin (d + 1), if y ⟨i.val + 2, by omega⟩ then 2 ^ i.val else 0 := by
    refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (congrArg Fin.val h))
      (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  have hrhs : (∑ i : Fin (d + 2 - 2), if x ⟨i.val + 2, by omega⟩ then 2 ^ i.val else 0) =
      ∑ i : Fin d, if x ⟨i.val + 2, by omega⟩ then 2 ^ i.val else 0 := by
    refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (congrArg Fin.val h))
      (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  rw [hlhs, hrhs, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    have hsucc : (Fin.last (d + 2)).succAbove ⟨i.val + 2, by omega⟩ = ⟨i.val + 2, by omega⟩ := by
      unfold Fin.succAbove; rw [if_pos (by simp [Fin.lt_def, Fin.last])]; rfl
    have happ : y ((Fin.last (d + 2)).succAbove ⟨i.val + 2, by omega⟩) = x ⟨i.val + 2, by omega⟩ :=
      Fin.insertNth_apply_succAbove (α := fun _ => Bool) (Fin.last (d + 2)) c x ⟨i.val + 2, by omega⟩
    rw [hsucc] at happ
    simp [happ]
  · simp only [Fin.val_last]
    have hlast : (⟨d + 2, by omega⟩ : Fin (d + 3)) = Fin.last (d + 2) := by
      ext; simp [Fin.last]
    have happ : y (Fin.last (d + 2)) = c :=
      Fin.insertNth_apply_same (α := fun _ => Bool) (Fin.last (d + 2)) c x
    rw [hlast, happ]

private lemma gChain_size_ge : ∀ (d : Nat) (t : Nat), t < 2 ^ d →
    ∀ (D : Circuit), FanInTwo D → ReadsBack (d + 2 + 2) D →
      ∀ (out : Fin (d + 2 + 2 + D.size)),
        (∀ x : Fin (d + 2) → Bool, (D.wires (List.ofFn x ++ [false, true])).getD out.val false =
          gChain (d + 2) (by omega) t x) →
        d + 4 ≤ D.size := by
  intro d
  induction d with
  | zero =>
    intro t ht D hF hB out hout
    have ht0 : t = 0 := by simp at ht; omega
    subst ht0
    refine xor2_size_ge_4 D hF hB out (fun x => ?_)
    rw [hout x]
    have hhi : hiVal x = 0 := by dsimp [hiVal]; simp
    simp [gChain, hhi]
  | succ d ih =>
    intro t ht D hF hB out hout
    -- First strip extra NOT inputs so every NOT gate has inputs.length <= 1!
    rcases strip_not_circuit (d + 3 + 2) D hF hB with ⟨D1, hF1, hB1, hsz1, hnot1, heq1⟩
    have hout1 : ∀ x : Fin (d + 3) → Bool, (D1.wires (List.ofFn x ++ [false, true])).getD out.val false =
        gChain (d + 3) (by omega) t x := by
      intro x; rw [heq1 _ (by simp) out.val out.isLt, hout x]
    let c_top : Bool := decide (2 ^ d ≤ t)
    let t' : Nat := if c_top then t - 2 ^ d else t
    have ht'_lt : t' < 2 ^ d := by
      dsimp only [t', c_top]; split_ifs with h
      · have hle := of_decide_eq_true h; rw [pow_succ'] at ht; omega
      · have hlt := of_decide_eq_false (Bool.eq_false_iff.mpr h); omega
    -- Show wire `d + 2` (Fin.last (d + 2)) is read by some gate of D1!
    have hout_ne_top : out.val ≠ d + 2 := by
      intro heq
      -- Witness: on `mkVec d t' false (!c_top)` with top bit `c_top`, gChain = !c_top ≠ c_top = wire (d+2)!
      let xw : Fin (d + 3) → Bool := (Fin.last (d + 2)).insertNth (α := fun _ => Bool) c_top (mkVec d t' false (!c_top))
      have h1 := hout1 xw
      rw [heq, wires_input_getD D1 _ (d + 2) (by simp)] at h1
      have hget : (List.ofFn xw ++ [false, true]).getD (d + 2) false = c_top := by
        simp only [List.getD_eq_getElem?_getD,
                   List.getElem?_append_left (by simp : d + 2 < (List.ofFn xw).length),
                   List.getElem?_ofFn, (by omega : d + 2 < d + 3), ↓reduceDIte, Option.getD_some]
        have hlast : (⟨d + 2, by omega⟩ : Fin (d + 3)) = Fin.last (d + 2) := by ext; simp [Fin.last]
        rw [hlast]; dsimp only [xw]; exact Fin.insertNth_apply_same _ _ _
      rw [hget] at h1
      have hhi : hiVal xw = t := by
        dsimp only [xw]; rw [hiVal_insertNth_last, hiVal_mkVec d t' ht'_lt]
        dsimp only [t', c_top]; split_ifs with h
        · have := of_decide_eq_true h; omega
        · omega
      have hx0 : xw ⟨0, by omega⟩ = false := by
        dsimp only [xw]
        have hs : (Fin.last (d + 2)).succAbove ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
          unfold Fin.succAbove; rw [if_pos]; rfl; simp [Fin.lt_def, Fin.last]
        rw [← hs, Fin.insertNth_apply_succAbove]; rfl
      have hx1 : xw ⟨1, by omega⟩ = !c_top := by
        dsimp only [xw]
        have hs : (Fin.last (d + 2)).succAbove ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
          unfold Fin.succAbove; rw [if_pos]; rfl; simp [Fin.lt_def, Fin.last]
        rw [← hs, Fin.insertNth_apply_succAbove]; rfl
      dsimp only [gChain] at h1
      rw [hhi, hx0, hx1] at h1
      cases c_top <;> simp at h1
    have hused : ∃ j < D1.size, (Fin.last (d + 2)).val ∈ (gateAt D1 j).inputs := by
      by_contra hunused; push Not at hunused
      -- Witness: fix lower bits to `mkVec d t' false c_top`, vary top bit `false` vs `true`!
      let xF : Fin (d + 3) → Bool := (Fin.last (d + 2)).insertNth (α := fun _ => Bool) false (mkVec d t' false c_top)
      let xT : Fin (d + 3) → Bool := (Fin.last (d + 2)).insertNth (α := fun _ => Bool) true (mkVec d t' false c_top)
      have heq_out : (D1.wires (List.ofFn xF ++ [false, true])).getD out.val false =
          (D1.wires (List.ofFn xT ++ [false, true])).getD out.val false := by
        apply wires_ignore_unused_fan2 D1 (d + 3 + 2) hB1 (d + 2) (by omega) hunused
          _ _ (by simp) (by simp) _ out.val (by omega) hout_ne_top
        intro k hk hkne
        by_cases hkn : k < d + 3
        · simp only [List.getD_eq_getElem?_getD,
                     List.getElem?_append_left (by rw [List.length_ofFn]; exact hkn : k < (List.ofFn xF).length),
                     List.getElem?_append_left (by rw [List.length_ofFn]; exact hkn : k < (List.ofFn xT).length),
                     List.getElem?_ofFn, hkn, ↓reduceDIte, Option.getD_some]
          have hlt : k < d + 2 := by omega
          have hs : (Fin.last (d + 2)).succAbove ⟨k, hlt⟩ = ⟨k, hkn⟩ := by
            unfold Fin.succAbove; rw [if_pos]; rfl; simp [Fin.lt_def, Fin.last]; exact hlt
          dsimp only [xF, xT]; rw [← hs, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
        · simp only [List.getD_eq_getElem?_getD,
                     List.getElem?_append_right (by simp; omega : (List.ofFn xF).length ≤ k),
                     List.getElem?_append_right (by simp; omega : (List.ofFn xT).length ≤ k),
                     List.length_ofFn]
      rw [hout1 xF, hout1 xT] at heq_out
      have hhiF : hiVal xF = t' := by dsimp only [xF]; rw [hiVal_insertNth_last, hiVal_mkVec d t' ht'_lt]; simp
      have hhiT : hiVal xT = t' + 2 ^ d := by dsimp only [xT]; rw [hiVal_insertNth_last, hiVal_mkVec d t' ht'_lt]; simp
      have hF0 : xF ⟨0, by omega⟩ = false := by
        dsimp only [xF]; have hs : (Fin.last (d + 2)).succAbove ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
          unfold Fin.succAbove; rw [if_pos]; rfl; simp [Fin.lt_def, Fin.last]
        rw [← hs, Fin.insertNth_apply_succAbove]; rfl
      have hF1 : xF ⟨1, by omega⟩ = c_top := by
        dsimp only [xF]; have hs : (Fin.last (d + 2)).succAbove ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
          unfold Fin.succAbove; rw [if_pos]; rfl; simp [Fin.lt_def, Fin.last]
        rw [← hs, Fin.insertNth_apply_succAbove]; rfl
      have hT0 : xT ⟨0, by omega⟩ = false := by
        dsimp only [xT]; have hs : (Fin.last (d + 2)).succAbove ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
          unfold Fin.succAbove; rw [if_pos]; rfl; simp [Fin.lt_def, Fin.last]
        rw [← hs, Fin.insertNth_apply_succAbove]; rfl
      have hT1 : xT ⟨1, by omega⟩ = c_top := by
        dsimp only [xT]; have hs : (Fin.last (d + 2)).succAbove ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
          unfold Fin.succAbove; rw [if_pos]; rfl; simp [Fin.lt_def, Fin.last]
        rw [← hs, Fin.insertNth_apply_succAbove]; rfl
      dsimp only [gChain] at heq_out
      rw [hhiF, hhiT, hF0, hF1, hT0, hT1] at heq_out
      by_cases hct : 2 ^ d ≤ t
      · have hc : c_top = true := decide_eq_true hct
        have hteq : t' = t - 2 ^ d := by simp [t', hc]
        have hltF : ¬ (t + 1 ≤ t') := by omega
        have hneF : t' ≠ t := by omega
        have heqT : t' + 2 ^ d = t := by omega
        have hltT : ¬ (t + 1 ≤ t' + 2 ^ d) := by omega
        simp [hc, hltF, hneF, heqT, hltT] at heq_out
      · have hc : c_top = false := decide_eq_false hct
        have hteq : t' = t := by simp [t', hc]
        have hltF : ¬ (t + 1 ≤ t') := by omega
        have hgeT : t + 1 ≤ t' + 2 ^ d := by
          have : 1 ≤ 2 ^ d := Nat.one_le_two_pow; omega
        simp [hc, hltF, hteq, hgeT] at heq_out
    -- Shrink D1 by fixing Fin.last (d + 2) := c_top!
    rcases shrink_const_circuit (Fin.last (d + 2)) c_top D1 hF1 hB1 hnot1 hused with
      ⟨D', mp, hF', hB', hsz', hsem⟩
    rcases hsem out.val (by omega) with ⟨hmp_lt, hmp_eq⟩
    have hih := ih t' ht'_lt D' hF' hB' ⟨mp out.val, hmp_lt⟩ (fun x => by
      rw [hmp_eq x, hout1]
      dsimp only [gChain]
      rw [hiVal_insertNth_last]
      have h0 : ((Fin.last (d + 2)).insertNth (α := fun _ => Bool) c_top x) ⟨0, by omega⟩ = x ⟨0, by omega⟩ := by
        have hs : (Fin.last (d + 2)).succAbove ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
          unfold Fin.succAbove; rw [if_pos]; rfl; simp [Fin.lt_def, Fin.last]
        rw [← hs, Fin.insertNth_apply_succAbove]
      have h1 : ((Fin.last (d + 2)).insertNth (α := fun _ => Bool) c_top x) ⟨1, by omega⟩ = x ⟨1, by omega⟩ := by
        have hs : (Fin.last (d + 2)).succAbove ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
          unfold Fin.succAbove; rw [if_pos]; rfl; simp [Fin.lt_def, Fin.last]
        rw [← hs, Fin.insertNth_apply_succAbove]
      rw [h0, h1]
      have hxlt := hiVal_lt x
      have hsub : d + 2 - 2 = d := by omega
      rw [hsub] at hxlt
      dsimp only [t', c_top]
      by_cases hct : 2 ^ d ≤ t
      · simp [hct]
        have h1' : (t < hiVal x + 2 ^ d) ↔ (t - 2 ^ d < hiVal x) := by omega
        have h2' : (hiVal x + 2 ^ d = t) ↔ (hiVal x = t - 2 ^ d) := by omega
        simp [h1', h2']
      · simp [hct])
    omega

-- =========================================================================
-- SECTION 6: Raw encoding, multi-table chain, and main theorem assembly
-- =========================================================================

private def rawEnc (n m : Nat) (U : Fin m → (Fin n → Bool) → Bool) : List Bool :=
  (List.ofFn (fun j : Fin m => List.ofFn (fun r : Fin (2 ^ n) =>
    U j (fun i => r.val.testBit i.val)))).flatten ++ [false, true]

private def vecToU (n m : Nat) (x : Fin (m * 2 ^ n) → Bool) : Fin m → (Fin n → Bool) → Bool :=
  fun j v =>
    let r : Nat := ∑ i : Fin n, if v i then 2 ^ i.val else 0
    have hr : r < 2 ^ n := by
      have hgen : ∀ (k : Nat) (b : Fin k → Bool), (∑ i : Fin k, if b i then 2 ^ i.val else 0) < 2 ^ k := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ihk =>
          intro b; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
          have h1 := ihk (fun i => b i.castSucc)
          have h2 : (if b (Fin.last k) then 2 ^ k else 0) ≤ 2 ^ k := by split_ifs <;> omega
          have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
          omega
      exact hgen n v
    x ⟨j.val * 2 ^ n + r, by
      have h1 : (j.val + 1) * 2 ^ n ≤ m * 2 ^ n := Nat.mul_le_mul_right _ j.isLt
      nlinarith⟩

private lemma rawEnc_eq_ofFn_vecToU (n m : Nat) (x : Fin (m * 2 ^ n) → Bool) :
    rawEnc n m (vecToU n m x) = List.ofFn x ++ [false, true] := by
  dsimp only [rawEnc]
  congr 1
  apply List.ext_getElem
  · simp [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  · intro idx h1 h2
    have hidx : idx < m * 2 ^ n := by simpa using h2
    have hK_pos : 0 < 2 ^ n := by positivity
    let j : Nat := idx / 2 ^ n
    let r : Nat := idx % 2 ^ n
    have hj : j < m := (Nat.div_lt_iff_lt_mul hK_pos).mpr hidx
    have hr : r < 2 ^ n := Nat.mod_lt idx hK_pos
    have hbits : (∑ i : Fin n, if r.testBit i.val then 2 ^ i.val else 0) = r := by
      have hgen : ∀ (k : Nat) (a : Nat), a < 2 ^ k →
          (∑ i : Fin k, if a.testBit i.val then 2 ^ i.val else 0) = a := by
        intro k; induction k with
        | zero => intro a ha; simp at ha ⊢; omega
        | succ k ih =>
          intro a ha; rw [Fin.sum_univ_succ]
          have hdiv : a / 2 < 2 ^ k := by rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [pow_succ'] at ha; omega
          have hrest : (∑ i : Fin k, if a.testBit i.succ.val then 2 ^ i.succ.val else 0) = 2 * (a / 2) := by
            have h1' : ∀ i : Fin k, (if a.testBit i.succ.val then 2 ^ i.succ.val else 0) =
                2 * (if (a / 2).testBit i.val then 2 ^ i.val else 0) := by
              intro i; simp only [Fin.val_succ, Nat.testBit_succ, pow_succ']; split_ifs <;> ring
            simp_rw [h1', ← Finset.mul_sum, ih (a / 2) hdiv]
          rw [hrest]; simp only [Fin.val_zero, pow_zero, Nat.testBit_zero]
          by_cases ha1 : a % 2 = 1
          · simp [ha1]; omega
          · have ha0 : a % 2 = 0 := by omega
            simp [ha0]; omega
      exact hgen n r hr
    -- General flatten-getElem lemma for uniform-length inner lists!
    have hflat_get : ∀ (L : List (List Bool)) (K : Nat) (hK : 0 < K)
        (hunif : ∀ l ∈ L, l.length = K) (k : Nat) (hk : k < L.flatten.length),
        L.flatten[k] = (L[k / K]'(by
          have hlen : ∀ (M : List (List Bool)), (∀ l ∈ M, l.length = K) → M.flatten.length = M.length * K := by
            intro M; induction M with
            | nil => intro _; simp
            | cons a rs ih =>
              intro hu
              simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
              rw [hu a List.mem_cons_self, ih (fun l hl => hu l (List.mem_cons_of_mem a hl))]; ring
          rw [hlen L hunif] at hk; exact (Nat.div_lt_iff_lt_mul hK).mpr hk))[k % K]'(by
            rw [hunif _ (List.getElem_mem _)]; exact Nat.mod_lt k hK) := by
      intro L K hK
      induction L with
      | nil => intro _ k hk; simp at hk
      | cons a rs ih =>
        intro hunif k hk
        have ha : a.length = K := hunif a List.mem_cons_self
        simp only [List.flatten_cons]
        by_cases hka : k < K
        · rw [List.getElem_append_left (by omega)]
          have hd0 : k / K = 0 := Nat.div_eq_of_lt hka
          have hm0 : k % K = k := Nat.mod_eq_of_lt hka
          simp [hd0, hm0]
        · rw [List.getElem_append_right (by omega)]
          have hk' : k - a.length < rs.flatten.length := by
            simp only [List.flatten_cons, List.length_append] at hk; omega
          rw [ih (fun l hl => hunif l (List.mem_cons_of_mem a hl)) (k - a.length) hk']
          have hsub_div : (k - a.length) / K + 1 = k / K := by
            rw [ha]; exact (Nat.div_eq_sub_div hK (by omega)).symm
          have hsub_mod : (k - a.length) % K = k % K := by
            rw [ha]; exact (Nat.mod_eq_sub_mod (by omega)).symm
          simp only [← hsub_div, hsub_mod, List.getElem_cons_succ]
    rw [hflat_get _ (2 ^ n) hK_pos (fun l hl => by
      rcases List.mem_ofFn.mp hl with ⟨_, rfl⟩; simp) idx h1]
    simp only [List.getElem_ofFn, vecToU]
    congr 1
    ext
    change idx / 2 ^ n * 2 ^ n + (∑ i : Fin n, if r.testBit i.val = true then 2 ^ i.val else 0) = idx
    rw [hbits]
    have := Nat.div_add_mod idx (2 ^ n)
    dsimp only [r]; linarith

private lemma rawEnc_len (n m : Nat) (U : Fin m → (Fin n → Bool) → Bool) :
    (rawEnc n m U).length = m * 2 ^ n + 2 := by
  dsimp only [rawEnc]
  simp [List.length_flatten, List.map_ofFn, List.sum_ofFn]

private lemma rawEnc_mono (n m : Nat) (U1 U2 : Fin m → (Fin n → Bool) → Bool)
    (hle : ∀ j x, U1 j x = true → U2 j x = true) :
    ∀ i < m * 2 ^ n + 2, (rawEnc n m U1).getD i false = true → (rawEnc n m U2).getD i false = true := by
  intro i hi h1
  let v1 : Fin (m * 2 ^ n) → Bool := fun p =>
    U1 ⟨p.val / 2 ^ n, (Nat.div_lt_iff_lt_mul (by positivity)).mpr p.isLt⟩
       (fun k => (p.val % 2 ^ n).testBit k.val)
  let v2 : Fin (m * 2 ^ n) → Bool := fun p =>
    U2 ⟨p.val / 2 ^ n, (Nat.div_lt_iff_lt_mul (by positivity)).mpr p.isLt⟩
       (fun k => (p.val % 2 ^ n).testBit k.val)
  have hU1 : vecToU n m v1 = U1 := by
    funext j x
    dsimp only [vecToU, v1]
    have hK : 0 < 2 ^ n := by positivity
    let r := ∑ i : Fin n, if x i then 2 ^ i.val else 0
    have hr : r < 2 ^ n := by
      have hgen : ∀ (k : Nat) (b : Fin k → Bool), (∑ i : Fin k, if b i then 2 ^ i.val else 0) < 2 ^ k := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ihk =>
          intro b; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
          have h1' := ihk (fun i => b i.castSucc)
          have h2' : (if b (Fin.last k) then 2 ^ k else 0) ≤ 2 ^ k := by split_ifs <;> omega
          have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
          omega
      exact hgen n x
    have hdiv : (j.val * 2 ^ n + r) / 2 ^ n = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt hr, add_zero]
    have hmod : (j.val * 2 ^ n + r) % 2 ^ n = r := by
      rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hr]
    have hj_eq : ∀ h, (⟨(j.val * 2 ^ n + r) / 2 ^ n, h⟩ : Fin m) = j := fun _ => Fin.ext hdiv
    have hx_eq : (fun k : Fin n => ((j.val * 2 ^ n + r) % 2 ^ n).testBit k.val) = x := by
      funext k; rw [hmod]
      have htb : ∀ (d : Nat) (b : Fin d → Bool) (k : Fin d),
          (∑ i : Fin d, if b i then 2 ^ i.val else 0).testBit k.val = b k := by
        intro d; induction d with
        | zero => intro _ k; exact Fin.elim0 k
        | succ d ihd =>
          intro b k; rw [Fin.sum_univ_succ]
          have hrest : (∑ i : Fin d, if b i.succ then 2 ^ i.succ.val else 0) =
              2 * (∑ i : Fin d, if b i.succ then 2 ^ i.val else 0) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by simp [pow_succ'])
          rw [hrest]
          cases k using Fin.cases with
          | zero =>
            simp only [Fin.val_zero, pow_zero, Nat.testBit_zero]
            cases b 0 <;> simp
          | succ k' =>
            simp only [Fin.val_succ, Nat.testBit_succ, Fin.val_zero, pow_zero]
            have hdiv2 : ((if b 0 = true then 1 else 0) + 2 * ∑ i : Fin d, if b i.succ = true then 2 ^ i.val else 0) / 2 =
                ∑ i : Fin d, if b i.succ = true then 2 ^ i.val else 0 := by
              cases b 0 <;> [simp; (simp only [↓reduceIte]; omega)]
            rw [hdiv2]; exact ihd (fun i => b i.succ) k'
      exact htb n x k
    rw [hj_eq _, hx_eq]
  have hU2 : vecToU n m v2 = U2 := by
    funext j x
    dsimp only [vecToU, v2]
    have hK : 0 < 2 ^ n := by positivity
    let r := ∑ i : Fin n, if x i then 2 ^ i.val else 0
    have hr : r < 2 ^ n := by
      have hgen : ∀ (k : Nat) (b : Fin k → Bool), (∑ i : Fin k, if b i then 2 ^ i.val else 0) < 2 ^ k := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ihk =>
          intro b; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
          have h1' := ihk (fun i => b i.castSucc)
          have h2' : (if b (Fin.last k) then 2 ^ k else 0) ≤ 2 ^ k := by split_ifs <;> omega
          have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
          omega
      exact hgen n x
    have hdiv : (j.val * 2 ^ n + r) / 2 ^ n = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt hr, add_zero]
    have hmod : (j.val * 2 ^ n + r) % 2 ^ n = r := by
      rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hr]
    have hj_eq : ∀ h, (⟨(j.val * 2 ^ n + r) / 2 ^ n, h⟩ : Fin m) = j := fun _ => Fin.ext hdiv
    have hx_eq : (fun k : Fin n => ((j.val * 2 ^ n + r) % 2 ^ n).testBit k.val) = x := by
      funext k; rw [hmod]
      have htb : ∀ (d : Nat) (b : Fin d → Bool) (k : Fin d),
          (∑ i : Fin d, if b i then 2 ^ i.val else 0).testBit k.val = b k := by
        intro d; induction d with
        | zero => intro _ k; exact Fin.elim0 k
        | succ d ihd =>
          intro b k; rw [Fin.sum_univ_succ]
          have hrest : (∑ i : Fin d, if b i.succ then 2 ^ i.succ.val else 0) =
              2 * (∑ i : Fin d, if b i.succ then 2 ^ i.val else 0) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by simp [pow_succ'])
          rw [hrest]
          cases k using Fin.cases with
          | zero => simp only [Fin.val_zero, pow_zero, Nat.testBit_zero]; cases b 0 <;> simp
          | succ k' =>
            simp only [Fin.val_succ, Nat.testBit_succ, Fin.val_zero, pow_zero]
            have hdiv2 : ((if b 0 = true then 1 else 0) + 2 * ∑ i : Fin d, if b i.succ = true then 2 ^ i.val else 0) / 2 =
                ∑ i : Fin d, if b i.succ = true then 2 ^ i.val else 0 := by
              cases b 0 <;> [simp; (simp only [↓reduceIte]; omega)]
            rw [hdiv2]; exact ihd (fun i => b i.succ) k'
      exact htb n x k
    rw [hj_eq _, hx_eq]
  rw [← hU1, rawEnc_eq_ofFn_vecToU] at h1
  rw [← hU2, rawEnc_eq_ofFn_vecToU]
  by_cases hiM : i < m * 2 ^ n
  · simp only [List.getD_eq_getElem?_getD,
               List.getElem?_append_left (by simp; exact hiM : i < (List.ofFn v1).length),
               List.getElem?_append_left (by simp; exact hiM : i < (List.ofFn v2).length),
               List.getElem?_ofFn, hiM, ↓reduceDIte, Option.getD_some] at h1 ⊢
    exact hle _ _ h1
  · simp only [List.getD_eq_getElem?_getD,
               List.getElem?_append_right (by simp; omega : (List.ofFn v1).length ≤ i),
               List.getElem?_append_right (by simp; omega : (List.ofFn v2).length ≤ i),
               List.length_ofFn] at h1 ⊢
    exact h1

private lemma rawEnc_consts (n m : Nat) (U : Fin m → (Fin n → Bool) → Bool) :
    (rawEnc n m U).getD (m * 2 ^ n) false = false ∧ (rawEnc n m U).getD (m * 2 ^ n + 1) false = true := by
  dsimp only [rawEnc]
  have hlen : (List.ofFn (fun j : Fin m => List.ofFn (fun r : Fin (2 ^ n) =>
      U j (fun i => r.val.testBit i.val)))).flatten.length = m * 2 ^ n := by
    simp [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  constructor
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hlen), hlen]
  · have hle : (List.ofFn (fun j : Fin m => List.ofFn (fun r : Fin (2 ^ n) => U j (fun i => r.val.testBit i.val)))).flatten.length ≤ m * 2 ^ n + 1 := by rw [hlen]; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hle, hlen]

-- Main Lemma 1: Upper bound on notCount via Markov's theorem!
private lemma main_upper_bound (n m b : Nat) (hn : 2 ≤ n) (hm : 0 < m) (hnb : n ≤ b) :
    ∃ C : Circuit,
      FanInTwo C ∧ ReadsBack (m * 2 ^ n + 2) C ∧ C.output < m * 2 ^ n + 2 + C.size ∧
      (∀ U : Fin m → (Fin n → Bool) → Bool,
        C.eval (rawEnc n m U) = @decide (jointPred n m b U) (Classical.propDecidable _)) ∧
      notCount C ≤ (n - 1) + Nat.clog 2 m := by
  let M := m * 2 ^ n
  let F : (Fin M → Bool) → Bool := fun x => @decide (jointPred n m b (vecToU n m x)) (Classical.propDecidable _)
  have hwt1 : ∀ y : Fin M → Bool, (Finset.univ.filter (fun i => y i = true)).card ≤ 1 → F y = true := by
    intro y hle1
    dsimp only [F]; rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
    by_cases hemp : (Finset.univ.filter (fun i => y i = true)) = ∅
    · -- All zero! Empty circuit (0 gates <= b), every tap -> wire n (false)!
      refine ⟨⟨[], 0⟩, by simp [FanInTwo], by simp [ReadsBack, Circuit.size], by simp [Circuit.size],
              fun _ => ⟨n, by simp [Circuit.size]⟩, fun j x => ?_⟩
      simp only [Circuit.wires, List.foldl_nil, List.getD_eq_getElem?_getD,
                 List.getElem?_append_right (by simp : (List.ofFn x).length ≤ n), List.length_ofFn,
                 Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      symm; dsimp only [vecToU]
      have hff : ∀ p : Fin M, y p = false := fun p => by
        cases hp : y p with
        | false => rfl
        | true =>
          have hmem : p ∈ Finset.univ.filter (fun i => y i = true) := by simp [hp]
          rw [hemp] at hmem; exact absurd hmem (Finset.notMem_empty _)
      exact hff _
    · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨p0, hp0⟩
      have hp0_eq : Finset.univ.filter (fun i => y i = true) = {p0} := by
        have hsub : {p0} ⊆ Finset.univ.filter (fun i => y i = true) := Finset.singleton_subset_iff.mpr hp0
        exact (Finset.eq_of_subset_of_card_le hsub (by simp; omega)).symm
      have hy_iff : ∀ p : Fin M, y p = true ↔ p = p0 := fun p => by
        have := Finset.ext_iff.mp hp0_eq p; simpa using this
      let j0 : Fin m := ⟨p0.val / 2 ^ n, (Nat.div_lt_iff_lt_mul (by positivity)).mpr p0.isLt⟩
      let a0 : Fin n → Bool := fun i => (p0.val % 2 ^ n).testBit i.val
      rcases point_indicator_circuit n (by omega) a0 with ⟨D, hFD, hBD, hszD, outD, houtD⟩
      refine ⟨D, hFD, hBD, by omega, fun j => if j = j0 then outD else ⟨n, by omega⟩, fun j x => ?_⟩
      by_cases hjj : j = j0
      · subst hjj; simp only [↓reduceIte, houtD x]
        dsimp only [vecToU]
        have hidx_eq : ∀ (h : j0.val * 2 ^ n + ∑ i : Fin n, (if x i = true then 2 ^ i.val else 0) < M),
            (⟨j0.val * 2 ^ n + ∑ i : Fin n, (if x i = true then 2 ^ i.val else 0), h⟩ : Fin M) = p0 ↔ x = a0 := by
          intro h
          constructor
          · intro hEq
            have hval : j0.val * 2 ^ n + ∑ i : Fin n, (if x i = true then 2 ^ i.val else 0) = p0.val := congrArg Fin.val hEq
            have hsum_lt : (∑ i : Fin n, if x i = true then 2 ^ i.val else 0) < 2 ^ n := by
              have hgen : ∀ (k : Nat) (c : Fin k → Bool), (∑ i : Fin k, if c i then 2 ^ i.val else 0) < 2 ^ k := by
                intro k; induction k with
                | zero => intro _; simp
                | succ k ihk =>
                  intro c; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
                  have h1 := ihk (fun i => c i.castSucc)
                  have h2 : (if c (Fin.last k) then 2 ^ k else 0) ≤ 2 ^ k := by split_ifs <;> omega
                  have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
                  omega
              exact hgen n x
            have hmod : p0.val % 2 ^ n = ∑ i : Fin n, if x i = true then 2 ^ i.val else 0 := by
              rw [← hval, Nat.mul_add_mod', Nat.mod_eq_of_lt hsum_lt]
            funext i; dsimp only [a0]; rw [hmod]
            have htb : ∀ (d : Nat) (c : Fin d → Bool) (k : Fin d),
                (∑ i : Fin d, if c i then 2 ^ i.val else 0).testBit k.val = c k := by
              intro d; induction d with
              | zero => intro _ k; exact Fin.elim0 k
              | succ d ihd =>
                intro c k; rw [Fin.sum_univ_succ]
                have hrest : (∑ i : Fin d, if c i.succ then 2 ^ i.succ.val else 0) =
                    2 * (∑ i : Fin d, if c i.succ then 2 ^ i.val else 0) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by simp [pow_succ'])
                rw [hrest]
                cases k using Fin.cases with
                | zero => simp only [Fin.val_zero, pow_zero, Nat.testBit_zero]; cases c 0 <;> simp
                | succ k' =>
                  simp only [Fin.val_succ, Nat.testBit_succ, Fin.val_zero, pow_zero]
                  have hdiv2 : ((if c 0 = true then 1 else 0) + 2 * ∑ i : Fin d, if c i.succ = true then 2 ^ i.val else 0) / 2 =
                      ∑ i : Fin d, if c i.succ = true then 2 ^ i.val else 0 := by
                    cases c 0 <;> [simp; (simp only [↓reduceIte]; omega)]
                  rw [hdiv2]; exact ihd (fun i => c i.succ) k'
            exact (htb n x i).symm
          · intro hxa; subst hxa
            apply Fin.ext
            have hsum_eq : (∑ i : Fin n, if a0 i = true then 2 ^ i.val else 0) = p0.val % 2 ^ n := by
              have hgen : ∀ (k : Nat) (a : Nat), a < 2 ^ k →
                  (∑ i : Fin k, if a.testBit i.val then 2 ^ i.val else 0) = a := by
                intro k; induction k with
                | zero => intro a ha; simp at ha ⊢; omega
                | succ k ihk =>
                  intro a ha; rw [Fin.sum_univ_succ]
                  have hdiv : a / 2 < 2 ^ k := by rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [pow_succ'] at ha; omega
                  have hrest : (∑ i : Fin k, if a.testBit i.succ.val then 2 ^ i.succ.val else 0) = 2 * (a / 2) := by
                    have h1' : ∀ i : Fin k, (if a.testBit i.succ.val then 2 ^ i.succ.val else 0) =
                        2 * (if (a / 2).testBit i.val then 2 ^ i.val else 0) := by
                      intro i; simp only [Fin.val_succ, Nat.testBit_succ, pow_succ']; split_ifs <;> ring
                    simp_rw [h1', ← Finset.mul_sum, ihk (a / 2) hdiv]
                  rw [hrest]; simp only [Fin.val_zero, pow_zero, Nat.testBit_zero]
                  by_cases ha1 : a % 2 = 1
                  · simp [ha1]; omega
                  · have ha0 : a % 2 = 0 := by omega
                    simp [ha0]; omega
              exact hgen n (p0.val % 2 ^ n) (Nat.mod_lt _ (by positivity))
            dsimp only [j0] at *
            rw [hsum_eq]
            have := Nat.div_add_mod p0.val (2 ^ n)
            linarith
        cases hy : y _ with
        | true =>
          have heq := (hy_iff _).mp hy
          have hxa := (hidx_eq _).mp heq
          simp [hxa]
        | false =>
          have hne : ¬ (x = a0) := by
            intro hxa
            have hlt_x : j0.val * 2 ^ n + ∑ i : Fin n, (if x i = true then 2 ^ i.val else 0) < M := by
              subst hxa
              have hsum_eq : (∑ i : Fin n, if a0 i = true then 2 ^ i.val else 0) < 2 ^ n := by
                have hgen : ∀ (k : Nat) (c : Fin k → Bool), (∑ i : Fin k, if c i then 2 ^ i.val else 0) < 2 ^ k := by
                  intro k; induction k with
                  | zero => intro _; simp
                  | succ k ihk =>
                    intro c; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
                    have h1 := ihk (fun i => c i.castSucc)
                    have h2 : (if c (Fin.last k) then 2 ^ k else 0) ≤ 2 ^ k := by split_ifs <;> omega
                    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
                    omega
                exact hgen n a0
              have hm_le : (j0.val + 1) * 2 ^ n ≤ m * 2 ^ n := Nat.mul_le_mul_right _ j0.isLt
              dsimp only [M]; nlinarith
            have heq := (hidx_eq hlt_x).mpr hxa
            have := (hy_iff _).mpr heq
            rw [hy] at this; cases this
          simp [hne]
      · simp only [if_neg hjj]
        rw [wires_input_getD D _ n (by simp)]
        simp only [List.getD_eq_getElem?_getD,
                   List.getElem?_append_right (by simp : (List.ofFn x).length ≤ n), List.length_ofFn,
                   Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        symm; dsimp only [vecToU]
        cases hy : y _ with
        | false => rfl
        | true =>
          have heq := (hy_iff _).mp hy
          have hval : j.val * 2 ^ n + ∑ i : Fin n, (if x i = true then 2 ^ i.val else 0) = p0.val := congrArg Fin.val heq
          have hsum_lt : (∑ i : Fin n, if x i = true then 2 ^ i.val else 0) < 2 ^ n := by
            have hgen : ∀ (k : Nat) (c : Fin k → Bool), (∑ i : Fin k, if c i then 2 ^ i.val else 0) < 2 ^ k := by
              intro k; induction k with
              | zero => intro _; simp
              | succ k ihk =>
                intro c; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
                have h1 := ihk (fun i => c i.castSucc)
                have h2 : (if c (Fin.last k) then 2 ^ k else 0) ≤ 2 ^ k := by split_ifs <;> omega
                have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
                omega
            exact hgen n x
          have hdiv : p0.val / 2 ^ n = j.val := by
            rw [← hval, Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hsum_lt, add_zero]
          exact absurd (Fin.ext hdiv.symm) hjj
  have hwtM1 : ∀ y : Fin M → Bool, M - 1 ≤ (Finset.univ.filter (fun i => y i = true)).card → F y = true := by
    intro y hge
    dsimp only [F]; rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
    have hfalse_le : (Finset.univ.filter (fun i => y i = false)).card ≤ 1 := by
      have hpart : (Finset.univ.filter (fun i => y i = true)).card +
          (Finset.univ.filter (fun i => y i = false)).card = M := by
        rw [← Finset.card_union_of_disjoint]
        · have : Finset.univ.filter (fun i => y i = true) ∪ Finset.univ.filter (fun i => y i = false) = Finset.univ := by
            ext i; simp
          rw [this, Finset.card_univ, Fintype.card_fin]
        · rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; rw [h1] at h2; cases h2
      omega
    by_cases hemp : (Finset.univ.filter (fun i => y i = false)) = ∅
    · refine ⟨⟨[], 0⟩, by simp [FanInTwo], by simp [ReadsBack, Circuit.size], by simp [Circuit.size],
              fun _ => ⟨n + 1, by simp [Circuit.size]⟩, fun j x => ?_⟩
      simp only [Circuit.wires, List.foldl_nil, List.getD_eq_getElem?_getD,
                 List.getElem?_append_right (by simp : (List.ofFn x).length ≤ n + 1), List.length_ofFn,
                 Nat.add_sub_cancel_left, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      symm; dsimp only [vecToU]
      have htt : ∀ p : Fin M, y p = true := fun p => by
        cases hp : y p with
        | true => rfl
        | false =>
          have hmem : p ∈ Finset.univ.filter (fun i => y i = false) := by simp [hp]
          rw [hemp] at hmem; exact absurd hmem (Finset.notMem_empty _)
      exact htt _
    · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨p0, hp0⟩
      have hp0_eq : Finset.univ.filter (fun i => y i = false) = {p0} := by
        have hsub : {p0} ⊆ Finset.univ.filter (fun i => y i = false) := Finset.singleton_subset_iff.mpr hp0
        exact (Finset.eq_of_subset_of_card_le hsub (by simp; omega)).symm
      have hy_iff : ∀ p : Fin M, y p = false ↔ p = p0 := fun p => by
        have := Finset.ext_iff.mp hp0_eq p; simpa using this
      let j0 : Fin m := ⟨p0.val / 2 ^ n, (Nat.div_lt_iff_lt_mul (by positivity)).mpr p0.isLt⟩
      let a0 : Fin n → Bool := fun i => (p0.val % 2 ^ n).testBit i.val
      rcases neg_point_indicator_circuit n (by omega) a0 with ⟨D, hFD, hBD, hszD, outD, houtD⟩
      refine ⟨D, hFD, hBD, by omega, fun j => if j = j0 then outD else ⟨n + 1, by omega⟩, fun j x => ?_⟩
      by_cases hjj : j = j0
      · subst hjj; simp only [↓reduceIte, houtD x]
        dsimp only [vecToU]
        have hidx_eq : ∀ (h : j0.val * 2 ^ n + ∑ i : Fin n, (if x i = true then 2 ^ i.val else 0) < M),
            (⟨j0.val * 2 ^ n + ∑ i : Fin n, (if x i = true then 2 ^ i.val else 0), h⟩ : Fin M) = p0 ↔ x = a0 := by
          intro h; constructor
          · intro hEq
            have hval : j0.val * 2 ^ n + ∑ i : Fin n, (if x i = true then 2 ^ i.val else 0) = p0.val := congrArg Fin.val hEq
            have hsum_lt : (∑ i : Fin n, if x i = true then 2 ^ i.val else 0) < 2 ^ n := by
              have hgen : ∀ (k : Nat) (c : Fin k → Bool), (∑ i : Fin k, if c i then 2 ^ i.val else 0) < 2 ^ k := by
                intro k; induction k with
                | zero => intro _; simp
                | succ k ihk =>
                  intro c; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
                  have h1 := ihk (fun i => c i.castSucc)
                  have h2 : (if c (Fin.last k) then 2 ^ k else 0) ≤ 2 ^ k := by split_ifs <;> omega
                  have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
                  omega
              exact hgen n x
            have hmod : p0.val % 2 ^ n = ∑ i : Fin n, if x i = true then 2 ^ i.val else 0 := by
              rw [← hval, Nat.mul_add_mod', Nat.mod_eq_of_lt hsum_lt]
            funext i; dsimp only [a0]; rw [hmod]
            have htb : ∀ (d : Nat) (c : Fin d → Bool) (k : Fin d),
                (∑ i : Fin d, if c i then 2 ^ i.val else 0).testBit k.val = c k := by
              intro d; induction d with
              | zero => intro _ k; exact Fin.elim0 k
              | succ d ihd =>
                intro c k; rw [Fin.sum_univ_succ]
                have hrest : (∑ i : Fin d, if c i.succ then 2 ^ i.succ.val else 0) =
                    2 * (∑ i : Fin d, if c i.succ then 2 ^ i.val else 0) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by simp [pow_succ'])
                rw [hrest]
                cases k using Fin.cases with
                | zero => simp only [Fin.val_zero, pow_zero, Nat.testBit_zero]; cases c 0 <;> simp
                | succ k' =>
                  simp only [Fin.val_succ, Nat.testBit_succ, Fin.val_zero, pow_zero]
                  have hdiv2 : ((if c 0 = true then 1 else 0) + 2 * ∑ i : Fin d, if c i.succ = true then 2 ^ i.val else 0) / 2 =
                      ∑ i : Fin d, if c i.succ = true then 2 ^ i.val else 0 := by
                    cases c 0 <;> [simp; (simp only [↓reduceIte]; omega)]
                  rw [hdiv2]; exact ihd (fun i => c i.succ) k'
            exact (htb n x i).symm
          · intro hxa; subst hxa; apply Fin.ext
            have hsum_eq : (∑ i : Fin n, if a0 i = true then 2 ^ i.val else 0) = p0.val % 2 ^ n := by
              have hgen : ∀ (k : Nat) (a : Nat), a < 2 ^ k →
                  (∑ i : Fin k, if a.testBit i.val then 2 ^ i.val else 0) = a := by
                intro k; induction k with
                | zero => intro a ha; simp at ha ⊢; omega
                | succ k ihk =>
                  intro a ha; rw [Fin.sum_univ_succ]
                  have hdiv : a / 2 < 2 ^ k := by rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [pow_succ'] at ha; omega
                  have hrest : (∑ i : Fin k, if a.testBit i.succ.val then 2 ^ i.succ.val else 0) = 2 * (a / 2) := by
                    have h1' : ∀ i : Fin k, (if a.testBit i.succ.val then 2 ^ i.succ.val else 0) =
                        2 * (if (a / 2).testBit i.val then 2 ^ i.val else 0) := by
                      intro i; simp only [Fin.val_succ, Nat.testBit_succ, pow_succ']; split_ifs <;> ring
                    simp_rw [h1', ← Finset.mul_sum, ihk (a / 2) hdiv]
                  rw [hrest]; simp only [Fin.val_zero, pow_zero, Nat.testBit_zero]
                  by_cases ha1 : a % 2 = 1
                  · simp [ha1]; omega
                  · have ha0 : a % 2 = 0 := by omega
                    simp [ha0]; omega
              exact hgen n (p0.val % 2 ^ n) (Nat.mod_lt _ (by positivity))
            dsimp only [j0] at *; rw [hsum_eq]
            have := Nat.div_add_mod p0.val (2 ^ n); linarith
        cases hy : y _ with
        | false =>
          have heq := (hy_iff _).mp hy
          have hxa := (hidx_eq _).mp heq
          simp [hxa]
        | true =>
          have hne : x ≠ a0 := by
            intro hxa
            have hlt_x : j0.val * 2 ^ n + ∑ i : Fin n, (if x i = true then 2 ^ i.val else 0) < M := by
              subst hxa
              have hsum_eq : (∑ i : Fin n, if a0 i = true then 2 ^ i.val else 0) < 2 ^ n := by
                have hgen : ∀ (k : Nat) (c : Fin k → Bool), (∑ i : Fin k, if c i then 2 ^ i.val else 0) < 2 ^ k := by
                  intro k; induction k with
                  | zero => intro _; simp
                  | succ k ihk =>
                    intro c; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
                    have h1 := ihk (fun i => c i.castSucc)
                    have h2 : (if c (Fin.last k) then 2 ^ k else 0) ≤ 2 ^ k := by split_ifs <;> omega
                    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
                    omega
                exact hgen n a0
              have hm_le : (j0.val + 1) * 2 ^ n ≤ m * 2 ^ n := Nat.mul_le_mul_right _ j0.isLt
              dsimp only [M]; nlinarith
            have heq := (hidx_eq hlt_x).mpr hxa
            have := (hy_iff _).mpr heq; rw [hy] at this; cases this
          simp [hne]
      · simp only [if_neg hjj]
        rw [wires_input_getD D _ (n + 1) (by simp)]
        simp only [List.getD_eq_getElem?_getD,
                   List.getElem?_append_right (by simp : (List.ofFn x).length ≤ n + 1), List.length_ofFn,
                   Nat.add_sub_cancel_left, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        symm; dsimp only [vecToU]
        cases hy : y _ with
        | true => rfl
        | false =>
          have heq := (hy_iff _).mp hy
          have hval : j.val * 2 ^ n + ∑ i : Fin n, (if x i = true then 2 ^ i.val else 0) = p0.val := congrArg Fin.val heq
          have hsum_lt : (∑ i : Fin n, if x i = true then 2 ^ i.val else 0) < 2 ^ n := by
            have hgen : ∀ (k : Nat) (c : Fin k → Bool), (∑ i : Fin k, if c i then 2 ^ i.val else 0) < 2 ^ k := by
              intro k; induction k with
              | zero => intro _; simp
              | succ k ihk =>
                intro c; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
                have h1 := ihk (fun i => c i.castSucc)
                have h2 : (if c (Fin.last k) then 2 ^ k else 0) ≤ 2 ^ k := by split_ifs <;> omega
                have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
                omega
            exact hgen n x
          have hdiv : p0.val / 2 ^ n = j.val := by
            rw [← hval, Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hsum_lt, add_zero]
          exact absurd (Fin.ext hdiv.symm) hjj
  let r := (n - 1) + Nat.clog 2 m
  have hM_le : M ≤ 2 ^ (r + 1) := by
    dsimp only [M, r]
    have hpow : 2 ^ ((n - 1) + Nat.clog 2 m + 1) = 2 ^ Nat.clog 2 m * 2 ^ n := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    exact Nat.mul_le_mul_right (2 ^ n) (Nat.le_pow_clog (by omega) m)
  have hM2 : 2 ≤ M := by
    dsimp only [M]
    have : 4 ≤ 2 ^ n := by
      have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
      simpa using this
    nlinarith
  have hMeven : M % 2 = 0 := by
    dsimp only [M]
    have h2 : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
    rcases h2 with ⟨q, hq⟩; rw [hq]
    have hmq : m * (2 * q) = 2 * (m * q) := by ring
    omega
  have hbound : ∀ x : Fin M → Bool, ¬ altGe F (2 ^ (r + 1)) x := by
    intro x h
    exact not_altGe_of_endpoints hM2 hMeven F hwt1 hwtM1 x (altGe_le F hM_le h)
  rcases markov_upper_bound M r F hbound with ⟨C, hFC, hBC, houtC, hncC, hevC⟩
  refine ⟨C, hFC, hBC, houtC, ?_, hncC⟩
  intro U
  let vU : Fin M → Bool := fun p =>
    U ⟨p.val / 2 ^ n, (Nat.div_lt_iff_lt_mul (by positivity)).mpr p.isLt⟩
      (fun k => (p.val % 2 ^ n).testBit k.val)
  have hvU : vecToU n m vU = U := by
    funext j x; dsimp only [vecToU, vU]
    have hK : 0 < 2 ^ n := by positivity
    let r0 := ∑ i : Fin n, if x i then 2 ^ i.val else 0
    have hr0 : r0 < 2 ^ n := by
      have hgen : ∀ (k : Nat) (c : Fin k → Bool), (∑ i : Fin k, if c i then 2 ^ i.val else 0) < 2 ^ k := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ihk =>
          intro c; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
          have h1 := ihk (fun i => c i.castSucc)
          have h2 : (if c (Fin.last k) then 2 ^ k else 0) ≤ 2 ^ k := by split_ifs <;> omega
          have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
          omega
      exact hgen n x
    have hdiv : (j.val * 2 ^ n + r0) / 2 ^ n = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt hr0, add_zero]
    have hmod : (j.val * 2 ^ n + r0) % 2 ^ n = r0 := by
      rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hr0]
    have hj_eq : ∀ h, (⟨(j.val * 2 ^ n + r0) / 2 ^ n, h⟩ : Fin m) = j := fun _ => Fin.ext hdiv
    have hx_eq : (fun k : Fin n => ((j.val * 2 ^ n + r0) % 2 ^ n).testBit k.val) = x := by
      funext k; rw [hmod]
      have htb : ∀ (d : Nat) (c : Fin d → Bool) (k : Fin d),
          (∑ i : Fin d, if c i then 2 ^ i.val else 0).testBit k.val = c k := by
        intro d; induction d with
        | zero => intro _ k; exact Fin.elim0 k
        | succ d ihd =>
          intro c k; rw [Fin.sum_univ_succ]
          have hrest : (∑ i : Fin d, if c i.succ then 2 ^ i.succ.val else 0) =
              2 * (∑ i : Fin d, if c i.succ then 2 ^ i.val else 0) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by simp [pow_succ'])
          rw [hrest]
          cases k using Fin.cases with
          | zero => simp only [Fin.val_zero, pow_zero, Nat.testBit_zero]; cases c 0 <;> simp
          | succ k' =>
            simp only [Fin.val_succ, Nat.testBit_succ, Fin.val_zero, pow_zero]
            have hdiv2 : ((if c 0 = true then 1 else 0) + 2 * ∑ i : Fin d, if c i.succ = true then 2 ^ i.val else 0) / 2 =
                ∑ i : Fin d, if c i.succ = true then 2 ^ i.val else 0 := by
              cases c 0 <;> [simp; (simp only [↓reduceIte]; omega)]
            rw [hdiv2]; exact ihd (fun i => c i.succ) k'
      exact htb n x k
    rw [hj_eq _, hx_eq]
  rw [← hvU, rawEnc_eq_ofFn_vecToU, hevC vU]

-- Main Lemma 2: Lower bound on notCount via multi-table alternating chain!
private lemma main_lower_bound (n m b : Nat) (hn : 2 ≤ n) (hm : 0 < m) (hnb : n ≤ b) (hbn1 : b ≤ n + 1)
    (C : Circuit) (hFC : FanInTwo C) (hBC : ReadsBack (m * 2 ^ n + 2) C)
    (houtC : C.output < m * 2 ^ n + 2 + C.size)
    (hevC : ∀ U : Fin m → (Fin n → Bool) → Bool,
      C.eval (rawEnc n m U) = @decide (jointPred n m b U) (Classical.propDecidable _)) :
    (n - 1) + Nat.log2 m ≤ notCount C := by
  let N2 := 2 ^ (n - 2)
  -- For stage `s < m` and step `u < 2 * N2`, define table `chainU s u`:
  -- tables `< s` are `true`, tables `> s` are `false`, table `s` is:
  -- if `u = 2 * k` -> `fChain n (N2 - k)` (AFFORDABLE, size <= n - 2 <= b!)
  -- if `u = 2 * k + 1` -> `gChain n hn (N2 - 1 - k)` (UNAFFORDABLE, size >= n + 2 > b!)
  let stageFn : Nat → (Fin n → Bool) → Bool := fun u =>
    if u % 2 = 0 then fChain n (N2 - u / 2)
    else gChain n hn (N2 - 1 - u / 2)
  let chainU : Nat → (Fin m → (Fin n → Bool) → Bool) := fun idx =>
    let s := idx / (2 * N2)
    let u := idx % (2 * N2)
    fun j x => if j.val < s then true else if j.val = s then stageFn u x else false
  -- Monotonicity of `chainU idx` for `idx < idx + 1 ≤ m * (2 * N2)`!
  have hmono_step : ∀ idx < m * (2 * N2), ∀ (j : Fin m) (x : Fin n → Bool),
      chainU idx j x = true → chainU (idx + 1) j x = true := by
    intro idx hidx j x h1
    have h2N2 : 0 < 2 * N2 := by dsimp only [N2]; positivity
    dsimp only [chainU] at h1 ⊢
    have hdm := Nat.div_add_mod idx (2 * N2)
    have hmlt := Nat.mod_lt idx h2N2
    by_cases hwrap : idx % (2 * N2) + 1 = 2 * N2
    · have hidx1 : idx + 1 = (2 * N2) * (idx / (2 * N2) + 1) := by nlinarith
      have hdiv : (idx + 1) / (2 * N2) = idx / (2 * N2) + 1 := by rw [hidx1, Nat.mul_div_right _ h2N2]
      have hmod : (idx + 1) % (2 * N2) = 0 := by rw [hidx1, Nat.mul_mod_right]
      rw [hdiv, hmod]
      split_ifs at h1 with hlt1 heq1
      · rw [if_pos (by omega)]
      · rw [if_pos (by omega)]
    · have hidx1 : idx + 1 = (2 * N2) * (idx / (2 * N2)) + (idx % (2 * N2) + 1) := by omega
      have hlt_r : idx % (2 * N2) + 1 < 2 * N2 := by omega
      have hdiv : (idx + 1) / (2 * N2) = idx / (2 * N2) := by
        rw [hidx1, Nat.mul_add_div h2N2, Nat.div_eq_of_lt hlt_r, add_zero]
      have hmod : (idx + 1) % (2 * N2) = idx % (2 * N2) + 1 := by
        rw [hidx1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_r]
      rw [hdiv, hmod]
      split_ifs at h1 with hlt1 heq1
      · rw [if_pos hlt1]
      · rw [if_neg hlt1, if_pos heq1]
        -- Show `stageFn u x = true → stageFn (u + 1) x = true` for `u + 1 < 2 * N2`!
        let u := idx % (2 * N2)
        have hu_lt : u + 1 < 2 * N2 := by
          have := Nat.mod_lt idx h2N2; omega
        dsimp only [stageFn] at h1 ⊢
        by_cases hev : u % 2 = 0
        · have hodd : (u + 1) % 2 ≠ 0 := by omega
          have hdiv_eq : (u + 1) / 2 = u / 2 := by omega
          rw [if_pos hev] at h1; rw [if_neg hodd, hdiv_eq]
          dsimp only [fChain] at h1; dsimp only [gChain]
          have hge : N2 - u / 2 ≤ hiVal x := of_decide_eq_true h1
          have hsub : N2 - 1 - u / 2 + 1 = N2 - u / 2 := by omega
          rw [hsub]; simp [hge]
        · have hev1 : (u + 1) % 2 = 0 := by omega
          have hdiv_eq : (u + 1) / 2 = u / 2 + 1 := by omega
          rw [if_neg hev] at h1; rw [if_pos hev1, hdiv_eq]
          dsimp only [gChain] at h1; dsimp only [fChain]
          rw [decide_eq_true_eq]
          have hsub : N2 - (u / 2 + 1) = N2 - 1 - u / 2 := by omega
          rw [hsub]
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
          rcases h1 with hge | ⟨heq, _⟩ <;> omega
  -- Even indices are AFFORDABLE (`jointPred n m b (chainU (2*k))`)!
  have heven_aff : ∀ k < m * N2, jointPred n m b (chainU (2 * k)) := by
    intro k hk
    have h2N2 : 0 < 2 * N2 := by dsimp only [N2]; positivity
    let s := (2 * k) / (2 * N2)
    let u := (2 * k) % (2 * N2)
    have huev : u % 2 = 0 := by
      have hdm := Nat.div_add_mod (2 * k) (2 * N2)
      have h2m : 2 * N2 * (2 * k / (2 * N2)) = 2 * (N2 * (2 * k / (2 * N2))) := by ring
      dsimp only [u]; omega
    rcases fChain_circuit n hn (N2 - u / 2) with ⟨D, hFD, hBD, hszD, outD, houtD⟩
    refine ⟨D, hFD, hBD, by omega,
      fun j => if j.val < s then ⟨n + 1, by omega⟩ else if j.val = s then outD else ⟨n, by omega⟩, ?_⟩
    intro j x
    dsimp only [chainU]
    split_ifs with hlt heq
    · rw [wires_input_getD D _ (n + 1) (by simp)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp : (List.ofFn x).length ≤ n + 1)]
    · rw [houtD x]; dsimp only [stageFn]; rw [if_pos huev]
    · rw [wires_input_getD D _ n (by simp)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp : (List.ofFn x).length ≤ n)]
  -- Odd indices are UNAFFORDABLE (`¬ jointPred n m b (chainU (2*k + 1))`)!
  have hodd_unaff : ∀ k < m * N2, ¬ jointPred n m b (chainU (2 * k + 1)) := by
    intro k hk hjoint
    rcases hjoint with ⟨D, hFD, hBD, hszD, tap, htap⟩
    have h2N2 : 0 < 2 * N2 := by dsimp only [N2]; positivity
    let s := (2 * k + 1) / (2 * N2)
    let u := (2 * k + 1) % (2 * N2)
    have hs_lt : s < m := by
      dsimp only [s]; rw [Nat.div_lt_iff_lt_mul h2N2]; linarith
    have hu_odd : u % 2 ≠ 0 := by
      have hdm := Nat.div_add_mod (2 * k + 1) (2 * N2)
      have h2m : 2 * N2 * ((2 * k + 1) / (2 * N2)) = 2 * (N2 * ((2 * k + 1) / (2 * N2))) := by ring
      dsimp only [u]; omega
    have hu_lt : u < 2 * N2 := Nat.mod_lt _ h2N2
    have ht_lt : N2 - 1 - u / 2 < 2 ^ (n - 2) := by dsimp only [N2]; omega
    have htap_s : ∀ x : Fin n → Bool, (D.wires (List.ofFn x ++ [false, true])).getD (tap ⟨s, hs_lt⟩).val false =
        gChain n hn (N2 - 1 - u / 2) x := by
      intro x
      have h1 := htap ⟨s, hs_lt⟩ x
      dsimp only [chainU] at h1
      change _ = (if s < s then true else if s = s then stageFn u x else false) at h1
      simp only [lt_irrefl, ↓reduceIte] at h1
      dsimp only [stageFn] at h1
      rw [if_neg hu_odd] at h1
      exact h1
    have hneq : n = (n - 2) + 2 := by omega
    have hge4 : (n - 2) + 4 ≤ D.size := by
      have hBD' : ReadsBack ((n - 2) + 2 + 2) D := by
        have hnn : (n - 2) + 2 + 2 = n + 2 := by omega
        rw [hnn]; exact hBD
      have hD := gChain_size_ge (n - 2) (N2 - 1 - u / 2) ht_lt D hFD hBD'
        ⟨(tap ⟨s, hs_lt⟩).val, by have := (tap ⟨s, hs_lt⟩).isLt; omega⟩
        (fun x => by
          let x' : Fin n → Bool := fun i => x ⟨i.val, by omega⟩
          have hx_ofFn : List.ofFn x = List.ofFn x' := by
            apply List.ext_getElem
            · simp; omega
            · intro i h1 h2; simp only [List.getElem_ofFn, x']
          rw [hx_ofFn, htap_s x']
          dsimp only [gChain]
          have hhi_eq : hiVal x' = hiVal x := by
            dsimp only [hiVal]
            refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => Fin.ext (congrArg Fin.val h))
              (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
          rw [hhi_eq])
      exact hD
    omega
  -- Build the list `xs := (List.range (2 * m * N2)).map (fun idx => rawEnc n m (chainU idx))`!
  let L := m * N2
  let xs : List (List Bool) := (List.range (2 * L)).map (fun idx => rawEnc n m (chainU idx))
  have hxs_mono : isMonoChain (m * 2 ^ n + 2) xs := by
    have hgen : ∀ (start len : Nat), start + len ≤ 2 * L →
        isMonoChain (m * 2 ^ n + 2) ((List.range' start len).map (fun idx => rawEnc n m (chainU idx))) := by
      intro start len
      induction len generalizing start with
      | zero => intro _; trivial
      | succ len ih =>
        intro hle
        cases len with
        | zero =>
          simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, isMonoChain]
          exact rawEnc_len n m _
        | succ len' =>
          simp only [List.range'_succ, List.map_cons, isMonoChain]
          have hst_lt : start < m * (2 * N2) := by
            have h2L : 2 * L = m * (2 * N2) := by dsimp [L]; ring
            omega
          refine ⟨rawEnc_len n m _, rawEnc_mono n m _ _ (hmono_step start hst_lt),
                  ih (start + 1) (by omega)⟩
    -- Use List.range_eq_range'
    dsimp only [xs]
    rw [List.range_eq_range']
    exact hgen 0 (2 * L) (by omega)
  have hxs_consts : ∀ x ∈ xs, x.getD (m * 2 ^ n) false = false ∧ x.getD (m * 2 ^ n + 1) false = true := by
    intro x hx; rcases List.mem_map.mp hx with ⟨idx, _, rfl⟩; exact rawEnc_consts n m _
  have hdrops_ge : L ≤ chainDrops (fun x => (C.wires x).getD C.output false) xs := by
    have hgen : ∀ (a k : Nat), a + k ≤ L →
        k ≤ chainDrops (fun x => (C.wires x).getD C.output false)
          ((List.range' (2 * a) (2 * k)).map (fun idx => rawEnc n m (chainU idx))) := by
      intro a k
      induction k generalizing a with
      | zero => intro _; omega
      | succ k ih =>
        intro hle
        have hstep : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [hstep]
        simp only [List.range'_succ, List.map_cons, chainDrops]
        have hdrop1 : ((C.wires (rawEnc n m (chainU (2 * a)))).getD C.output false = true ∧
            (C.wires (rawEnc n m (chainU (2 * a + 1)))).getD C.output false = false) := by
          have h1 : (C.wires (rawEnc n m (chainU (2 * a)))).getD C.output false = true := by
            change C.eval (rawEnc n m (chainU (2 * a))) = true
            rw [hevC, @decide_eq_true_eq _ (Classical.propDecidable _)]; exact heven_aff a (by omega)
          have h2 : (C.wires (rawEnc n m (chainU (2 * a + 1)))).getD C.output false = false := by
            change C.eval (rawEnc n m (chainU (2 * a + 1))) = false
            rw [hevC, @decide_eq_false_iff_not _ (Classical.propDecidable _)]; exact hodd_unaff a (by omega)
          exact ⟨h1, h2⟩
        rw [if_pos hdrop1]
        have htail := ih (a + 1) (by omega)
        have h2a : 2 * a + 1 + 1 = 2 * (a + 1) := by omega
        rw [h2a]
        cases k with
        | zero => omega
        | succ k' =>
          have hk' : 2 * (k' + 1) = (2 * k' + 1) + 1 := by ring
          rw [hk'] at htail ⊢
          simp only [List.range'_succ, List.map_cons, chainDrops] at htail ⊢
          split_ifs at htail ⊢ <;> omega
    dsimp only [xs]
    rw [List.range_eq_range']
    simpa using hgen 0 L (by omega)
  have hlt := markov_lower_bound (m * 2 ^ n) C hFC hBC xs hxs_mono hxs_consts C.output houtC
  have hpow_le : 2 ^ ((n - 2) + Nat.log2 m) ≤ L := by
    dsimp only [L, N2]
    rw [pow_add, Nat.mul_comm (2 ^ (n - 2))]
    exact Nat.mul_le_mul_right (2 ^ (n - 2)) (Nat.log2_self_le (by omega))
  have hlt_pow : 2 ^ ((n - 2) + Nat.log2 m) < 2 ^ notCount C := by omega
  have hlt_exp : (n - 2) + Nat.log2 m < notCount C :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt_pow
  omega

end PEqualNP.Outside.L_lib_2401

theorem PEqualNP.Outside.L_lib_2401 :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    ∀ (n m b : Nat), 2 ≤ n → 0 < m → n ≤ b → b ≤ n+1 →
      let joint := fun (w t s : Nat) (U : Fin t → (Fin w → Bool) → Bool) =>
        ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.FanInTwo D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (w+2) D ∧
          D.size ≤ s ∧ ∃ tap : Fin t → Fin (w+2+D.size), ∀ j x,
            (D.wires (List.ofFn x ++ [false,true])).getD (tap j).val false = U j x
      let K := 2^n
      let raw := fun (U : Fin m → (Fin n → Bool) → Bool) =>
        (List.ofFn (fun j : Fin m => List.ofFn (fun r : Fin K =>
          U j (fun i => r.val.testBit i.val)))).flatten ++ [false,true]
      let computes := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
        PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (m*K+2) C ∧
        C.output < m*K+2+C.size ∧ ∀ U, C.eval (raw U) = decide (joint n m b U)
      (∀ C, computes C → (n-1) + Nat.log2 m ≤ PEqualNP.NotBracket.notCount C) ∧
        ∃ C, computes C ∧ PEqualNP.NotBracket.notCount C ≤ (n-1) + Nat.clog 2 m := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  intro n m b hn hm hnb hbn1 joint K raw computes
  constructor
  · intro C hC
    exact PEqualNP.Outside.L_lib_2401.main_lower_bound n m b hn hm hnb hbn1 C hC.1 hC.2.1 hC.2.2.1 hC.2.2.2
  · rcases PEqualNP.Outside.L_lib_2401.main_upper_bound n m b hn hm hnb with ⟨C, hF, hB, hout, hev, hnc⟩
    exact ⟨C, ⟨hF, hB, hout, hev⟩, hnc⟩
