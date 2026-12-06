import PEqualNP.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Dedup

namespace PEqualNP.Outside.L_meta_25772

open PEqualNP.CircuitLowerBounds PEqualNP.SyntacticFold PEqualNP.FoldExtra

private lemma getD_append_left_val (l r : List Val) {i : ℕ} (hi : i < l.length) (d : Val) :
    (l ++ r).getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_append_right_val (l : List Val) (v d : Val) :
    (l ++ [v]).getD l.length d = v := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl l.length),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private lemma getD_append_left_gate (l r : List Gate) {i : ℕ} (hi : i < l.length) (d : Gate) :
    (l ++ r).getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_append_right_gate (l : List Gate) (g d : Gate) :
    (l ++ [g]).getD l.length d = g := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl l.length),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private lemma mem_wiresOf_iff {rs : List Val} {x : ℕ} :
    x ∈ wiresOf rs ↔ Val.wire x ∈ rs := by
  unfold wiresOf
  rw [List.mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨v, hv, hxv⟩
    cases v with
    | const b => simp [Val.wireOf] at hxv
    | wire u =>
      simp only [Val.wireOf, Option.some.injEq] at hxv
      subst hxv; exact hv
  · intro hx
    exact ⟨Val.wire x, hx, rfl⟩

private lemma simpGate_val_wire {op : GateOp} {rs : List Val} {x : ℕ}
    (hop : op = GateOp.and ∨ op = GateOp.or)
    (h : simpGate op rs = Step.val (Val.wire x)) :
    Val.wire x ∈ rs := by
  rcases hop with rfl | rfl
  · simp only [simpGate] at h
    split_ifs at h with hf
    · cases h
    · cases hw : wiresOf rs with
      | nil => rw [hw] at h; cases h
      | cons u rest =>
        cases rest with
        | nil =>
          rw [hw] at h
          cases h
          exact mem_wiresOf_iff.mp (by rw [hw]; exact List.mem_cons_self)
        | cons u2 rest2 => rw [hw] at h; cases h
  · simp only [simpGate] at h
    split_ifs at h with ht
    · cases h
    · cases hw : wiresOf rs with
      | nil => rw [hw] at h; cases h
      | cons u rest =>
        cases rest with
        | nil =>
          rw [hw] at h
          cases h
          exact mem_wiresOf_iff.mp (by rw [hw]; exact List.mem_cons_self)
        | cons u2 rest2 => rw [hw] at h; cases h

private lemma simpGate_keep_inputs {op op' : GateOp} {rs : List Val} {ws : List ℕ}
    (hop : op = GateOp.and ∨ op = GateOp.or)
    (h : simpGate op rs = Step.keep op' ws) :
    ws = wiresOf rs := by
  rcases hop with rfl | rfl
  · simp only [simpGate] at h
    by_cases hf : Val.const false ∈ rs
    · simp [hf] at h
    · simp only [hf, ↓reduceIte] at h
      cases hw : wiresOf rs with
      | nil => rw [hw] at h; cases h
      | cons u rest =>
        cases rest with
        | nil => rw [hw] at h; cases h
        | cons u2 rest2 =>
          rw [hw] at h
          cases h
          rfl
  · simp only [simpGate] at h
    by_cases ht : Val.const true ∈ rs
    · simp [ht] at h
    · simp only [ht, ↓reduceIte] at h
      cases hw : wiresOf rs with
      | nil => rw [hw] at h; cases h
      | cons u rest =>
        cases rest with
        | nil => rw [hw] at h; cases h
        | cons u2 rest2 =>
          rw [hw] at h
          cases h
          rfl

private lemma pass_inv (N : ℕ) (Z : Finset ℕ) (C : Circuit)
    (hgs : ∀ j < C.gates.length,
      ((C.gates.getD j ⟨GateOp.or, []⟩).op = GateOp.and ∨
        (C.gates.getD j ⟨GateOp.or, []⟩).op = GateOp.or) ∧
      ∀ i ∈ (C.gates.getD j ⟨GateOp.or, []⟩).inputs, i < N + j) :
    let st := pass N (zeroing Z) C
    st.2.length = N + C.gates.length ∧
    (∀ i < N, st.2.getD i (Val.const false) = if i ∈ Z then Val.const false else Val.wire i) ∧
    (∀ w < N + C.gates.length, ∀ x, st.2.getD w (Val.const false) = Val.wire x →
      x < N + st.1.length ∧ (x < N → x ∉ Z)) ∧
    (∀ j < st.1.length, ∃ g < C.gates.length,
      st.2.getD (N + g) (Val.const false) = Val.wire (N + j) ∧
      (∀ x ∈ (st.1.getD j ⟨GateOp.or, []⟩).inputs,
        x < N + j ∧ ∃ a ∈ (C.gates.getD g ⟨GateOp.or, []⟩).inputs,
          st.2.getD a (Val.const false) = Val.wire x) ∧
      (∀ g' < C.gates.length, g' ≠ g →
        st.2.getD (N + g') (Val.const false) = Val.wire (N + j) →
        ∃ a ∈ (C.gates.getD g' ⟨GateOp.or, []⟩).inputs,
          st.2.getD a (Val.const false) = Val.wire (N + j))) ∧
    (∀ x < N, ∀ g' < C.gates.length,
      st.2.getD (N + g') (Val.const false) = Val.wire x →
      ∃ a ∈ (C.gates.getD g' ⟨GateOp.or, []⟩).inputs,
        st.2.getD a (Val.const false) = Val.wire x) := by
  have hmain : ∀ (gs : List Gate),
      (∀ j < gs.length,
        ((gs.getD j ⟨GateOp.or, []⟩).op = GateOp.and ∨
          (gs.getD j ⟨GateOp.or, []⟩).op = GateOp.or) ∧
        ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < N + j) →
      let st := gs.foldl (passStep N) ([], initVals N (zeroing Z))
      st.2.length = N + gs.length ∧
      (∀ i < N, st.2.getD i (Val.const false) = if i ∈ Z then Val.const false else Val.wire i) ∧
      (∀ w < N + gs.length, ∀ x, st.2.getD w (Val.const false) = Val.wire x →
        x < N + st.1.length ∧ (x < N → x ∉ Z)) ∧
      (∀ j < st.1.length, ∃ g < gs.length,
        st.2.getD (N + g) (Val.const false) = Val.wire (N + j) ∧
        (∀ x ∈ (st.1.getD j ⟨GateOp.or, []⟩).inputs,
          x < N + j ∧ ∃ a ∈ (gs.getD g ⟨GateOp.or, []⟩).inputs,
            st.2.getD a (Val.const false) = Val.wire x) ∧
        (∀ g' < gs.length, g' ≠ g →
          st.2.getD (N + g') (Val.const false) = Val.wire (N + j) →
          ∃ a ∈ (gs.getD g' ⟨GateOp.or, []⟩).inputs,
            st.2.getD a (Val.const false) = Val.wire (N + j))) ∧
      (∀ x < N, ∀ g' < gs.length,
        st.2.getD (N + g') (Val.const false) = Val.wire x →
        ∃ a ∈ (gs.getD g' ⟨GateOp.or, []⟩).inputs,
          st.2.getD a (Val.const false) = Val.wire x) := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil =>
      intro _
      refine ⟨by simp [initVals], ?_, ?_, ?_, ?_⟩
      · intro i hi
        simp only [List.foldl_nil, initVals, zeroing, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
        by_cases hZ : i ∈ Z <;> simp [hZ]
      · intro w hw x hwx
        simp only [List.length_nil, Nat.add_zero] at hw
        simp only [List.foldl_nil, initVals, zeroing, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range hw, Option.map_some, Option.getD_some] at hwx
        by_cases hZ : w ∈ Z
        · simp [hZ] at hwx
        · simp only [hZ, ↓reduceIte, Val.wire.injEq] at hwx
          subst hwx
          exact ⟨by simp [hw], fun _ => hZ⟩
      · intro j hj; simp at hj
      · intro _ _ g' hg'; simp at hg'
    | append_singleton gs g ih =>
      intro hall
      have hpre : ∀ j < gs.length,
          ((gs.getD j ⟨GateOp.or, []⟩).op = GateOp.and ∨
            (gs.getD j ⟨GateOp.or, []⟩).op = GateOp.or) ∧
          ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < N + j := by
        intro j hj
        have h := hall j (by simp only [List.length_append, List.length_singleton]; omega)
        rwa [getD_append_left_gate gs [g] hj] at h
      have hlast := hall gs.length (by simp)
      rw [getD_append_right_gate gs g] at hlast
      rcases hlast with ⟨hg_op, hg_in⟩
      obtain ⟨hlen, hinit, hbound, hcreat, hinput_pass⟩ := ih hpre
      set st0 := gs.foldl (passStep N) ([], initVals N (zeroing Z))
      have hfold : (gs ++ [g]).foldl (passStep N) ([], initVals N (zeroing Z)) =
          passStep N st0 g := by
        rw [List.foldl_append]; rfl
      rw [hfold]
      set rs := g.inputs.map (fun i => st0.2.getD i (Val.const false))
      unfold passStep
      cases hsg : simpGate g.op rs with
      | val v =>
        have hlen' : (st0.2 ++ [v]).length = N + (gs ++ [g]).length := by
          simp only [List.length_append, List.length_singleton, hlen]; omega
        have hget_lt : ∀ w < N + gs.length,
            (st0.2 ++ [v]).getD w (Val.const false) = st0.2.getD w (Val.const false) := fun w hw =>
          getD_append_left_val st0.2 [v] (by omega) _
        have hget_eq : (st0.2 ++ [v]).getD (N + gs.length) (Val.const false) = v := by
          rw [← hlen]; exact getD_append_right_val st0.2 v _
        refine ⟨hlen', ?_, ?_, ?_, ?_⟩
        · intro i hi; rw [hget_lt i (by omega)]; exact hinit i hi
        · intro w hw x hwx
          simp only [List.length_append, List.length_singleton] at hw
          by_cases hlt : w < N + gs.length
          · rw [hget_lt w hlt] at hwx; exact hbound w hlt x hwx
          · have hweq : w = N + gs.length := by omega
            subst hweq
            rw [hget_eq] at hwx
            subst hwx
            have hmem := simpGate_val_wire hg_op hsg
            simp only [rs, List.mem_map] at hmem
            rcases hmem with ⟨a, ha, hav⟩
            exact hbound a (hg_in a ha) x hav
        · intro j hj
          rcases hcreat j hj with ⟨g0, hg0, hg0v, hg0in, hg0other⟩
          refine ⟨g0, by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_, ?_⟩
          · rw [hget_lt (N + g0) (by omega)]; exact hg0v
          · intro x hx
            rcases hg0in x hx with ⟨hxlt, a, ha, hav⟩
            refine ⟨hxlt, a, ?_, ?_⟩
            · rwa [getD_append_left_gate gs [g] hg0]
            · have ha_lt : a < N + g0 := (hpre g0 hg0).2 a ha
              rw [hget_lt a (by omega)]; exact hav
          · intro g' hg' hne hg'v
            simp only [List.length_append, List.length_singleton] at hg'
            by_cases hlt : g' < gs.length
            · rw [hget_lt (N + g') (by omega)] at hg'v
              rcases hg0other g' hlt hne hg'v with ⟨a, ha, hav⟩
              refine ⟨a, ?_, ?_⟩
              · rwa [getD_append_left_gate gs [g] hlt]
              · have ha_lt : a < N + g' := (hpre g' hlt).2 a ha
                rw [hget_lt a (by omega)]; exact hav
            · have hg'eq : g' = gs.length := by omega
              subst hg'eq
              rw [hget_eq] at hg'v
              subst hg'v
              have hmem := simpGate_val_wire hg_op hsg
              simp only [rs, List.mem_map] at hmem
              rcases hmem with ⟨a, ha, hav⟩
              refine ⟨a, ?_, ?_⟩
              · rw [getD_append_right_gate gs g]; exact ha
              · rw [hget_lt a (hg_in a ha)]; exact hav
        · intro x hx g' hg' hg'v
          simp only [List.length_append, List.length_singleton] at hg'
          by_cases hlt : g' < gs.length
          · rw [hget_lt (N + g') (by omega)] at hg'v
            rcases hinput_pass x hx g' hlt hg'v with ⟨a, ha, hav⟩
            refine ⟨a, ?_, ?_⟩
            · rwa [getD_append_left_gate gs [g] hlt]
            · have ha_lt : a < N + g' := (hpre g' hlt).2 a ha
              rw [hget_lt a (by omega)]; exact hav
          · have hg'eq : g' = gs.length := by omega
            subst hg'eq
            rw [hget_eq] at hg'v
            subst hg'v
            have hmem := simpGate_val_wire hg_op hsg
            simp only [rs, List.mem_map] at hmem
            rcases hmem with ⟨a, ha, hav⟩
            refine ⟨a, ?_, ?_⟩
            · rw [getD_append_right_gate gs g]; exact ha
            · rw [hget_lt a (hg_in a ha)]; exact hav
      | keep op' ws =>
        have hws : ws = wiresOf rs := simpGate_keep_inputs hg_op hsg
        have hlen' : (st0.2 ++ [Val.wire (N + st0.1.length)]).length = N + (gs ++ [g]).length := by
          simp only [List.length_append, List.length_singleton, hlen]; omega
        have hget_lt : ∀ w < N + gs.length,
            (st0.2 ++ [Val.wire (N + st0.1.length)]).getD w (Val.const false) =
              st0.2.getD w (Val.const false) := fun w hw =>
          getD_append_left_val st0.2 _ (by omega) _
        have hget_eq : (st0.2 ++ [Val.wire (N + st0.1.length)]).getD (N + gs.length) (Val.const false) =
            Val.wire (N + st0.1.length) := by
          rw [← hlen]; exact getD_append_right_val st0.2 _ _
        refine ⟨hlen', ?_, ?_, ?_, ?_⟩
        · intro i hi; rw [hget_lt i (by omega)]; exact hinit i hi
        · intro w hw x hwx
          simp only [List.length_append, List.length_singleton] at hw ⊢
          by_cases hlt : w < N + gs.length
          · rw [hget_lt w hlt] at hwx
            rcases hbound w hlt x hwx with ⟨hx1, hx2⟩
            exact ⟨by omega, hx2⟩
          · have hweq : w = N + gs.length := by omega
            subst hweq
            rw [hget_eq] at hwx
            cases hwx
            exact ⟨by omega, fun h => by omega⟩
        · intro j hj
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hjlt : j < st0.1.length
          · rcases hcreat j hjlt with ⟨g0, hg0, hg0v, hg0in, hg0other⟩
            refine ⟨g0, by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_, ?_⟩
            · rw [hget_lt (N + g0) (by omega)]; exact hg0v
            · intro x hx
              rw [getD_append_left_gate st0.1 _ hjlt] at hx
              rcases hg0in x hx with ⟨hxlt, a, ha, hav⟩
              refine ⟨hxlt, a, ?_, ?_⟩
              · rwa [getD_append_left_gate gs [g] hg0]
              · have ha_lt : a < N + g0 := (hpre g0 hg0).2 a ha
                rw [hget_lt a (by omega)]; exact hav
            · intro g' hg' hne hg'v
              simp only [List.length_append, List.length_singleton] at hg'
              by_cases hlt : g' < gs.length
              · rw [hget_lt (N + g') (by omega)] at hg'v
                rcases hg0other g' hlt hne hg'v with ⟨a, ha, hav⟩
                refine ⟨a, ?_, ?_⟩
                · rwa [getD_append_left_gate gs [g] hlt]
                · have ha_lt : a < N + g' := (hpre g' hlt).2 a ha
                  rw [hget_lt a (by omega)]; exact hav
              · have hg'eq : g' = gs.length := by omega
                subst hg'eq
                rw [hget_eq] at hg'v
                injection hg'v with heq; omega
          · have hjeq : j = st0.1.length := by omega
            subst hjeq
            refine ⟨gs.length, by simp, hget_eq, ?_, ?_⟩
            · intro x hx
              rw [getD_append_right_gate st0.1 ⟨op', ws⟩] at hx
              simp only at hx
              rw [hws, mem_wiresOf_iff] at hx
              simp only [rs, List.mem_map] at hx
              rcases hx with ⟨a, ha, hav⟩
              have ha_lt : a < N + gs.length := hg_in a ha
              refine ⟨(hbound a ha_lt x hav).1, a, ?_, ?_⟩
              · rw [getD_append_right_gate gs g]; exact ha
              · rw [hget_lt a ha_lt]; exact hav
            · intro g' hg' hne hg'v
              simp only [List.length_append, List.length_singleton] at hg'
              have hlt : g' < gs.length := by omega
              rw [hget_lt (N + g') (by omega)] at hg'v
              have := (hbound (N + g') (by omega) (N + st0.1.length) hg'v).1
              omega
        · intro x hx g' hg' hg'v
          simp only [List.length_append, List.length_singleton] at hg'
          by_cases hlt : g' < gs.length
          · rw [hget_lt (N + g') (by omega)] at hg'v
            rcases hinput_pass x hx g' hlt hg'v with ⟨a, ha, hav⟩
            refine ⟨a, ?_, ?_⟩
            · rwa [getD_append_left_gate gs [g] hlt]
            · have ha_lt : a < N + g' := (hpre g' hlt).2 a ha
              rw [hget_lt a (by omega)]; exact hav
          · have hg'eq : g' = gs.length := by omega
            subst hg'eq
            rw [hget_eq] at hg'v
            cases hg'v; omega
  exact hmain C.gates hgs

private lemma renum_strictMono (N : ℕ) (keep : ℕ → Bool) {x y : ℕ}
    (hx : x < N ∨ (N ≤ x ∧ keep (x - N) = true))
    (hxy : x < y) :
    renum N keep x < renum N keep y := by
  unfold renum
  by_cases h1 : x < N
  · rw [if_pos h1]
    by_cases h2 : y < N
    · rw [if_pos h2]; exact hxy
    · rw [if_neg h2]; omega
  · have hxN : N ≤ x := Nat.not_lt.mp h1
    have hyN : ¬ y < N := by omega
    rw [if_neg h1, if_neg hyN]
    have hkx : keep (x - N) = true := by
      rcases hx with h | ⟨_, hk⟩
      · omega
      · exact hk
    have hsub : x - N < y - N := by omega
    have hsplit : List.range (y - N) =
        List.range (x - N) ++ [x - N] ++ (List.range (y - N - (x - N) - 1)).map (fun t => (x - N) + 1 + t) := by
      have h1 : y - N = (x - N + 1) + (y - N - (x - N) - 1) := by omega
      conv_lhs => rw [h1, List.range_add, List.range_succ]
    rw [hsplit, List.filter_append, List.filter_append, List.length_append, List.length_append]
    have h1' : ([x - N].filter keep).length = 1 := by simp [hkx]
    omega

private lemma coneStep_mono (N : ℕ) (gs : List Gate) (js : List ℕ) (need : Finset ℕ) :
    need ⊆ js.foldl (fun acc j =>
      if N + j ∈ acc then acc ∪ (gs.getD j ⟨GateOp.or, []⟩).inputs.toFinset else acc) need := by
  induction js generalizing need with
  | nil => exact Finset.Subset.refl _
  | cons j js ih =>
    simp only [List.foldl_cons]
    have h1 : need ⊆ (if N + j ∈ need then need ∪ (gs.getD j ⟨GateOp.or, []⟩).inputs.toFinset else need) := by
      split_ifs
      · exact Finset.subset_union_left
      · exact Finset.Subset.refl _
    exact Finset.Subset.trans h1 (ih _)

private lemma coneWires_closed (N : ℕ) (gs : List Gate) (outs : List Val)
    (hback : ∀ j < gs.length, ∀ x ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, x < N + j) :
    ∀ j < gs.length, N + j ∈ coneWires N gs outs →
      ∀ x ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, x ∈ coneWires N gs outs := by
  set step : Finset ℕ → ℕ → Finset ℕ := fun acc k =>
    if N + k ∈ acc then acc ∪ (gs.getD k ⟨GateOp.or, []⟩).inputs.toFinset else acc
  have hno_add_ge : ∀ (js : List ℕ) (need : Finset ℕ) (j : ℕ),
      (∀ k ∈ js, k < j) → (∀ k ∈ js, k < gs.length) →
      (N + j ∈ js.foldl step need ↔ N + j ∈ need) := by
    intro js
    induction js with
    | nil => intro need j _ _; rfl
    | cons k js ih =>
      intro need j hlt hlen
      simp only [List.foldl_cons]
      rw [ih _ j (fun m hm => hlt m (List.mem_cons_of_mem k hm))
        (fun m hm => hlen m (List.mem_cons_of_mem k hm))]
      simp only [step]
      split_ifs with hk
      · simp only [Finset.mem_union, List.mem_toFinset]
        constructor
        · rintro (h | h)
          · exact h
          · have := hback k (hlen k List.mem_cons_self) (N + j) h
            have := hlt k List.mem_cons_self
            omega
        · exact Or.inl
      · rfl
  intro j hj hj_in x hx
  have hsplit : (List.range gs.length).reverse =
      ((List.range (gs.length - j - 1)).map (fun t => j + 1 + t)).reverse ++
        [j] ++ (List.range j).reverse := by
    have h1 : gs.length = (j + 1) + (gs.length - j - 1) := by omega
    conv_lhs => rw [h1, List.range_add, List.range_succ]
    simp [List.reverse_append, List.append_assoc]
  unfold coneWires at hj_in ⊢
  change N + j ∈ (List.range gs.length).reverse.foldl step (outWires outs) at hj_in
  change x ∈ (List.range gs.length).reverse.foldl step (outWires outs)
  rw [hsplit, List.foldl_append, List.foldl_append] at hj_in ⊢
  set pre := (((List.range (gs.length - j - 1)).map (fun t => j + 1 + t)).reverse).foldl step (outWires outs)
  have hlt_rev : ∀ k ∈ (List.range j).reverse, k < j := by
    intro k hk; simp at hk; exact hk
  have hlen_rev : ∀ k ∈ (List.range j).reverse, k < gs.length := by
    intro k hk; simp at hk; omega
  rw [hno_add_ge (List.range j).reverse (List.foldl step pre [j]) j hlt_rev hlen_rev] at hj_in
  simp only [List.foldl_cons, List.foldl_nil] at hj_in ⊢
  have hpre_in : N + j ∈ pre := by
    simp only [step] at hj_in
    split_ifs at hj_in with h
    · exact h
    · exact hj_in
  have hx_step : x ∈ step pre j := by
    simp only [step, if_pos hpre_in, Finset.mem_union, List.mem_toFinset]
    exact Or.inr hx
  exact coneStep_mono N gs (List.range j).reverse (step pre j) hx_step

private lemma list_filter_len_eq_card_range (gs : List Gate) (p : Gate → Bool) :
    (gs.filter p).length =
      ((Finset.range gs.length).filter (fun j => p (gs.getD j ⟨GateOp.or, []⟩) = true)).card := by
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.filter_append, List.length_append, ih, List.length_append, List.length_singleton,
      Finset.range_add_one, Finset.filter_insert]
    have hnot : gs.length ∉ (Finset.range gs.length).filter
        (fun j => p ((gs ++ [g]).getD j ⟨GateOp.or, []⟩) = true) := by
      simp
    have hcong : (Finset.range gs.length).filter
        (fun j => p ((gs ++ [g]).getD j ⟨GateOp.or, []⟩) = true) =
        (Finset.range gs.length).filter (fun j => p (gs.getD j ⟨GateOp.or, []⟩) = true) := by
      apply Finset.filter_congr
      intro j hj
      rw [Finset.mem_range] at hj
      rw [getD_append_left_gate gs [g] hj]
    rw [getD_append_right_gate gs g]
    cases hp : p g
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil,
        List.length_nil, Nat.add_zero, hcong]
    · simp only [hp, ↓reduceIte, List.filter_cons, List.filter_nil, List.length_singleton, hcong]
      rw [Finset.card_insert_of_notMem (by simp)]

private lemma group_pay :
∀ (N : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (Z : Finset ℕ),
  PEqualNP.FoldExtra.IsFolded N C →
  let rho := PEqualNP.FoldExtra.zeroing Z
  let F := PEqualNP.SyntacticFold.fold N rho C [C.output]
  PEqualNP.FoldExtra.foldedOut F ≠ none →
  let core := PEqualNP.SyntacticFold.foldCore N rho C [C.output]
  let cone := PEqualNP.SyntacticFold.coneWires N core.gates core.outs
  let dead := N + F.gates.length
  let values := (PEqualNP.SyntacticFold.pass N rho C).2
  let label := fun w =>
    if PEqualNP.FoldExtra.BecomesZero N Z C w then dead else
      ((values.getD w (PEqualNP.SyntacticFold.Val.const false)).wireOf).elim dead
        (fun u => if u < N ∨ u ∈ cone then
          PEqualNP.SyntacticFold.renum N (fun j => decide (N + j ∈ cone)) u else dead)
  ∀ u < dead,
    let group := (Finset.range (N + C.gates.length)).filter (fun w => label w = u)
    group.card + PEqualNP.FoldExtra.readers F.gates (PEqualNP.FoldExtra.foldedOut F) u ≤
      (∑ w ∈ group, PEqualNP.FoldExtra.readers C.gates (some C.output) w) + 1 := by
  intro N C Z hFold rho F hOut core cone dead values label u hu group
  rcases hFold with ⟨hCout_lt, hgates⟩
  have hgs_inv : ∀ j < C.gates.length,
      ((C.gates.getD j ⟨GateOp.or, []⟩).op = GateOp.and ∨
        (C.gates.getD j ⟨GateOp.or, []⟩).op = GateOp.or) ∧
      ∀ i ∈ (C.gates.getD j ⟨GateOp.or, []⟩).inputs, i < N + j := fun j hj =>
    ⟨(hgates j hj).1, (hgates j hj).2.2.2.1⟩
  obtain ⟨hvlen, hvinit, hvbound, hvcreat, hvinput⟩ := pass_inv N Z C hgs_inv
  set keep : ℕ → Bool := fun j => decide (N + j ∈ cone)
  have hcore_back : ∀ j < core.gates.length, ∀ x ∈ (core.gates.getD j ⟨GateOp.or, []⟩).inputs, x < N + j := by
    intro j hj x hx
    rcases hvcreat j hj with ⟨g, _, _, hgin, _⟩
    exact (hgin x hx).1
  have hcone_cl : ∀ j < core.gates.length, N + j ∈ cone →
      ∀ x ∈ (core.gates.getD j ⟨GateOp.or, []⟩).inputs, x ∈ cone :=
    coneWires_closed N core.gates core.outs hcore_back
  have hkeep_ok : ∀ x, x < N ∨ x ∈ cone → x < N ∨ (N ≤ x ∧ keep (x - N) = true) := by
    intro x hx
    by_cases hlt : x < N
    · exact Or.inl hlt
    · rcases hx with h | h
      · omega
      · right
        refine ⟨by omega, ?_⟩
        simp only [keep, decide_eq_true_eq]
        have : N + (x - N) = x := by omega
        rwa [this]
  have hren_inj : ∀ x y, (x < N ∨ x ∈ cone) → (y < N ∨ y ∈ cone) →
      renum N keep x = renum N keep y → x = y := by
    intro x y hx hy heq
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact absurd heq (Nat.ne_of_lt (renum_strictMono N keep (hkeep_ok x hx) hlt))
    · rfl
    · exact absurd heq.symm (Nat.ne_of_lt (renum_strictMono N keep (hkeep_ok y hy) hgt))
  -- Any w in group has a unique pre-prune wire x with x < N ∨ x ∈ cone and renum N keep x = u
  have hmem_group : ∀ w ∈ group,
      w < N + C.gates.length ∧ ¬ BecomesZero N Z C w ∧
      ∃ x, values.getD w (Val.const false) = Val.wire x ∧
        (x < N ∨ x ∈ cone) ∧ renum N keep x = u := by
    intro w hw
    simp only [group, Finset.mem_filter, Finset.mem_range] at hw
    rcases hw with ⟨hw_lt, hlab⟩
    have hnbz : ¬ BecomesZero N Z C w := by
      intro hbz
      have : label w = dead := by simp [label, hbz]
      omega
    have hlab' : ((values.getD w (Val.const false)).wireOf).elim dead
        (fun x => if x < N ∨ x ∈ cone then renum N keep x else dead) = u := by
      simpa [label, hnbz] using hlab
    cases hv : values.getD w (Val.const false) with
    | const b =>
      rw [hv] at hlab'
      simp [Val.wireOf] at hlab'
      omega
    | wire x =>
      rw [hv] at hlab'
      simp only [Val.wireOf, Option.elim_some] at hlab'
      by_cases hxc : x < N ∨ x ∈ cone
      · rw [if_pos hxc] at hlab'
        exact ⟨hw_lt, hnbz, x, rfl, hxc, hlab'⟩
      · rw [if_neg hxc] at hlab'; omega
  have hto_group : ∀ w < N + C.gates.length, ∀ x,
      values.getD w (Val.const false) = Val.wire x →
      (x < N ∨ x ∈ cone) → renum N keep x = u → w ∈ group := by
    intro w hw x hvx hxc hren
    have hnbz : ¬ BecomesZero N Z C w := by
      rintro (⟨hwN, hwZ⟩ | ⟨hNw, hvf⟩)
      · have := hvinit w hwN
        rw [if_pos hwZ] at this
        rw [hvx] at this; cases this
      · have hsame : values.getD w (Val.const true) = values.getD w (Val.const false) := by
          simp only [List.getD_eq_getElem?_getD]
          have hlt : w < values.length := by dsimp only [values, rho]; omega
          rw [List.getElem?_eq_getElem hlt]; rfl
        have hvf' : values.getD w (Val.const true) = Val.const false := hvf
        rw [hsame, hvx] at hvf'; cases hvf'
    simp only [group, Finset.mem_filter, Finset.mem_range]
    refine ⟨hw, ?_⟩
    simp only [label, if_neg hnbz, hvx, Val.wireOf, Option.elim_some, if_pos hxc]
    exact hren
  -- Define internal gates in group (non-creators reading an earlier member of group)
  set G_int : Finset ℕ := (Finset.range C.gates.length).filter (fun g =>
    N + g ∈ group ∧ ∃ a ∈ (C.gates.getD g ⟨GateOp.or, []⟩).inputs, a ∈ group)
  -- Define outer kept gates in core that survive pruning and read u in F
  set J_ext : Finset ℕ := (Finset.range core.gates.length).filter (fun j =>
    keep j = true ∧ u ∈ ((core.gates.getD j ⟨GateOp.or, []⟩).inputs.map (renum N keep)))
  -- Map each j ∈ J_ext to its unique creator gate g_j in C
  have hJ_creator : ∀ j ∈ J_ext, ∃ g < C.gates.length,
      values.getD (N + g) (Val.const false) = Val.wire (N + j) ∧
      N + g ∉ group ∧
      ∃ a ∈ (C.gates.getD g ⟨GateOp.or, []⟩).inputs, a ∈ group := by
    intro j hj
    simp only [J_ext, Finset.mem_filter, Finset.mem_range] at hj
    rcases hj with ⟨hj_lt, hkj, hu_in⟩
    have hj_cone : N + j ∈ cone := by simpa [keep] using hkj
    simp only [List.mem_map] at hu_in
    rcases hu_in with ⟨x, hx_in, hren_x⟩
    rcases hvcreat j hj_lt with ⟨g, hg_lt, hgv, hgin, _⟩
    rcases hgin x hx_in with ⟨hx_lt, a, ha_in, hav⟩
    have ha_lt : a < N + g := (hgs_inv g hg_lt).2 a ha_in
    have hx_cone : x ∈ cone := hcone_cl j hj_lt hj_cone x hx_in
    have ha_grp : a ∈ group := hto_group a (by omega) x hav (Or.inr hx_cone) hren_x
    have hng_not : N + g ∉ group := by
      intro hmem
      rcases hmem_group (N + g) hmem with ⟨_, _, y, hvy, hyc, hren_y⟩
      rw [hgv] at hvy; cases hvy
      have hlt_ren := renum_strictMono N keep (hkeep_ok x (Or.inr hx_cone)) hx_lt
      omega
    exact ⟨g, hg_lt, hgv, hng_not, a, ha_in, ha_grp⟩
  -- Pick creator function via Classical.choose
  let mkG : ℕ → ℕ := fun j =>
    if h : j < core.gates.length then Classical.choose (hvcreat j h) else 0
  have hmkG_spec : ∀ j (hj : j < core.gates.length),
      mkG j < C.gates.length ∧
      values.getD (N + mkG j) (Val.const false) = Val.wire (N + j) := fun j hj => by
    have hs := Classical.choose_spec (hvcreat j hj)
    refine ⟨?_, ?_⟩
    · simp only [mkG, dif_pos hj]; exact hs.1
    · simp only [mkG, dif_pos hj]; exact hs.2.1
  set G_ext : Finset ℕ := J_ext.image mkG
  have hG_ext_card : G_ext.card = J_ext.card := by
    apply Finset.card_image_of_injOn
    intro j1 hj1 j2 hj2 heq
    have h1 : j1 < core.gates.length := (Finset.mem_range.mp (Finset.mem_filter.mp hj1).1)
    have h2 : j2 < core.gates.length := (Finset.mem_range.mp (Finset.mem_filter.mp hj2).1)
    have hv1 := (hmkG_spec j1 h1).2
    have hv2 := (hmkG_spec j2 h2).2
    rw [heq] at hv1
    rw [hv1] at hv2
    injection hv2 with heq'; omega
  have hJ_ext_eq_F : J_ext.card = (F.gates.filter fun g => decide (u ∈ g.inputs)).length := by
    have hF_gates : F.gates = ((List.range core.gates.length).filter keep).map (fun j =>
        let g := core.gates.getD j ⟨GateOp.or, []⟩
        ⟨g.op, g.inputs.map (renum N keep)⟩) := rfl
    rw [hF_gates, List.filter_map, List.length_map, List.filter_filter]
    have hlen_f : ∀ (l : List ℕ) (p : ℕ → Bool), l.Nodup →
        (l.filter p).length = (l.toFinset.filter (fun j => p j = true)).card := by
      intro l p hnd
      rw [← List.toFinset_card_of_nodup (hnd.filter p)]
      congr 1
      ext j
      simp
    rw [hlen_f (List.range core.gates.length) _ List.nodup_range]
    congr 1
    ext j
    simp only [J_ext, Finset.mem_filter, List.mem_toFinset, List.mem_range, Finset.mem_range,
      Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
    tauto
  have hG_ext_props : ∀ g ∈ G_ext,
      g < C.gates.length ∧ N + g ∉ group ∧
      ∃ a ∈ (C.gates.getD g ⟨GateOp.or, []⟩).inputs, a ∈ group := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨j, hj, rfl⟩
    have hj_lt : j < core.gates.length := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    rcases hJ_creator j hj with ⟨g0, hg0_lt, hg0v, hg0_not, a, ha_in, ha_grp⟩
    have hmk_lt := (hmkG_spec j hj_lt).1
    have hmk_v := (hmkG_spec j hj_lt).2
    -- Note: mkG j might equal g0 (in fact it MUST equal g0 because creator is unique!)
    -- Actually check: both satisfy hvcreat's witness; if mkG j ≠ g0, wait: hvcreat gives g0 from Classical.choose directly!
    -- Even better: show mkG j = g0 directly from Classical.choose!
    have hgspec := Classical.choose_spec (hvcreat j hj_lt)
    have hmk_eq : mkG j = Classical.choose (hvcreat j hj_lt) := by simp [mkG, dif_pos hj_lt]
    -- Re-derive directly using Classical.choose (hvcreat j hj_lt):
    have hj_f := Finset.mem_filter.mp hj
    have hkj : keep j = true := hj_f.2.1
    have hj_cone : N + j ∈ cone := by simpa [keep] using hkj
    have hu_in := hj_f.2.2
    simp only [List.mem_map] at hu_in
    rcases hu_in with ⟨x, hx_in, hren_x⟩
    rcases hgspec.2.2.1 x hx_in with ⟨hx_lt, a', ha'_in, ha'v⟩
    have ha'_lt : a' < N + mkG j := (hgs_inv (mkG j) hmk_lt).2 a' (by rwa [hmk_eq])
    have hx_cone : x ∈ cone := hcone_cl j hj_lt hj_cone x hx_in
    have ha'_grp : a' ∈ group := hto_group a' (by omega) x ha'v (Or.inr hx_cone) hren_x
    have hng_not : N + mkG j ∉ group := by
      intro hmem
      rcases hmem_group (N + mkG j) hmem with ⟨_, _, y, hvy, hyc, hren_y⟩
      rw [hmk_v] at hvy; cases hvy
      have hlt_ren := renum_strictMono N keep (hkeep_ok x (Or.inr hx_cone)) hx_lt
      omega
    exact ⟨hmk_lt, hng_not, a', by rwa [hmk_eq], ha'_grp⟩
  have hdisj : Disjoint G_int G_ext := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    have h1 : N + g ∈ group := (Finset.mem_filter.mp hg1).2.1
    have h2 : N + g ∉ group := (hG_ext_props g hg2).2.1
    exact h2 h1
  -- Show group.card ≤ G_int.card + 1
  have hgrp_bound : group.card ≤ G_int.card + 1 := by
    by_cases hemp : group = ∅
    · rw [hemp]; simp
    · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨w0, hw0⟩
      rcases hmem_group w0 hw0 with ⟨_, _, x0, hvx0, hx0c, hren_x0⟩
      -- Every w ∈ group has values[w] = Val.wire x0!
      have hall_x0 : ∀ w ∈ group, values.getD w (Val.const false) = Val.wire x0 := by
        intro w hw
        rcases hmem_group w hw with ⟨_, _, x, hvx, hxc, hren_x⟩
        have hx_eq : x = x0 := hren_inj x x0 hxc hx0c (hren_x.trans hren_x0.symm)
        rwa [hx_eq] at hvx
      -- There is a single 'root' wire r0 such that every w ∈ group with w ≠ r0 has w = N + g with g ∈ G_int
      have hroot : ∃ r0 : ℕ, ∀ w ∈ group, w ≠ r0 → ∃ g ∈ G_int, w = N + g := by
        by_cases hx0N : x0 < N
        · refine ⟨x0, ?_⟩
          intro w hw hne
          have hw_lt : w < N + C.gates.length := (hmem_group w hw).1
          have hvw : values.getD w (Val.const false) = Val.wire x0 := hall_x0 w hw
          by_cases hwN : w < N
          · have hi := hvinit w hwN
            rw [hvw] at hi
            by_cases hZ : w ∈ Z
            · rw [if_pos hZ] at hi; cases hi
            · rw [if_neg hZ] at hi; injection hi with heq; exact absurd heq.symm hne
          · have hg_lt : w - N < C.gates.length := by omega
            have hweq : N + (w - N) = w := by omega
            rw [← hweq] at hvw
            rcases hvinput x0 hx0N (w - N) hg_lt hvw with ⟨a, ha_in, hav⟩
            have ha_lt : a < N + (w - N) := (hgs_inv (w - N) hg_lt).2 a ha_in
            have ha_grp : a ∈ group := hto_group a (by omega) x0 hav hx0c hren_x0
            refine ⟨w - N, ?_, hweq.symm⟩
            simp only [G_int, Finset.mem_filter, Finset.mem_range]
            exact ⟨hg_lt, by rwa [hweq], a, ha_in, ha_grp⟩
        · have hx0_lt : x0 < N + core.gates.length := by
            have := hvbound w0 (hmem_group w0 hw0).1 x0 hvx0
            exact this.1
          have hj_lt : x0 - N < core.gates.length := by omega
          have hx0_eq : N + (x0 - N) = x0 := by omega
          rcases hvcreat (x0 - N) hj_lt with ⟨g0, hg0_lt, _, _, hg0other⟩
          refine ⟨N + g0, ?_⟩
          intro w hw hne
          have hw_lt : w < N + C.gates.length := (hmem_group w hw).1
          have hvw : values.getD w (Val.const false) = Val.wire x0 := hall_x0 w hw
          by_cases hwN : w < N
          · have hi := hvinit w hwN
            rw [hvw] at hi
            by_cases hZ : w ∈ Z
            · rw [if_pos hZ] at hi; cases hi
            · rw [if_neg hZ] at hi; injection hi with heq; omega
          · have hg_lt : w - N < C.gates.length := by omega
            have hweq : N + (w - N) = w := by omega
            have hne' : w - N ≠ g0 := by omega
            rw [← hweq, ← hx0_eq] at hvw
            rcases hg0other (w - N) hg_lt hne' hvw with ⟨a, ha_in, hav⟩
            have ha_lt : a < N + (w - N) := (hgs_inv (w - N) hg_lt).2 a ha_in
            rw [hx0_eq] at hav
            have ha_grp : a ∈ group := hto_group a (by omega) x0 hav hx0c hren_x0
            refine ⟨w - N, ?_, hweq.symm⟩
            simp only [G_int, Finset.mem_filter, Finset.mem_range]
            exact ⟨hg_lt, by rwa [hweq], a, ha_in, ha_grp⟩
      rcases hroot with ⟨r0, hr0⟩
      have hsub : group.erase r0 ⊆ G_int.image (fun g => N + g) := by
        intro w hw
        rcases Finset.mem_erase.mp hw with ⟨hne, hwg⟩
        rcases hr0 w hwg hne with ⟨g, hg, rfl⟩
        exact Finset.mem_image_of_mem _ hg
      have hcard1 : (group.erase r0).card ≤ G_int.card := by
        calc (group.erase r0).card
            ≤ (G_int.image (fun g => N + g)).card := Finset.card_le_card hsub
          _ ≤ G_int.card := Finset.card_image_le
      have hcard2 : group.card ≤ (group.erase r0).card + 1 := by
        by_cases hmem : r0 ∈ group
        · have := Finset.card_erase_add_one hmem; omega
        · rw [Finset.erase_eq_of_notMem hmem]; omega
      omega
  -- Double count gate reads of group
  have hgate_reads : G_int.card + G_ext.card ≤
      ∑ w ∈ group, (C.gates.filter fun g => decide (w ∈ g.inputs)).length := by
    have hrew : ∑ w ∈ group, (C.gates.filter fun g => decide (w ∈ g.inputs)).length =
        ∑ w ∈ group, ((Finset.range C.gates.length).filter
          (fun j => decide (w ∈ (C.gates.getD j ⟨GateOp.or, []⟩).inputs) = true)).card := by
      apply Finset.sum_congr rfl
      intro w _
      exact list_filter_len_eq_card_range C.gates (fun g => decide (w ∈ g.inputs))
    rw [hrew]
    have hswap : ∑ w ∈ group, ((Finset.range C.gates.length).filter
          (fun j => decide (w ∈ (C.gates.getD j ⟨GateOp.or, []⟩).inputs) = true)).card =
        ∑ j ∈ Finset.range C.gates.length,
          (group.filter (fun w => w ∈ (C.gates.getD j ⟨GateOp.or, []⟩).inputs)).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro w _
      simp
    rw [hswap]
    have hsub_union : G_int ∪ G_ext ⊆ Finset.range C.gates.length := by
      intro g hg
      rcases Finset.mem_union.mp hg with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · exact Finset.mem_range.mpr (hG_ext_props g h2).1
    have hge1 : ∀ g ∈ G_int ∪ G_ext,
        1 ≤ (group.filter (fun w => w ∈ (C.gates.getD g ⟨GateOp.or, []⟩).inputs)).card := by
      intro g hg
      have hex : ∃ a ∈ (C.gates.getD g ⟨GateOp.or, []⟩).inputs, a ∈ group := by
        rcases Finset.mem_union.mp hg with h1 | h2
        · exact (Finset.mem_filter.mp h1).2.2
        · exact (hG_ext_props g h2).2.2
      rcases hex with ⟨a, ha_in, ha_grp⟩
      exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha_grp, ha_in⟩⟩
    calc G_int.card + G_ext.card
        = (G_int ∪ G_ext).card := (Finset.card_union_of_disjoint hdisj).symm
      _ = ∑ _g ∈ G_int ∪ G_ext, 1 := by simp
      _ ≤ ∑ j ∈ G_int ∪ G_ext,
            (group.filter (fun w => w ∈ (C.gates.getD j ⟨GateOp.or, []⟩).inputs)).card :=
          Finset.sum_le_sum hge1
      _ ≤ ∑ j ∈ Finset.range C.gates.length,
            (group.filter (fun w => w ∈ (C.gates.getD j ⟨GateOp.or, []⟩).inputs)).card :=
          Finset.sum_le_sum_of_subset hsub_union
  -- Output contribution
  have hout_reads : (if foldedOut F = some u then 1 else 0) ≤
      ∑ w ∈ group, (if some C.output = some w then 1 else 0) := by
    split_ifs with hfo
    · -- foldedOut F = some u implies C.output ∈ group
      have hcout_grp : C.output ∈ group := by
        unfold foldedOut at hfo
        have hF_outs : F.outs = [match values.getD C.output (Val.const false) with
            | Val.const b => Val.const b
            | Val.wire x => Val.wire (renum N keep x)] := rfl
        rw [hF_outs] at hfo
        simp only [List.headD_cons] at hfo
        cases hv : values.getD C.output (Val.const false) with
        | const b => rw [hv] at hfo; cases hfo
        | wire x =>
          rw [hv] at hfo
          simp only [Option.some.injEq] at hfo
          have hx_out : x ∈ outWires core.outs := by
            change x ∈ (List.filterMap Val.wireOf [values.getD C.output (Val.const false)]).toFinset
            rw [hv]; simp [Val.wireOf]
          have hx_cone : x ∈ cone :=
            coneStep_mono N core.gates (List.range core.gates.length).reverse (outWires core.outs) hx_out
          exact hto_group C.output hCout_lt x hv (Or.inr hx_cone) hfo
      calc (1 : ℕ)
          = (if some C.output = some C.output then 1 else 0) := by simp
        _ ≤ ∑ w ∈ group, (if some C.output = some w then 1 else 0) :=
            Finset.single_le_sum (f := fun w => if some C.output = some w then 1 else 0)
              (fun _ _ => Nat.zero_le _) hcout_grp
    · exact Nat.zero_le _
  -- Combine all pieces!
  unfold readers
  rw [Finset.sum_add_distrib]
  rw [← hJ_ext_eq_F, ← hG_ext_card]
  omega

private lemma foldExtra_both (N : ℕ) (C : Circuit) (Z : Finset ℕ)
    (hFold : IsFolded N C)
    (hOut : foldedOut (fold N (zeroing Z) C [C.output]) ≠ none) :
    foldedExtra N (fold N (zeroing Z) C [C.output]) ≤ circuitExtra N C ∧
    ((∃ w < N + C.gates.length, 2 ≤ readers C.gates (some C.output) w ∧ BecomesZero N Z C w) →
      foldedExtra N (fold N (zeroing Z) C [C.output]) + 1 ≤ circuitExtra N C) := by
  let rho := zeroing Z
  let F := fold N rho C [C.output]
  let core := foldCore N rho C [C.output]
  let cone := coneWires N core.gates core.outs
  let dead := N + F.gates.length
  let values := (pass N rho C).2
  let keep : ℕ → Bool := fun j => decide (N + j ∈ cone)
  let label : ℕ → ℕ := fun w =>
    if BecomesZero N Z C w then dead else
      ((values.getD w (Val.const false)).wireOf).elim dead
        (fun u => if u < N ∨ u ∈ cone then renum N keep u else dead)
  let W : Finset ℕ := Finset.range (N + C.gates.length)
  let group : ℕ → Finset ℕ := fun u => W.filter (fun w => label w = u)
  have hgs_inv : ∀ j < C.gates.length,
      ((C.gates.getD j ⟨GateOp.or, []⟩).op = GateOp.and ∨
        (C.gates.getD j ⟨GateOp.or, []⟩).op = GateOp.or) ∧
      ∀ i ∈ (C.gates.getD j ⟨GateOp.or, []⟩).inputs, i < N + j := fun j hj =>
    ⟨(hFold.2 j hj).1, (hFold.2 j hj).2.2.2.1⟩
  obtain ⟨hvlen, hvinit, hvbound, hvcreat, hvinput⟩ := pass_inv N Z C hgs_inv
  have hper_u : ∀ u < dead,
      readers F.gates (foldedOut F) u - 1 ≤
        ∑ w ∈ group u, (readers C.gates (some C.output) w - 1) := by
    intro u hu
    have hpay : (group u).card + readers F.gates (foldedOut F) u ≤ (∑ w ∈ group u, readers C.gates (some C.output) w) + 1 := group_pay N C Z hFold hOut u hu
    by_cases hall1 : ∀ w ∈ group u, 1 ≤ readers C.gates (some C.output) w
    · have hsum : ∑ w ∈ group u, readers C.gates (some C.output) w =
          (group u).card + ∑ w ∈ group u, (readers C.gates (some C.output) w - 1) := by
        have h1 : ∀ w ∈ group u, readers C.gates (some C.output) w =
            1 + (readers C.gates (some C.output) w - 1) := fun w hw => by
          have := hall1 w hw; omega
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
        simp
      omega
    · push_neg at hall1
      rcases hall1 with ⟨w0, hw0_grp, hw0_lt1⟩
      have hw0_zero : readers C.gates (some C.output) w0 = 0 := by omega
      have hw0_ltN : w0 < N := by
        by_contra hge
        have hw0_range : w0 < N + C.gates.length := Finset.mem_range.mp (Finset.mem_filter.mp hw0_grp).1
        have hj_lt : w0 - N < C.gates.length := by omega
        have h1 := (hFold.2 (w0 - N) hj_lt).2.2.2.2
        have : N + (w0 - N) = w0 := by omega
        rw [this] at h1; omega
      have hw0_not_in : ∀ g < C.gates.length, w0 ∉ (C.gates.getD g ⟨GateOp.or, []⟩).inputs := by
        intro g hg hmem
        have hpos : 0 < (C.gates.filter fun gate => decide (w0 ∈ gate.inputs)).length := by
          rw [list_filter_len_eq_card_range]
          exact Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hg, by simpa using hmem⟩⟩
        unfold readers at hw0_zero
        omega
      have hno_gate_w0 : ∀ g, g < C.gates.length → values.getD (N + g) (Val.const false) ≠ Val.wire w0 := by
        intro g
        induction g using Nat.strongRecOn with
        | ind g ih =>
          intro hg hvg
          rcases hvinput w0 hw0_ltN g hg hvg with ⟨a, ha_in, hav⟩
          have ha_lt : a < N + g := (hgs_inv g hg).2 a ha_in
          by_cases haN : a < N
          · have hi := hvinit a haN
            rw [hav] at hi
            by_cases hZ : a ∈ Z
            · simp [hZ] at hi
            · simp only [hZ, ↓reduceIte, Val.wire.injEq] at hi
              subst hi
              exact hw0_not_in g hg ha_in
          · exact ih (a - N) (by omega) (by omega) (by
              have : N + (a - N) = a := by omega
              rwa [this])
      have hlab_w0 : label w0 = u := (Finset.mem_filter.mp hw0_grp).2
      have hnbz_w0 : ¬ BecomesZero N Z C w0 := by
        intro hbz
        have : label w0 = dead := by simp [label, hbz]
        omega
      have hw0_nZ : w0 ∉ Z := fun hZ => hnbz_w0 (Or.inl ⟨hw0_ltN, hZ⟩)
      have hu_eq_w0 : u = w0 := by
        have hi := hvinit w0 hw0_ltN
        simp only [hw0_nZ, ↓reduceIte] at hi
        have hl : label w0 = w0 := by
          simp only [label, hnbz_w0, ↓reduceIte, values, rho, hi, Val.wireOf, Option.elim_some,
            hw0_ltN, true_or, renum]
        omega
      have hsingleton : group u = {w0} := by
        ext w
        simp only [Finset.mem_singleton]
        constructor
        · intro hw
          rcases Finset.mem_filter.mp hw with ⟨hw_r, hlab_w⟩
          have hw_lt : w < N + C.gates.length := Finset.mem_range.mp hw_r
          have hnbz_w : ¬ BecomesZero N Z C w := by
            intro hbz
            have : label w = dead := by simp [label, hbz]
            omega
          have hlab_w' : ((values.getD w (Val.const false)).wireOf).elim dead
              (fun x => if x < N ∨ x ∈ cone then renum N keep x else dead) = w0 := by
            simpa [label, hnbz_w, hu_eq_w0] using hlab_w
          cases hv : values.getD w (Val.const false) with
          | const b => rw [hv] at hlab_w'; simp [Val.wireOf] at hlab_w'; omega
          | wire x =>
            rw [hv] at hlab_w'
            simp only [Val.wireOf, Option.elim_some] at hlab_w'
            by_cases hxc : x < N ∨ x ∈ cone
            · simp only [hxc, ↓reduceIte] at hlab_w'
              have hx_ltN : x < N := by
                by_contra hge
                simp only [renum, hge, ↓reduceIte] at hlab_w'
                omega
              have hx_eq : x = w0 := by
                simp only [renum, hx_ltN, ↓reduceIte] at hlab_w'
                exact hlab_w'
              subst hx_eq
              by_cases hwN : w < N
              · have hi := hvinit w hwN
                rw [hv] at hi
                by_cases hZ : w ∈ Z
                · simp [hZ] at hi
                · simp only [hZ, ↓reduceIte, Val.wire.injEq] at hi
                  exact hi.symm
              · exfalso
                have hg_lt : w - N < C.gates.length := by omega
                have : N + (w - N) = w := by omega
                rw [← this] at hv
                exact hno_gate_w0 (w - N) hg_lt hv
            · simp only [hxc, ↓reduceIte] at hlab_w'; omega
        · rintro rfl; exact hw0_grp
      rw [hsingleton, Finset.card_singleton, Finset.sum_singleton, hw0_zero] at hpay
      omega
  have hdisj : Set.PairwiseDisjoint (Finset.range dead : Set ℕ) group := by
    intro u1 _ u2 _ hne
    change Disjoint (group u1) (group u2)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1 := (Finset.mem_filter.mp hw1).2
    have h2 := (Finset.mem_filter.mp hw2).2
    exact hne (h1.symm.trans h2)
  set U : Finset ℕ := (Finset.range dead).biUnion group
  have hU_sub : U ⊆ W := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨u, _, hwu⟩
    exact (Finset.mem_filter.mp hwu).1
  have hmain_le : foldedExtra N F ≤ ∑ w ∈ U, (readers C.gates (some C.output) w - 1) := by
    unfold foldedExtra extra
    calc ∑ u ∈ Finset.range dead, (readers F.gates (foldedOut F) u - 1)
        ≤ ∑ u ∈ Finset.range dead, ∑ w ∈ group u, (readers C.gates (some C.output) w - 1) :=
          Finset.sum_le_sum (fun u hu => hper_u u (Finset.mem_range.mp hu))
      _ = ∑ w ∈ U, (readers C.gates (some C.output) w - 1) :=
          (Finset.sum_biUnion hdisj).symm
  constructor
  · unfold circuitExtra extra
    exact le_trans hmain_le (Finset.sum_le_sum_of_subset hU_sub)
  · rintro ⟨w0, hw0_lt, hw0_r2, hw0_bz⟩
    have hw0_notU : w0 ∉ U := by
      intro hw0_U
      rcases Finset.mem_biUnion.mp hw0_U with ⟨u, hu, hwu⟩
      have hu_lt : u < dead := Finset.mem_range.mp hu
      have hlab : label w0 = u := (Finset.mem_filter.mp hwu).2
      have hdead : label w0 = dead := by simp [label, hw0_bz]
      omega
    have hsub_ins : insert w0 U ⊆ W := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwU
      · exact Finset.mem_range.mpr hw0_lt
      · exact hU_sub hwU
    unfold circuitExtra extra
    have h1 : (∑ w ∈ U, (readers C.gates (some C.output) w - 1)) + 1 ≤
        ∑ w ∈ insert w0 U, (readers C.gates (some C.output) w - 1) := by
      rw [Finset.sum_insert hw0_notU]
      omega
    have h2 : ∑ w ∈ insert w0 U, (readers C.gates (some C.output) w - 1) ≤
        ∑ w ∈ W, (readers C.gates (some C.output) w - 1) :=
      Finset.sum_le_sum_of_subset hsub_ins
    change foldedExtra N F + 1 ≤ ∑ w ∈ W, (readers C.gates (some C.output) w - 1)
    omega

private lemma main_proof :
∀ (N : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (Z : Finset ℕ),
  PEqualNP.FoldExtra.IsFolded N C →
  PEqualNP.FoldExtra.foldedOut (PEqualNP.SyntacticFold.fold N (PEqualNP.FoldExtra.zeroing Z) C [C.output]) ≠ none →
  (∃ w < N + C.gates.length, 2 ≤ PEqualNP.FoldExtra.readers C.gates (some C.output) w ∧ PEqualNP.FoldExtra.BecomesZero N Z C w) → PEqualNP.FoldExtra.foldedExtra N (PEqualNP.SyntacticFold.fold N (PEqualNP.FoldExtra.zeroing Z) C [C.output]) + 1 ≤ PEqualNP.FoldExtra.circuitExtra N C :=
  fun N C Z hFold hOut => (foldExtra_both N C Z hFold hOut).2

end PEqualNP.Outside.L_meta_25772

theorem PEqualNP.Outside.L_meta_25772 :
∀ (N : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (Z : Finset ℕ),
  PEqualNP.FoldExtra.IsFolded N C →
  PEqualNP.FoldExtra.foldedOut (PEqualNP.SyntacticFold.fold N (PEqualNP.FoldExtra.zeroing Z) C [C.output]) ≠ none →
  (∃ w < N + C.gates.length, 2 ≤ PEqualNP.FoldExtra.readers C.gates (some C.output) w ∧ PEqualNP.FoldExtra.BecomesZero N Z C w) → PEqualNP.FoldExtra.foldedExtra N (PEqualNP.SyntacticFold.fold N (PEqualNP.FoldExtra.zeroing Z) C [C.output]) + 1 ≤ PEqualNP.FoldExtra.circuitExtra N C := PEqualNP.Outside.L_meta_25772.main_proof
