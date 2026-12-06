import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace PEqualNP.Outside.L_lib_2577_aux

private lemma zmod_mul_eq_zero {p : Nat} (hp : Nat.Prime p) {a b : ZMod p}
    (h : a * b = 0) : a = 0 ∨ b = 0 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have ha : (a.val : ZMod p) = a := ZMod.natCast_zmod_val a
  have hb : (b.val : ZMod p) = b := ZMod.natCast_zmod_val b
  have hab : ((a.val * b.val : Nat) : ZMod p) = 0 := by
    rw [Nat.cast_mul, ha, hb]; exact h
  have hdvd : p ∣ a.val * b.val := (ZMod.natCast_eq_zero_iff _ _).mp hab
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · left; rw [← ha]; exact (ZMod.natCast_eq_zero_iff _ _).mpr h1
  · right; rw [← hb]; exact (ZMod.natCast_eq_zero_iff _ _).mpr h2

private lemma zmod_prod_ne_zero {α : Type*} [DecidableEq α] {p : Nat} (hp : Nat.Prime p)
    (s : Finset α) (f : α → ZMod p) (hf : ∀ i ∈ s, f i ≠ 0) :
    ∏ i ∈ s, f i ≠ 0 := by
  induction s using Finset.induction_on with
  | empty =>
    haveI : NeZero p := ⟨hp.ne_zero⟩
    haveI : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro h0
    rcases zmod_mul_eq_zero hp h0 with h1 | h2
    · exact hf a (Finset.mem_insert_self a s) h1
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) h2

private lemma units_int_smul_ne_zero {R : Type*} [Ring R] (u : ℤˣ) {x : R} (hx : x ≠ 0) :
    u • x ≠ 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hx
  · simp [hx]

private lemma det_ne_zero_exists_perm {h p : Nat} {C : Matrix (Fin h) (Fin h) (ZMod p)}
    {T : Finset (Fin h)}
    (hdet : Matrix.det (C.submatrix (fun i : ↥T => i.val) (fun j : ↥T => j.val)) ≠ 0) :
    ∃ σ : Equiv.Perm ↥T, ∀ i : ↥T, C i.val (σ i).val ≠ 0 := by
  classical
  rw [Matrix.det_apply] at hdet
  obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  refine ⟨τ⁻¹, fun i => ?_⟩
  intro h0
  apply hτ
  have hprod : ∏ j : ↥T, C (τ j).val j.val = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ (τ⁻¹ i))
    simpa using h0
  change Equiv.Perm.sign τ • ∏ j : ↥T, C (τ j).val j.val = 0
  rw [hprod, smul_zero]

private lemma det_eq_zero_exists_other_perm {h p : Nat} (hp : Nat.Prime p)
    {C : Matrix (Fin h) (Fin h) (ZMod p)} {U : Finset (Fin h)}
    (σ : Equiv.Perm ↥U) (hσ : ∀ i : ↥U, C i.val (σ i).val ≠ 0)
    (hdet : Matrix.det (C.submatrix (fun i : ↥U => i.val) (fun j : ↥U => j.val)) = 0) :
    ∃ τ : Equiv.Perm ↥U, τ ≠ σ ∧ ∀ i : ↥U, C i.val (τ i).val ≠ 0 := by
  classical
  rw [Matrix.det_apply] at hdet
  have hterm : Equiv.Perm.sign σ⁻¹ • ∏ i : ↥U, C (σ⁻¹ i).val i.val ≠ 0 := by
    apply units_int_smul_ne_zero
    apply zmod_prod_ne_zero hp Finset.univ
    intro i _
    have h1 := hσ (σ⁻¹ i)
    simpa using h1
  have hsum_rest :
      ∑ τ ∈ Finset.univ.erase σ⁻¹, Equiv.Perm.sign τ • ∏ i : ↥U, C (τ i).val i.val ≠ 0 := by
    intro h0
    have := Finset.add_sum_erase Finset.univ
      (fun τ : Equiv.Perm ↥U => Equiv.Perm.sign τ • ∏ i : ↥U, C (τ i).val i.val)
      (Finset.mem_univ σ⁻¹)
    rw [h0, add_zero] at this
    exact hterm (this.trans hdet)
  obtain ⟨τ', hτ'_mem, hτ'_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_rest
  have hne : τ'⁻¹ ≠ σ := by
    intro heq
    have : τ' = σ⁻¹ := by rw [← heq, inv_inv]
    exact (Finset.mem_erase.mp hτ'_mem).1 this
  refine ⟨τ'⁻¹, hne, fun i => ?_⟩
  intro h0
  apply hτ'_ne
  have hprod : ∏ j : ↥U, C (τ' j).val j.val = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ (τ'⁻¹ i))
    simpa using h0
  change Equiv.Perm.sign τ' • ∏ j : ↥U, C (τ' j).val j.val = 0
  rw [hprod, smul_zero]

private def IsCycle {h p : Nat} (C : Matrix (Fin h) (Fin h) (ZMod p)) (U : Finset (Fin h)) : Prop :=
  ∃ σ : Equiv.Perm ↥U, (∀ i : ↥U, C i.val (σ i).val ≠ 0) ∧ ∀ i j : ↥U, ∃ l : Nat, (σ^[l]) i = j

private def cycleEdgeList {h : Nat} (cs : List (Fin h)) : List (Fin h × Fin h) :=
  match cs with
  | [] => []
  | a :: rest => (a :: rest).zip (rest ++ [a])

private lemma cycleEdgeList_length {h : Nat} (cs : List (Fin h)) :
    (cycleEdgeList cs).length = cs.length := by
  cases cs with
  | nil => rfl
  | cons a rest =>
    simp [cycleEdgeList]

private lemma cycleEdgeList_getElem {h : Nat} (cs : List (Fin h)) (hne : cs ≠ [])
    (i : Nat) (hi : i < cs.length) :
    (cycleEdgeList cs)[i]'(by rw [cycleEdgeList_length]; exact hi) =
      (cs[i], cs[(i + 1) % cs.length]'(Nat.mod_lt _ (by omega))) := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons a rest =>
    simp only [cycleEdgeList, List.getElem_zip]
    refine Prod.ext rfl ?_
    by_cases hlt : i < rest.length
    · have hmod : (i + 1) % (rest.length + 1) = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [List.length_cons, hmod]
      rw [List.getElem_append_left hlt]
      rfl
    · have hi_eq : i = rest.length := by simp at hi; omega
      have hmod : (i + 1) % (rest.length + 1) = 0 := by rw [hi_eq, Nat.mod_self]
      simp only [List.length_cons, hmod]
      rw [List.getElem_append_right (by omega)]
      simp [hi_eq]

private lemma cycleEdgeList_nodup {h : Nat} {cs : List (Fin h)} (hnd : cs.Nodup) :
    (cycleEdgeList cs).Nodup := by
  by_cases hne : cs = []
  · subst hne; simp [cycleEdgeList]
  · rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.1 < cs.length := by rw [← cycleEdgeList_length cs]; exact i.2
    have hj : j.1 < cs.length := by rw [← cycleEdgeList_length cs]; exact j.2
    have h1 := cycleEdgeList_getElem cs hne i.1 hi
    have h2 := cycleEdgeList_getElem cs hne j.1 hj
    have hfst : cs[i.1] = cs[j.1] := by
      have h0 : ((cycleEdgeList cs)[i.1]'i.2).1 = ((cycleEdgeList cs)[j.1]'j.2).1 := congrArg Prod.fst hij
      rw [h1, h2] at h0
      exact h0
    have heq := List.Nodup.getElem_inj_iff hnd |>.mp hfst
    exact Fin.ext heq

private lemma cycleEdgeList_map_fst {h : Nat} (cs : List (Fin h)) :
    (cycleEdgeList cs).map Prod.fst = cs := by
  cases cs with
  | nil => rfl
  | cons a rest =>
    simp [cycleEdgeList, List.map_fst_zip]

private lemma cycleEdgeList_map_snd {h : Nat} (cs : List (Fin h)) :
    ((cycleEdgeList cs).map Prod.snd : Multiset (Fin h)) = (cs : Multiset (Fin h)) := by
  cases cs with
  | nil => rfl
  | cons a rest =>
    have hlen : (a :: rest).length = (rest ++ [a]).length := by simp
    have h1 : (cycleEdgeList (a :: rest)).map Prod.snd = rest ++ [a] := by
      simp [cycleEdgeList, List.map_snd_zip (le_of_eq hlen.symm)]
    rw [h1]
    simp [Multiset.cons_coe, add_comm]

private lemma isCycle_of_list {h p : Nat} {C : Matrix (Fin h) (Fin h) (ZMod p)}
    (cs : List (Fin h)) (hne : cs ≠ []) (hnd : cs.Nodup)
    (hedges : ∀ e ∈ cycleEdgeList cs, C e.1 e.2 ≠ 0) :
    IsCycle C cs.toFinset := by
  have hpos : 0 < cs.length := List.length_pos_of_ne_nil hne
  let k := cs.length
  let e : ↥cs.toFinset ≃ Fin k :=
    { toFun := fun x => ⟨cs.idxOf x.val, List.idxOf_lt_length_of_mem (List.mem_toFinset.mp x.2)⟩
      invFun := fun i => ⟨cs[i.1], List.mem_toFinset.mpr (List.getElem_mem i.2)⟩
      left_inv := fun x => by
        apply Subtype.ext
        exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp x.2))
      right_inv := fun i => by
        apply Fin.ext
        exact hnd.idxOf_getElem i.1 i.2 }
  let shift : Equiv.Perm (Fin k) :=
    { toFun := fun i => ⟨(i.1 + 1) % k, Nat.mod_lt _ hpos⟩
      invFun := fun i => ⟨(i.1 + k - 1) % k, Nat.mod_lt _ hpos⟩
      left_inv := fun i => by
        apply Fin.ext
        change ((i.1 + 1) % k + k - 1) % k = i.1
        by_cases h1 : i.1 + 1 < k
        · rw [Nat.mod_eq_of_lt h1]
          have : i.1 + 1 + k - 1 = i.1 + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        · have hi : i.1 + 1 = k := by omega
          rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
      right_inv := fun i => by
        apply Fin.ext
        change ((i.1 + k - 1) % k + 1) % k = i.1
        by_cases h0 : i.1 = 0
        · have h1 : (i.1 + k - 1) % k = k - 1 := by
            rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [h1, show k - 1 + 1 = k by omega, Nat.mod_self, h0]
        · have h1 : (i.1 + k - 1) % k = i.1 - 1 := by
            rw [show i.1 + k - 1 = (i.1 - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2] }
  let σ : Equiv.Perm ↥cs.toFinset := e.trans (shift.trans e.symm)
  refine ⟨σ, ?_, ?_⟩
  · intro x
    have hidx : cs.idxOf x.val < k := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp x.2)
    have hmem : (cycleEdgeList cs)[cs.idxOf x.val]'(by rw [cycleEdgeList_length]; exact hidx) ∈
        cycleEdgeList cs := List.getElem_mem _
    have hget := cycleEdgeList_getElem cs hne (cs.idxOf x.val) hidx
    rw [hget] at hmem
    have h1 := hedges _ hmem
    have hx_eq : cs[cs.idxOf x.val] = x.val := List.getElem_idxOf hidx
    rw [hx_eq] at h1
    exact h1
  · intro x y
    have hshift_iter : ∀ (l : Nat) (i : Fin k), (shift^[l]) i = ⟨(i.1 + l) % k, Nat.mod_lt _ hpos⟩ := by
      intro l
      induction l with
      | zero => intro i; apply Fin.ext; simp [Nat.mod_eq_of_lt i.2]
      | succ l ih =>
        intro i
        rw [Function.iterate_succ_apply', ih]
        apply Fin.ext
        change ((i.1 + l) % k + 1) % k = (i.1 + (l + 1)) % k
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hσ_iter : ∀ (l : Nat) (x : ↥cs.toFinset), (σ^[l]) x = e.symm ((shift^[l]) (e x)) := by
      intro l
      induction l with
      | zero => intro x; simp
      | succ l ih =>
        intro x
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
        simp [σ]
    let l := (k + (e y).1 - (e x).1) % k
    refine ⟨l, ?_⟩
    rw [hσ_iter, hshift_iter]
    have hmod : ((e x).1 + l) % k = (e y).1 := by
      dsimp only [l]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : (e x).1 + (k + (e y).1 - (e x).1) = (e y).1 + k := by
        have := (e x).2; omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (e y).2]
    have hfin : (⟨((e x).1 + l) % k, Nat.mod_lt _ hpos⟩ : Fin k) = e y := Fin.ext hmod
    rw [hfin, Equiv.symm_apply_apply]

private lemma extract_cycle_aux {h : Nat} (E : Multiset (Fin h × Fin h))
    (hbal : ∀ u : Fin h, (E.filter (fun e => e.1 = u)).card = (E.filter (fun e => e.2 = u)).card)
    (path : List (Fin h)) (hne : path ≠ []) (hnd : path.Nodup)
    (hpath : ∀ i (hi : i + 1 < path.length), (path[i + 1], path[i]) ∈ E)
    (hin : 0 < (E.filter (fun e => e.2 = path[0]'(List.length_pos_of_ne_nil hne))).card) :
    ∃ cs : List (Fin h), cs ≠ [] ∧ cs.Nodup ∧ ∀ e ∈ cycleEdgeList cs, e ∈ E := by
  induction hn : h - path.length using Nat.strong_induction_on generalizing path with
  | ind n ih =>
    have hpos : 0 < path.length := List.length_pos_of_ne_nil hne
    let cur := path[0]'hpos
    have hout : 0 < (E.filter (fun e => e.1 = cur)).card := by
      rw [hbal cur]; exact hin
    obtain ⟨e, he⟩ := Multiset.card_pos_iff_exists_mem.mp hout
    rw [Multiset.mem_filter] at he
    rcases he with ⟨heE, he1⟩
    let nxt := e.2
    have hcur_nxt : (cur, nxt) ∈ E := by
      have : (cur, nxt) = e := Prod.ext he1.symm rfl
      rw [this]; exact heE
    by_cases hmem : nxt ∈ path
    · let idx := path.idxOf nxt
      have hidx_lt : idx < path.length := List.idxOf_lt_length_of_mem hmem
      let pref := path.take (idx + 1)
      let cs := pref.reverse
      have hpref_len : pref.length = idx + 1 := List.length_take_of_le (by omega)
      have hcs_len : cs.length = idx + 1 := by simp [cs, hpref_len]
      have hcs_ne : cs ≠ [] := by
        intro h0; have := congrArg List.length h0; simp [hcs_len] at this
      have hcs_nd : cs.Nodup := List.nodup_reverse.mpr (hnd.sublist (List.take_sublist _ _))
      refine ⟨cs, hcs_ne, hcs_nd, ?_⟩
      intro ed hed
      rw [List.mem_iff_getElem] at hed
      rcases hed with ⟨j, hj, rfl⟩
      have hj' : j < cs.length := by rw [cycleEdgeList_length] at hj; exact hj
      rw [cycleEdgeList_getElem cs hcs_ne j hj']
      have hcs_get : ∀ t (ht : t < idx + 1), cs[t]'(by omega) = path[idx - t]'(by omega) := by
        intro t ht
        simp only [cs, List.getElem_reverse, hpref_len]
        have : idx + 1 - 1 - t = idx - t := by omega
        simp [pref, this]
      by_cases hlast : j < idx
      · have hmod : (j + 1) % cs.length = j + 1 := Nat.mod_eq_of_lt (by omega)
        have h_1 : cs[j]'hj' = path[idx - j]'(by omega) := hcs_get j (by omega)
        have h_2 : cs[(j + 1) % cs.length]'(Nat.mod_lt _ (by omega)) = path[idx - (j + 1)]'(by omega) := by
          simp only [hmod]; exact hcs_get (j + 1) (by omega)
        rw [h_1, h_2]
        have heq_idx : idx - j = (idx - (j + 1)) + 1 := by omega
        have hp := hpath (idx - (j + 1)) (by omega)
        simpa [heq_idx] using hp
      · have hj_eq : j = idx := by omega
        have hmod : (j + 1) % cs.length = 0 := by
          rw [hj_eq, hcs_len, Nat.mod_self]
        have h_1 : cs[j]'hj' = cur := by
          rw [hcs_get j (by omega)]; simp [hj_eq, cur]
        have h_2 : cs[(j + 1) % cs.length]'(Nat.mod_lt _ (by omega)) = nxt := by
          simp only [hmod]
          rw [hcs_get 0 (by omega)]
          simp [idx, List.getElem_idxOf hidx_lt]
        rw [h_1, h_2]
        exact hcur_nxt
    · have hnd' : (nxt :: path).Nodup := List.nodup_cons.mpr ⟨hmem, hnd⟩
      have hlen_le : (nxt :: path).length ≤ h := by
        have h1 : (nxt :: path).toFinset.card ≤ (Finset.univ : Finset (Fin h)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        rw [List.toFinset_card_of_nodup hnd', Finset.card_univ, Fintype.card_fin] at h1
        exact h1
      have hlt : h - (nxt :: path).length < n := by simp at hlen_le ⊢; omega
      have hpath' : ∀ i (hi : i + 1 < (nxt :: path).length),
          ((nxt :: path)[i + 1], (nxt :: path)[i]) ∈ E := by
        intro i hi
        cases i with
        | zero => simpa [cur] using hcur_nxt
        | succ i => exact hpath i (by simp at hi; omega)
      have hin' : 0 < (E.filter (fun e => e.2 = (nxt :: path)[0]'(by simp))).card := by
        apply Multiset.card_pos_iff_exists_mem.mpr
        exact ⟨(cur, nxt), Multiset.mem_filter.mpr ⟨hcur_nxt, rfl⟩⟩
      exact ih (h - (nxt :: path).length) hlt (nxt :: path) (List.cons_ne_nil _ _) hnd' hpath' hin' rfl

private lemma euler_cycle_decomp {h p : Nat} {C : Matrix (Fin h) (Fin h) (ZMod p)}
    (U : Finset (Fin h)) (E : Multiset (Fin h × Fin h))
    (hE : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U ∧ C e.1 e.2 ≠ 0)
    (hbal : ∀ u : Fin h, (E.filter (fun e => e.1 = u)).card = (E.filter (fun e => e.2 = u)).card) :
    ∃ L : List (Finset (Fin h)),
      (∀ V ∈ L, V ⊆ U ∧ IsCycle C V) ∧
      (∀ u : Fin h, (L.filter (fun V => decide (u ∈ V))).length = (E.filter (fun e => e.1 = u)).card) := by
  induction hn : E.card using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    by_cases h0 : E = 0
    · subst h0; exact ⟨[], by simp, by simp⟩
    · obtain ⟨e0, he0⟩ := Multiset.exists_mem_of_ne_zero h0
      have hin0 : 0 < (E.filter (fun e => e.2 = e0.2)).card :=
        Multiset.card_pos_iff_exists_mem.mpr ⟨e0, Multiset.mem_filter.mpr ⟨he0, rfl⟩⟩
      obtain ⟨cs, hcs_ne, hcs_nd, hcs_E⟩ := extract_cycle_aux E hbal [e0.2]
        (List.cons_ne_nil _ _) (List.nodup_singleton _) (by intro i hi; simp at hi) hin0
      let M : Multiset (Fin h × Fin h) := (cycleEdgeList cs : Multiset (Fin h × Fin h))
      have hM_nd : M.Nodup := Multiset.coe_nodup.mpr (cycleEdgeList_nodup hcs_nd)
      have hM_le : M ≤ E := by
        rw [Multiset.le_iff_count]
        intro e
        by_cases hm : e ∈ M
        · have hc1 : Multiset.count e M = 1 := (Multiset.nodup_iff_count_eq_one.mp hM_nd) e hm
          rw [hc1]
          exact Multiset.count_pos.mpr (hcs_E e (Multiset.mem_coe.mp hm))
        · rw [Multiset.count_eq_zero.mpr hm]; exact Nat.zero_le _
      have hM_pos : 0 < M.card := by
        simp only [M, Multiset.coe_card, cycleEdgeList_length]
        exact List.length_pos_of_ne_nil hcs_ne
      let E' := E - M
      have hE'_add : E' + M = E := Multiset.sub_add_cancel hM_le
      have hE'_card : E'.card < n := by
        have := congrArg Multiset.card hE'_add
        rw [Multiset.card_add] at this
        omega
      have hE'_sub : ∀ e ∈ E', e.1 ∈ U ∧ e.2 ∈ U ∧ C e.1 e.2 ≠ 0 := fun e he =>
        hE e (Multiset.mem_of_le (Multiset.sub_le_self _ _) he)
      have hM_fst : ∀ u : Fin h, (M.filter (fun e => e.1 = u)).card = if u ∈ cs.toFinset then 1 else 0 := by
        intro u
        have h1 : (M.filter (fun e => e.1 = u)).card = Multiset.count u (M.map Prod.fst) := by
          rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
          congr 1; exact Multiset.filter_congr fun _ _ => eq_comm
        rw [h1]
        have hmap : M.map Prod.fst = (cs : Multiset (Fin h)) := by
          change ((cycleEdgeList cs).map Prod.fst : Multiset (Fin h)) = _
          rw [cycleEdgeList_map_fst]
        rw [hmap]
        by_cases hu : u ∈ cs.toFinset
        · rw [if_pos hu]
          exact (Multiset.nodup_iff_count_eq_one.mp (Multiset.coe_nodup.mpr hcs_nd)) u
            (Multiset.mem_coe.mpr (List.mem_toFinset.mp hu))
        · rw [if_neg hu]
          exact Multiset.count_eq_zero.mpr (fun hm => hu (List.mem_toFinset.mpr (Multiset.mem_coe.mp hm)))
      have hM_snd : ∀ u : Fin h, (M.filter (fun e => e.2 = u)).card = if u ∈ cs.toFinset then 1 else 0 := by
        intro u
        have h1 : (M.filter (fun e => e.2 = u)).card = Multiset.count u (M.map Prod.snd) := by
          rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
          congr 1; exact Multiset.filter_congr fun _ _ => eq_comm
        rw [h1]
        have hmap : M.map Prod.snd = (cs : Multiset (Fin h)) := cycleEdgeList_map_snd cs
        rw [hmap]
        by_cases hu : u ∈ cs.toFinset
        · rw [if_pos hu]
          exact (Multiset.nodup_iff_count_eq_one.mp (Multiset.coe_nodup.mpr hcs_nd)) u
            (Multiset.mem_coe.mpr (List.mem_toFinset.mp hu))
        · rw [if_neg hu]
          exact Multiset.count_eq_zero.mpr (fun hm => hu (List.mem_toFinset.mpr (Multiset.mem_coe.mp hm)))
      have hbal' : ∀ u : Fin h,
          (E'.filter (fun e => e.1 = u)).card = (E'.filter (fun e => e.2 = u)).card := by
        intro u
        have h1 : (E'.filter (fun e => e.1 = u)).card + (M.filter (fun e => e.1 = u)).card =
            (E.filter (fun e => e.1 = u)).card := by
          rw [← Multiset.card_add, ← Multiset.filter_add, hE'_add]
        have h2 : (E'.filter (fun e => e.2 = u)).card + (M.filter (fun e => e.2 = u)).card =
            (E.filter (fun e => e.2 = u)).card := by
          rw [← Multiset.card_add, ← Multiset.filter_add, hE'_add]
        have hb := hbal u
        rw [hM_fst u] at h1
        rw [hM_snd u] at h2
        omega
      obtain ⟨L', hL'_cyc, hL'_cnt⟩ := ih E'.card hE'_card E' hE'_sub hbal' rfl
      refine ⟨cs.toFinset :: L', ?_, ?_⟩
      · intro V hV
        rcases List.mem_cons.mp hV with rfl | hV'
        · refine ⟨?_, isCycle_of_list cs hcs_ne hcs_nd (fun e he => (hE e (hcs_E e he)).2.2)⟩
          intro u hu
          have hidx : cs.idxOf u < cs.length := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hu)
          have hmem := List.getElem_mem (l := cycleEdgeList cs) (n := cs.idxOf u)
            (by rw [cycleEdgeList_length]; exact hidx)
          rw [cycleEdgeList_getElem cs hcs_ne _ hidx] at hmem
          have hget := List.getElem_idxOf hidx
          rw [hget] at hmem
          exact (hE _ (hcs_E _ hmem)).1
        · exact hL'_cyc V hV'
      · intro u
        have h1 : (E'.filter (fun e => e.1 = u)).card + (M.filter (fun e => e.1 = u)).card =
            (E.filter (fun e => e.1 = u)).card := by
          rw [← Multiset.card_add, ← Multiset.filter_add, hE'_add]
        rw [hM_fst u, ← hL'_cnt u] at h1
        simp only [List.filter_cons]
        split_ifs with hu
        · have hu' : u ∈ cs.toFinset := of_decide_eq_true hu
          rw [if_pos hu'] at h1
          simp; omega
        · have hu' : u ∉ cs.toFinset := fun h => hu (decide_eq_true h)
          rw [if_neg hu'] at h1
          omega

private lemma list_weight_sum {h : Nat} (w : Fin h → Int) (L : List (Finset (Fin h))) :
    (L.map (fun V => ∑ i ∈ V, w i)).sum =
      ∑ u : Fin h, ((L.filter (fun V => decide (u ∈ V))).length : Int) * w u := by
  induction L with
  | nil => simp
  | cons V tl ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
    have hsplit : ∑ u : Fin h,
        ((((if decide (u ∈ V) = true then V :: tl.filter (fun W => decide (u ∈ W))
            else tl.filter (fun W => decide (u ∈ W))).length : Nat) : Int) * w u) =
        ∑ u : Fin h, ((if u ∈ V then w u else 0) +
          ((tl.filter (fun W => decide (u ∈ W))).length : Int) * w u) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u ∈ V
      · simp [hu, add_mul, add_comm]
      · simp [hu]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]

private def permEdges {h : Nat} {U : Finset (Fin h)} (σ : Equiv.Perm ↥U) : Multiset (Fin h × Fin h) :=
  (Finset.univ : Finset ↥U).val.map (fun i => (i.val, (σ i).val))

private lemma permEdges_fst {h : Nat} {U : Finset (Fin h)} (σ : Equiv.Perm ↥U) (u : Fin h) :
    ((permEdges σ).filter (fun e => e.1 = u)).card = if u ∈ U then 1 else 0 := by
  unfold permEdges
  rw [Multiset.filter_map, Multiset.card_map]
  by_cases hu : u ∈ U
  · rw [if_pos hu]
    have h1 : Multiset.filter (fun i : ↥U => i.val = u) (Finset.univ : Finset ↥U).val = {⟨u, hu⟩} := by
      change ((Finset.univ : Finset ↥U).filter (fun i : ↥U => i.val = u)).val = ({⟨u, hu⟩} : Finset ↥U).val
      congr 1
      ext x
      simp [Subtype.ext_iff]
    change (Multiset.filter (fun i : ↥U => i.val = u) (Finset.univ : Finset ↥U).val).card = 1
    rw [h1]; rfl
  · rw [if_neg hu]
    have h1 : Multiset.filter (fun i : ↥U => i.val = u) (Finset.univ : Finset ↥U).val = 0 := by
      rw [Multiset.filter_eq_nil]
      intro i _ hEq
      exact hu (hEq ▸ i.2)
    change (Multiset.filter (fun i : ↥U => i.val = u) (Finset.univ : Finset ↥U).val).card = 0
    rw [h1]; rfl

private lemma permEdges_snd {h : Nat} {U : Finset (Fin h)} (σ : Equiv.Perm ↥U) (u : Fin h) :
    ((permEdges σ).filter (fun e => e.2 = u)).card = if u ∈ U then 1 else 0 := by
  unfold permEdges
  rw [Multiset.filter_map, Multiset.card_map]
  by_cases hu : u ∈ U
  · rw [if_pos hu]
    have h1 : Multiset.filter (fun i : ↥U => (σ i).val = u) (Finset.univ : Finset ↥U).val = {σ⁻¹ ⟨u, hu⟩} := by
      change ((Finset.univ : Finset ↥U).filter (fun i : ↥U => (σ i).val = u)).val = ({σ⁻¹ ⟨u, hu⟩} : Finset ↥U).val
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hEq
        have : σ x = ⟨u, hu⟩ := Subtype.ext hEq
        rw [← this]; simp
      · intro hEq
        rw [hEq]; simp
    change (Multiset.filter (fun i : ↥U => (σ i).val = u) (Finset.univ : Finset ↥U).val).card = 1
    rw [h1]; rfl
  · rw [if_neg hu]
    have h1 : Multiset.filter (fun i : ↥U => (σ i).val = u) (Finset.univ : Finset ↥U).val = 0 := by
      rw [Multiset.filter_eq_nil]
      intro i _ hEq
      exact hu (hEq ▸ (σ i).2)
    change (Multiset.filter (fun i : ↥U => (σ i).val = u) (Finset.univ : Finset ↥U).val).card = 0
    rw [h1]; rfl

private lemma short_cycle_of_ne_perm {h p : Nat} {C : Matrix (Fin h) (Fin h) (ZMod p)}
    {U : Finset (Fin h)} (σ τ : Equiv.Perm ↥U) (hne : τ ≠ σ)
    (hσ : ∀ i : ↥U, C i.val (σ i).val ≠ 0)
    (hσ_tr : ∀ i j : ↥U, ∃ l : Nat, (σ^[l]) i = j)
    (hτ : ∀ i : ↥U, C i.val (τ i).val ≠ 0) :
    ∃ cs : List (Fin h), cs ≠ [] ∧ cs.Nodup ∧ cs.toFinset ⊂ U ∧
      (cycleEdgeList cs : Multiset (Fin h × Fin h)) ≤ permEdges σ + permEdges τ := by
  classical
  have hex : ∃ v : ↥U, τ v ≠ σ v := by
    by_contra hall
    push_neg at hall
    exact hne (Equiv.ext hall)
  rcases hex with ⟨v, hv⟩
  by_cases hfix : τ v = v
  · refine ⟨[v.val], List.cons_ne_nil _ _, List.nodup_singleton _, ?_, ?_⟩
    · rw [Finset.ssubset_iff_subset_ne]
      refine ⟨by intro u hu; simp at hu; rw [hu]; exact v.2, ?_⟩
      intro heq
      have hmem : (σ v).val ∈ ([v.val] : List (Fin h)).toFinset := by rw [heq]; exact (σ v).2
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hmem
      exact hv (hfix.trans (Subtype.ext hmem).symm)
    · have h1 : cycleEdgeList [v.val] = [(v.val, v.val)] := rfl
      rw [h1, Multiset.le_iff_count]
      intro e
      by_cases he : e = (v.val, v.val)
      · subst he
        have hc1 : Multiset.count (v.val, v.val) ([(v.val, v.val)] : Multiset (Fin h × Fin h)) = 1 := by simp
        rw [hc1]
        apply Multiset.count_pos.mpr
        apply Multiset.mem_add.mpr
        right
        unfold permEdges
        rw [Multiset.mem_map]
        exact ⟨v, Finset.mem_univ v, by rw [hfix]⟩
      · have hc0 : Multiset.count e ([(v.val, v.val)] : Multiset (Fin h × Fin h)) = 0 := by
          simp [he]
        rw [hc0]; exact Nat.zero_le _
  · have hex_k : ∃ k : Nat, (σ^[k]) (τ v) = v := hσ_tr (τ v) v
    let k := Nat.find hex_k
    have hk_eq : (σ^[k]) (τ v) = v := Nat.find_spec hex_k
    have hk_min : ∀ j < k, (σ^[j]) (τ v) ≠ v := fun j hj => Nat.find_min hex_k hj
    have hk_pos : 0 < k := by
      cases hk : k with
      | zero => rw [hk] at hk_eq; exact absurd hk_eq hfix
      | succ m => exact Nat.succ_pos m
    let cs : List (Fin h) := v.val :: (List.range k).map (fun j => ((σ^[j]) (τ v)).val)
    have hcs_ne : cs ≠ [] := List.cons_ne_nil _ _
    have hcs_len : cs.length = k + 1 := by simp [cs]
    have htail_nd : ((List.range k).map (fun j => ((σ^[j]) (τ v)).val)).Nodup := by
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro i hi j hj hij
      rw [List.mem_range] at hi hj
      have hsub : (σ^[i]) (τ v) = (σ^[j]) (τ v) := Subtype.ext hij
      by_contra hne_ij
      rcases lt_or_gt_of_ne hne_ij with hlt | hgt
      · have hdiff : (σ^[j - i]) (τ v) = τ v := by
          have h1 : (σ^[i]) ((σ^[j - i]) (τ v)) = (σ^[i]) (τ v) := by
            rw [← Function.iterate_add_apply, show i + (j - i) = j by omega, hsub]
          exact σ.injective.iterate i h1
        have hstep : (σ^[k - (j - i)]) (τ v) = v := by
          have h1 : (σ^[k - (j - i)]) ((σ^[j - i]) (τ v)) = v := by
            rw [← Function.iterate_add_apply, show k - (j - i) + (j - i) = k by omega, hk_eq]
          rw [hdiff] at h1
          exact h1
        exact hk_min (k - (j - i)) (by omega) hstep
      · have hdiff : (σ^[i - j]) (τ v) = τ v := by
          have h1 : (σ^[j]) ((σ^[i - j]) (τ v)) = (σ^[j]) (τ v) := by
            rw [← Function.iterate_add_apply, show j + (i - j) = i by omega, hsub.symm]
          exact σ.injective.iterate j h1
        have hstep : (σ^[k - (i - j)]) (τ v) = v := by
          have h1 : (σ^[k - (i - j)]) ((σ^[i - j]) (τ v)) = v := by
            rw [← Function.iterate_add_apply, show k - (i - j) + (i - j) = k by omega, hk_eq]
          rw [hdiff] at h1
          exact h1
        exact hk_min (k - (i - j)) (by omega) hstep
    have hv_not_tail : v.val ∉ (List.range k).map (fun j => ((σ^[j]) (τ v)).val) := by
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨j, hj, hEq⟩
      rw [List.mem_range] at hj
      exact hk_min j hj (Subtype.ext hEq)
    have hcs_nd : cs.Nodup := List.nodup_cons.mpr ⟨hv_not_tail, htail_nd⟩
    have hσv_not_cs : (σ v).val ∉ cs := by
      intro hmem
      rw [List.mem_cons] at hmem
      rcases hmem with h1 | h2
      · have hσfix : σ v = v := Subtype.ext h1
        -- Since σ v = v and σ is transitive, every element equals v, so τ v = v!
        obtain ⟨l, hl⟩ := hσ_tr v (τ v)
        have hiter : ∀ m, (σ^[m]) v = v := by
          intro m; induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', ih, hσfix]
        rw [hiter l] at hl
        exact hfix hl.symm
      · rw [List.mem_map] at h2
        rcases h2 with ⟨j, hj, hEq⟩
        rw [List.mem_range] at hj
        have hsub : (σ^[j]) (τ v) = σ v := Subtype.ext hEq
        cases j with
        | zero => exact hv hsub
        | succ j' =>
          rw [Function.iterate_succ_apply'] at hsub
          exact hk_min j' (by omega) (σ.injective hsub)
    refine ⟨cs, hcs_ne, hcs_nd, ?_, ?_⟩
    · rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro u hu
        rw [List.mem_toFinset] at hu
        rcases List.mem_cons.mp hu with rfl | h2
        · exact v.2
        · rw [List.mem_map] at h2
          rcases h2 with ⟨j, _, rfl⟩
          exact ((σ^[j]) (τ v)).2
      · intro heq
        have hmem : (σ v).val ∈ cs.toFinset := by rw [heq]; exact (σ v).2
        exact hσv_not_cs (List.mem_toFinset.mp hmem)
    · have hM_nd : (cycleEdgeList cs : Multiset (Fin h × Fin h)).Nodup :=
        Multiset.coe_nodup.mpr (cycleEdgeList_nodup hcs_nd)
      rw [Multiset.le_iff_count]
      intro e
      by_cases hm : e ∈ (cycleEdgeList cs : Multiset (Fin h × Fin h))
      · have hc1 : Multiset.count e (cycleEdgeList cs : Multiset (Fin h × Fin h)) = 1 :=
          (Multiset.nodup_iff_count_eq_one.mp hM_nd) e hm
        rw [hc1]
        apply Multiset.count_pos.mpr
        have hm' := Multiset.mem_coe.mp hm
        rw [List.mem_iff_getElem] at hm'
        rcases hm' with ⟨i, hi, rfl⟩
        have hi' : i < cs.length := by rw [cycleEdgeList_length] at hi; exact hi
        rw [cycleEdgeList_getElem cs hcs_ne i hi']
        cases i with
        | zero =>
          apply Multiset.mem_add.mpr; right
          unfold permEdges
          rw [Multiset.mem_map]
          refine ⟨v, Finset.mem_univ v, ?_⟩
          have h1 : cs[0]'hi' = v.val := rfl
          have h2 : cs[(0 + 1) % cs.length]'(Nat.mod_lt _ (by omega)) = (τ v).val := by
            have hmod : (0 + 1) % cs.length = 1 := Nat.mod_eq_of_lt (by omega)
            simp only [hmod]
            simp [cs]
          exact Prod.ext h1.symm h2.symm
        | succ j =>
          apply Multiset.mem_add.mpr; left
          unfold permEdges
          rw [Multiset.mem_map]
          have hj : j < k := by omega
          refine ⟨(σ^[j]) (τ v), Finset.mem_univ _, ?_⟩
          have h1 : cs[j + 1]'hi' = ((σ^[j]) (τ v)).val := by simp [cs, hj]
          have h2 : cs[(j + 1 + 1) % cs.length]'(Nat.mod_lt _ (by omega)) = (σ ((σ^[j]) (τ v))).val := by
            by_cases hlast : j + 1 < k
            · have hmod : (j + 1 + 1) % cs.length = j + 2 := Nat.mod_eq_of_lt (by omega)
              simp only [hmod]
              simp [cs, hlast, Function.iterate_succ_apply']
            · have hj_eq : j + 1 = k := by omega
              have hmod : (j + 1 + 1) % cs.length = 0 := by
                rw [hcs_len, hj_eq, Nat.mod_self]
              simp only [hmod]
              have : σ ((σ^[j]) (τ v)) = v := by
                rw [← Function.iterate_succ_apply' σ j (τ v)]
                exact (show j.succ = k by omega) ▸ hk_eq
              simp [cs, this]
          exact Prod.ext h1.symm h2.symm
      · rw [Multiset.count_eq_zero.mpr hm]; exact Nat.zero_le _

private lemma list_extract_two {α : Type*} (P : α → Bool) (L : List α)
    (h2 : (L.filter P).length = 2) :
    ∃ (a b : α) (rest : List α), P a = true ∧ P b = true ∧
      (L : Multiset α) = a ::ₘ b ::ₘ (rest : Multiset α) := by
  induction L with
  | nil => simp at h2
  | cons x xs ih =>
    simp only [List.filter_cons] at h2
    cases hx : P x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h2
      obtain ⟨a, b, rest, ha, hb, hperm⟩ := ih h2
      refine ⟨a, b, x :: rest, ha, hb, ?_⟩
      change x ::ₘ (xs : Multiset α) = a ::ₘ b ::ₘ x ::ₘ (rest : Multiset α)
      rw [hperm, Multiset.cons_swap x a, Multiset.cons_swap x b]
    · simp only [hx, ↓reduceIte, List.length_cons] at h2
      have h1 : (xs.filter P).length = 1 := by omega
      have hne : xs.filter P ≠ [] := fun h0 => by simp [h0] at h1
      obtain ⟨b, hb_mem⟩ := List.exists_mem_of_ne_nil _ hne
      rw [List.mem_filter] at hb_mem
      rcases hb_mem with ⟨hb_xs, hbP⟩
      obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hb_xs
      refine ⟨x, b, l1 ++ l2, hx, hbP, ?_⟩
      simp [Multiset.cons_coe, Multiset.cons_swap]

private lemma list_extract_one {α : Type*} (P : α → Bool) (L : List α)
    (h1 : 0 < (L.filter P).length) :
    ∃ (a : α) (rest : List α), P a = true ∧
      (L : Multiset α) = a ::ₘ (rest : Multiset α) := by
  have hne : L.filter P ≠ [] := List.ne_nil_of_length_pos h1
  obtain ⟨a, ha_mem⟩ := List.exists_mem_of_ne_nil _ hne
  rw [List.mem_filter] at ha_mem
  rcases ha_mem with ⟨ha_L, haP⟩
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ha_L
  refine ⟨a, l1 ++ l2, haP, ?_⟩
  simp [Multiset.cons_coe]

private lemma multiset_map_sum_eq {α : Type*} (f : α → Int) (L1 L2 : List α)
    (h : (L1 : Multiset α) = (L2 : Multiset α)) :
    (L1.map f).sum = (L2.map f).sum := by
  have h1 : ((L1.map f : List Int) : Multiset Int) = ((L2.map f : List Int) : Multiset Int) := by
    rw [← Multiset.map_coe, ← Multiset.map_coe, h]
  have h2 := congrArg Multiset.sum h1
  simpa using h2

private lemma list_sum_nonneg (L : List Int) (h : ∀ x ∈ L, 0 ≤ x) : 0 ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.sum_cons]
    have ha := h a List.mem_cons_self
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private lemma cycle_exists_feasible {h p : Nat} (hp : Nat.Prime p)
    (C : Matrix (Fin h) (Fin h) (ZMod p)) (w : Fin h → Int)
    (h0 : ∀ T : Finset (Fin h),
      Matrix.det (C.submatrix (fun i : ↥T => i.val) (fun j : ↥T => j.val)) ≠ 0 →
      0 ≤ ∑ i ∈ T, w i) :
    ∀ (U : Finset (Fin h)), IsCycle C U → ∀ x ∈ U,
      ∃ T ⊆ U, x ∈ T ∧
        Matrix.det (C.submatrix (fun i : ↥T => i.val) (fun j : ↥T => j.val)) ≠ 0 ∧
        (∑ i ∈ T, w i) ≤ ∑ i ∈ U, w i := by
  intro U
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    intro hcyc x hx
    have hnonneg_lt : ∀ V : Finset (Fin h), V.card < n → IsCycle C V → 0 ≤ ∑ i ∈ V, w i := by
      intro V hVlt hVcyc
      by_cases hVe : V = ∅
      · subst hVe; simp
      · obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hVe
        obtain ⟨T, -, -, hTf, hTw⟩ := ih V.card hVlt V rfl hVcyc y hy
        exact le_trans (h0 T hTf) hTw
    by_cases hdet : Matrix.det (C.submatrix (fun i : ↥U => i.val) (fun j : ↥U => j.val)) ≠ 0
    · exact ⟨U, Finset.Subset.rfl, hx, hdet, le_rfl⟩
    · push_neg at hdet
      rcases hcyc with ⟨σ, hσ, hσ_tr⟩
      obtain ⟨τ, hτ_ne, hτ⟩ := det_eq_zero_exists_other_perm hp σ hσ hdet
      obtain ⟨cs, hcs_ne, hcs_nd, hU1_ssub, hM_le⟩ := short_cycle_of_ne_perm σ τ hτ_ne hσ hσ_tr hτ
      let U1 := cs.toFinset
      let M : Multiset (Fin h × Fin h) := (cycleEdgeList cs : Multiset (Fin h × Fin h))
      let G : Multiset (Fin h × Fin h) := permEdges σ + permEdges τ
      let G' : Multiset (Fin h × Fin h) := G - M
      have hG'_add : G' + M = G := Multiset.sub_add_cancel hM_le
      have hG_edges : ∀ e ∈ G, e.1 ∈ U ∧ e.2 ∈ U ∧ C e.1 e.2 ≠ 0 := by
        intro e he
        rcases Multiset.mem_add.mp he with h1 | h2
        · unfold permEdges at h1
          rw [Multiset.mem_map] at h1
          rcases h1 with ⟨i, -, rfl⟩
          exact ⟨i.2, (σ i).2, hσ i⟩
        · unfold permEdges at h2
          rw [Multiset.mem_map] at h2
          rcases h2 with ⟨i, -, rfl⟩
          exact ⟨i.2, (τ i).2, hτ i⟩
      have hU1_cyc : IsCycle C U1 :=
        isCycle_of_list cs hcs_ne hcs_nd (fun e he => (hG_edges e (Multiset.mem_of_le hM_le (Multiset.mem_coe.mpr he))).2.2)
      have hM_fst : ∀ u : Fin h, (M.filter (fun e => e.1 = u)).card = if u ∈ U1 then 1 else 0 := by
        intro u
        have h1 : (M.filter (fun e => e.1 = u)).card = Multiset.count u (M.map Prod.fst) := by
          rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
          congr 1; exact Multiset.filter_congr fun _ _ => eq_comm
        rw [h1]
        have hmap : M.map Prod.fst = (cs : Multiset (Fin h)) := by
          change ((cycleEdgeList cs).map Prod.fst : Multiset (Fin h)) = _
          rw [cycleEdgeList_map_fst]
        rw [hmap]
        by_cases hu : u ∈ U1
        · rw [if_pos hu]
          exact (Multiset.nodup_iff_count_eq_one.mp (Multiset.coe_nodup.mpr hcs_nd)) u
            (Multiset.mem_coe.mpr (List.mem_toFinset.mp hu))
        · rw [if_neg hu]
          exact Multiset.count_eq_zero.mpr (fun hm => hu (List.mem_toFinset.mpr (Multiset.mem_coe.mp hm)))
      have hM_snd : ∀ u : Fin h, (M.filter (fun e => e.2 = u)).card = if u ∈ U1 then 1 else 0 := by
        intro u
        have h1 : (M.filter (fun e => e.2 = u)).card = Multiset.count u (M.map Prod.snd) := by
          rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
          congr 1; exact Multiset.filter_congr fun _ _ => eq_comm
        rw [h1]
        have hmap : M.map Prod.snd = (cs : Multiset (Fin h)) := cycleEdgeList_map_snd cs
        rw [hmap]
        by_cases hu : u ∈ U1
        · rw [if_pos hu]
          exact (Multiset.nodup_iff_count_eq_one.mp (Multiset.coe_nodup.mpr hcs_nd)) u
            (Multiset.mem_coe.mpr (List.mem_toFinset.mp hu))
        · rw [if_neg hu]
          exact Multiset.count_eq_zero.mpr (fun hm => hu (List.mem_toFinset.mpr (Multiset.mem_coe.mp hm)))
      have hG_fst : ∀ u : Fin h, (G.filter (fun e => e.1 = u)).card = if u ∈ U then 2 else 0 := by
        intro u
        simp only [G, Multiset.filter_add, Multiset.card_add, permEdges_fst]
        split_ifs <;> omega
      have hG_snd : ∀ u : Fin h, (G.filter (fun e => e.2 = u)).card = if u ∈ U then 2 else 0 := by
        intro u
        simp only [G, Multiset.filter_add, Multiset.card_add, permEdges_snd]
        split_ifs <;> omega
      have hbal' : ∀ u : Fin h,
          (G'.filter (fun e => e.1 = u)).card = (G'.filter (fun e => e.2 = u)).card := by
        intro u
        have h1 : (G'.filter (fun e => e.1 = u)).card + (M.filter (fun e => e.1 = u)).card =
            (G.filter (fun e => e.1 = u)).card := by
          rw [← Multiset.card_add, ← Multiset.filter_add, hG'_add]
        have h2 : (G'.filter (fun e => e.2 = u)).card + (M.filter (fun e => e.2 = u)).card =
            (G.filter (fun e => e.2 = u)).card := by
          rw [← Multiset.card_add, ← Multiset.filter_add, hG'_add]
        rw [hM_fst u, hG_fst u] at h1
        rw [hM_snd u, hG_snd u] at h2
        omega
      obtain ⟨L', hL'_cyc, hL'_cnt⟩ := euler_cycle_decomp U G'
        (fun e he => hG_edges e (Multiset.mem_of_le (Multiset.sub_le_self _ _) he)) hbal'
      let Lall := U1 :: L'
      have hLall_cyc : ∀ V ∈ Lall, V ⊆ U ∧ IsCycle C V := by
        intro V hV
        rcases List.mem_cons.mp hV with rfl | hV'
        · exact ⟨hU1_ssub.subset, hU1_cyc⟩
        · exact hL'_cyc V hV'
      have hLall_cnt : ∀ u : Fin h,
          (Lall.filter (fun V => decide (u ∈ V))).length = if u ∈ U then 2 else 0 := by
        intro u
        have h1 : (G'.filter (fun e => e.1 = u)).card + (M.filter (fun e => e.1 = u)).card =
            (G.filter (fun e => e.1 = u)).card := by
          rw [← Multiset.card_add, ← Multiset.filter_add, hG'_add]
        rw [hM_fst u, hG_fst u, ← hL'_cnt u] at h1
        simp only [Lall, List.filter_cons]
        by_cases hu1 : u ∈ U1 <;> by_cases hu2 : u ∈ U
        · simp [hu1, hu2] at h1 ⊢; omega
        · exact absurd (hU1_ssub.subset hu1) hu2
        · simp [hu1, hu2] at h1 ⊢; omega
        · simp [hu1, hu2] at h1 ⊢; omega
      have hLall_sum : (Lall.map (fun V => ∑ i ∈ V, w i)).sum = 2 * ∑ i ∈ U, w i := by
        rw [list_weight_sum]
        have h1 : ∑ u : Fin h, ((Lall.filter (fun V => decide (u ∈ V))).length : Int) * w u =
            ∑ u : Fin h, (if u ∈ U then 2 * w u else 0) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [hLall_cnt u]
          split_ifs <;> simp
        rw [h1, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
      by_cases hUin : U ∈ L'
      · obtain ⟨l1, l2, hL'_eq⟩ := List.append_of_mem hUin
        let Lrem := U1 :: (l1 ++ l2)
        have hLall_mset : (Lall : Multiset (Finset (Fin h))) = U ::ₘ (Lrem : Multiset (Finset (Fin h))) := by
          dsimp only [Lall, Lrem]
          rw [hL'_eq]
          change U1 ::ₘ ((l1 : Multiset _) + (U ::ₘ (l2 : Multiset _))) =
            U ::ₘ U1 ::ₘ ((l1 : Multiset _) + (l2 : Multiset _))
          rw [Multiset.add_cons, Multiset.cons_swap U1 U]
        have hLrem_sum : (Lrem.map (fun V => ∑ i ∈ V, w i)).sum = ∑ i ∈ U, w i := by
          have h1 := multiset_map_sum_eq (fun V => ∑ i ∈ V, w i) Lall (U :: Lrem)
            (by simpa [Multiset.cons_coe] using hLall_mset)
          simp only [List.map_cons, List.sum_cons] at h1
          omega
        have hLrem_cnt : ∀ u : Fin h,
            (Lrem.filter (fun V => decide (u ∈ V))).length = if u ∈ U then 1 else 0 := by
          intro u
          have h1 : ((Lall.filter (fun V => decide (u ∈ V))) : Multiset (Finset (Fin h))).card =
              (((U :: Lrem).filter (fun V => decide (u ∈ V))) : Multiset (Finset (Fin h))).card := by
            congr 1
            rw [← Multiset.filter_coe, ← Multiset.filter_coe, hLall_mset]
            rfl
          simp only [Multiset.coe_card, hLall_cnt u, List.filter_cons] at h1
          split_ifs at h1 <;> simp_all <;> omega
        have hLrem_sub : ∀ V ∈ Lrem, V ⊂ U ∧ IsCycle C V := by
          intro V hV
          have hVin : V ∈ Lall := by
            have : V ∈ (Lall : Multiset (Finset (Fin h))) := by
              rw [hLall_mset]; exact Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hV)
            exact Multiset.mem_coe.mp this
          have hVprop := hLall_cyc V hVin
          refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hVprop.1, ?_⟩, hVprop.2⟩
          intro hVU
          rw [hVU] at hV
          obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil cs hcs_ne
          have hyU1 : y ∈ U1 := List.mem_toFinset.mpr hy
          have hyU : y ∈ U := hU1_ssub.subset hyU1
          have hcnt := hLrem_cnt y
          rw [if_pos hyU] at hcnt
          have hU_in_tail : U ∈ l1 ++ l2 := by
            rcases List.mem_cons.mp hV with hU1eq | htail
            · exact absurd hU1eq.symm hU1_ssub.ne
            · exact htail
          have hlen_tail : 0 < ((l1 ++ l2).filter (fun W => decide (y ∈ W))).length := by
            apply List.length_pos_of_ne_nil
            intro hnil
            have hmem : U ∈ (l1 ++ l2).filter (fun W => decide (y ∈ W)) :=
              List.mem_filter.mpr ⟨hU_in_tail, decide_eq_true hyU⟩
            rw [hnil] at hmem; simp at hmem
          simp only [Lrem, List.filter_cons, decide_eq_true hyU1, ↓reduceIte, List.length_cons] at hcnt
          omega
        have hpos_x : 0 < (Lrem.filter (fun V => decide (x ∈ V))).length := by
          rw [hLrem_cnt x, if_pos hx]; omega
        obtain ⟨Vx, rest, hVx_x, hmset⟩ := list_extract_one (fun V => decide (x ∈ V)) Lrem hpos_x
        have hVx_mem : Vx ∈ Lrem := Multiset.mem_coe.mp (hmset ▸ Multiset.mem_cons_self _ _)
        have hrest_nonneg : 0 ≤ (rest.map (fun V => ∑ i ∈ V, w i)).sum := by
          apply list_sum_nonneg
          intro z hz
          rw [List.mem_map] at hz
          rcases hz with ⟨V, hVrest, rfl⟩
          have hVrem : V ∈ Lrem := Multiset.mem_coe.mp (hmset ▸ Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hVrest))
          have hVp := hLrem_sub V hVrem
          exact hnonneg_lt V (by rw [← hn]; exact Finset.card_lt_card hVp.1) hVp.2
        have hsum_eq := multiset_map_sum_eq (fun V => ∑ i ∈ V, w i) Lrem (Vx :: rest)
          (by simpa [Multiset.cons_coe] using hmset)
        simp only [List.map_cons, List.sum_cons] at hsum_eq
        have hVx_p := hLrem_sub Vx hVx_mem
        obtain ⟨T, hTV, hTx, hTdet, hTw⟩ :=
          ih Vx.card (by rw [← hn]; exact Finset.card_lt_card hVx_p.1) Vx rfl hVx_p.2 x (of_decide_eq_true hVx_x)
        exact ⟨T, hTV.trans hVx_p.1.subset, hTx, hTdet, by omega⟩
      · have hLall_sub : ∀ V ∈ Lall, V ⊂ U ∧ IsCycle C V := by
          intro V hV
          rcases List.mem_cons.mp hV with rfl | hV'
          · exact ⟨hU1_ssub, hU1_cyc⟩
          · have hVp := hL'_cyc V hV'
            exact ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hVp.1, fun hEq => hUin (hEq ▸ hV')⟩, hVp.2⟩
        have hcnt_x : (Lall.filter (fun V => decide (x ∈ V))).length = 2 := by
          rw [hLall_cnt x, if_pos hx]
        obtain ⟨Va, Vb, rest, hVa_x, hVb_x, hmset⟩ := list_extract_two (fun V => decide (x ∈ V)) Lall hcnt_x
        have hVa_mem : Va ∈ Lall := Multiset.mem_coe.mp (hmset ▸ Multiset.mem_cons_self _ _)
        have hVb_mem : Vb ∈ Lall :=
          Multiset.mem_coe.mp (hmset ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
        have hrest_nonneg : 0 ≤ (rest.map (fun V => ∑ i ∈ V, w i)).sum := by
          apply list_sum_nonneg
          intro z hz
          rw [List.mem_map] at hz
          rcases hz with ⟨V, hVrest, rfl⟩
          have hVall : V ∈ Lall :=
            Multiset.mem_coe.mp (hmset ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hVrest)))
          have hVp := hLall_sub V hVall
          exact hnonneg_lt V (by rw [← hn]; exact Finset.card_lt_card hVp.1) hVp.2
        have hsum_eq := multiset_map_sum_eq (fun V => ∑ i ∈ V, w i) Lall (Va :: Vb :: rest)
          (by simpa [Multiset.cons_coe] using hmset)
        simp only [List.map_cons, List.sum_cons] at hsum_eq
        by_cases hle : (∑ i ∈ Va, w i) ≤ ∑ i ∈ U, w i
        · have hVap := hLall_sub Va hVa_mem
          obtain ⟨T, hTV, hTx, hTdet, hTw⟩ :=
            ih Va.card (by rw [← hn]; exact Finset.card_lt_card hVap.1) Va rfl hVap.2 x (of_decide_eq_true hVa_x)
          exact ⟨T, hTV.trans hVap.1.subset, hTx, hTdet, by omega⟩
        · have hle_b : (∑ i ∈ Vb, w i) ≤ ∑ i ∈ U, w i := by omega
          have hVbp := hLall_sub Vb hVb_mem
          obtain ⟨T, hTV, hTx, hTdet, hTw⟩ :=
            ih Vb.card (by rw [← hn]; exact Finset.card_lt_card hVbp.1) Vb rfl hVbp.2 x (of_decide_eq_true hVb_x)
          exact ⟨T, hTV.trans hVbp.1.subset, hTx, hTdet, by omega⟩

private lemma feasible_exists_cycle {h p : Nat} (hp : Nat.Prime p)
    (C : Matrix (Fin h) (Fin h) (ZMod p)) (w : Fin h → Int)
    (h0 : ∀ T : Finset (Fin h),
      Matrix.det (C.submatrix (fun i : ↥T => i.val) (fun j : ↥T => j.val)) ≠ 0 →
      0 ≤ ∑ i ∈ T, w i)
    (T : Finset (Fin h)) (x : Fin h) (hx : x ∈ T)
    (hdet : Matrix.det (C.submatrix (fun i : ↥T => i.val) (fun j : ↥T => j.val)) ≠ 0) :
    ∃ U ⊆ T, x ∈ U ∧ IsCycle C U ∧ (∑ i ∈ U, w i) ≤ ∑ i ∈ T, w i := by
  obtain ⟨σ, hσ⟩ := det_ne_zero_exists_perm hdet
  have hE : ∀ e ∈ permEdges σ, e.1 ∈ T ∧ e.2 ∈ T ∧ C e.1 e.2 ≠ 0 := by
    intro e he
    unfold permEdges at he
    rw [Multiset.mem_map] at he
    rcases he with ⟨i, -, rfl⟩
    exact ⟨i.2, (σ i).2, hσ i⟩
  have hbal : ∀ u : Fin h,
      ((permEdges σ).filter (fun e => e.1 = u)).card = ((permEdges σ).filter (fun e => e.2 = u)).card := by
    intro u; rw [permEdges_fst, permEdges_snd]
  obtain ⟨L, hL_cyc, hL_cnt⟩ := euler_cycle_decomp T (permEdges σ) hE hbal
  have hL_sum : (L.map (fun V => ∑ i ∈ V, w i)).sum = ∑ i ∈ T, w i := by
    rw [list_weight_sum]
    have h1 : ∑ u : Fin h, ((L.filter (fun V => decide (u ∈ V))).length : Int) * w u =
        ∑ u : Fin h, (if u ∈ T then w u else 0) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hL_cnt u, permEdges_fst]
      split_ifs <;> simp
    rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
  have hpos_x : 0 < (L.filter (fun V => decide (x ∈ V))).length := by
    rw [hL_cnt x, permEdges_fst, if_pos hx]; omega
  obtain ⟨Ux, rest, hUx_x, hmset⟩ := list_extract_one (fun V => decide (x ∈ V)) L hpos_x
  have hUx_mem : Ux ∈ L := Multiset.mem_coe.mp (hmset ▸ Multiset.mem_cons_self _ _)
  have hrest_nonneg : 0 ≤ (rest.map (fun V => ∑ i ∈ V, w i)).sum := by
    apply list_sum_nonneg
    intro z hz
    rw [List.mem_map] at hz
    rcases hz with ⟨V, hVrest, rfl⟩
    have hVL : V ∈ L := Multiset.mem_coe.mp (hmset ▸ Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hVrest))
    by_cases hVe : V = ∅
    · subst hVe; simp
    · obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hVe
      obtain ⟨T', -, -, hT'f, hT'w⟩ := cycle_exists_feasible hp C w h0 V (hL_cyc V hVL).2 y hy
      exact le_trans (h0 T' hT'f) hT'w
  have hsum_eq := multiset_map_sum_eq (fun V => ∑ i ∈ V, w i) L (Ux :: rest)
    (by simpa [Multiset.cons_coe] using hmset)
  simp only [List.map_cons, List.sum_cons] at hsum_eq
  exact ⟨Ux, (hL_cyc Ux hUx_mem).1, of_decide_eq_true hUx_x, (hL_cyc Ux hUx_mem).2, by omega⟩

end PEqualNP.Outside.L_lib_2577_aux

theorem PEqualNP.Outside.L_lib_2577 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (h p : Nat), Nat.Prime p →
  ∀ (C : Matrix (Fin h) (Fin h) (ZMod p)) (w : Fin h → Int),
    let feasible := fun T : Finset (Fin h) =>
      Matrix.det (C.submatrix (fun i : ↥T => i.val) (fun j : ↥T => j.val)) ≠ 0
    let cycle := fun U : Finset (Fin h) => ∃ σ : Equiv.Perm ↥U,
      (∀ i : ↥U, C i.val (σ i).val ≠ 0) ∧
      ∀ i j : ↥U, ∃ l : Nat, (σ^[l]) i = j
    (∀ T : Finset (Fin h), feasible T → 0 ≤ ∑ i ∈ T, w i) →
    ∀ (A : Finset (Fin h)) (x : Fin h) (b : Int) (r : Nat),
      (∃ T ⊆ A, x ∈ T ∧ T.card ≤ r ∧ feasible T ∧ (∑ i ∈ T, w i) ≤ b) ↔
      ∃ U ⊆ A, x ∈ U ∧ U.card ≤ r ∧ cycle U ∧ (∑ i ∈ U, w i) ≤ b := by
  intro h p hp C w
  dsimp only
  intro h0 A x b r
  have hdet_eq : ∀ T : Finset (Fin h),
      @Matrix.det (↥T) (fun a b => Classical.propDecidable (a = b)) (Finset.Subtype.fintype T) (ZMod p) (ZMod.commRing p)
        (C.submatrix (fun i : ↥T => i.val) (fun j : ↥T => j.val)) =
      Matrix.det (C.submatrix (fun i : ↥T => i.val) (fun j : ↥T => j.val)) := by
    intro T
    congr 1
  have h0' : ∀ T : Finset (Fin h),
      Matrix.det (C.submatrix (fun i : ↥T => i.val) (fun j : ↥T => j.val)) ≠ 0 →
      0 ≤ ∑ i ∈ T, w i := fun T hT => h0 T (by rw [hdet_eq T]; exact hT)
  constructor
  · rintro ⟨T, hTA, hxT, hTr, hTf, hTw⟩
    have hTf' : Matrix.det (C.submatrix (fun i : ↥T => i.val) (fun j : ↥T => j.val)) ≠ 0 := by
      rw [← hdet_eq T]; exact hTf
    obtain ⟨U, hUT, hxU, hUcyc, hUw⟩ :=
      PEqualNP.Outside.L_lib_2577_aux.feasible_exists_cycle hp C w h0' T x hxT hTf'
    exact ⟨U, hUT.trans hTA, hxU, (Finset.card_le_card hUT).trans hTr, hUcyc, hUw.trans hTw⟩
  · rintro ⟨U, hUA, hxU, hUr, hUcyc, hUw⟩
    obtain ⟨T, hTU, hxT, hTf', hTw⟩ :=
      PEqualNP.Outside.L_lib_2577_aux.cycle_exists_feasible hp C w h0' U hUcyc x hxU
    have hTf : @Matrix.det (↥T) (fun a b => Classical.propDecidable (a = b)) (Finset.Subtype.fintype T) (ZMod p) (ZMod.commRing p)
        (C.submatrix (fun i : ↥T => i.val) (fun j : ↥T => j.val)) ≠ 0 := by
      rw [hdet_eq T]; exact hTf'
    exact ⟨T, hTU.trans hUA, hxT, (Finset.card_le_card hTU).trans hUr, hTf, hTw.trans hUw⟩
