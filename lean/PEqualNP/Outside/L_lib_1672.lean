import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_1672_aux

open Classical

-- =========================================================================
-- 1. Binomial coefficient unimodality around t = (s + 2) / 3
-- =========================================================================

private lemma choose_le_succ_of_le_half {s k : Nat} (hk : 2 * (k + 1) ≤ s) :
    s.choose k ≤ s.choose (k + 1) := by
  have hrec : s.choose (k + 1) * (k + 1) = s.choose k * (s - k) := by
    have := Nat.choose_succ_right_eq s k
    linarith
  have hle : k + 1 ≤ s - k := by omega
  have hmul : s.choose k * (k + 1) ≤ s.choose (k + 1) * (k + 1) := by
    rw [hrec]
    exact Nat.mul_le_mul_left _ hle
  exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)

private lemma choose_mono_le_half {s a b : Nat} (hab : a ≤ b) (hb : 2 * b ≤ s) :
    s.choose a ≤ s.choose b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact le_rfl
  | succ b ih =>
    by_cases h : a = b + 1
    · rw [h]
    · have hab' : a ≤ b := by omega
      exact le_trans (ih hab' (by omega)) (choose_le_succ_of_le_half hb)

private lemma choose_ge_third {s a : Nat} (hs : 2 ≤ s)
    (hlo : (s + 2) / 3 ≤ a) (hhi : a ≤ s - (s + 2) / 3) :
    s.choose ((s + 2) / 3) ≤ s.choose a := by
  by_cases ha : 2 * a ≤ s
  · exact choose_mono_le_half hlo ha
  · have hsa : s - a ≤ s := Nat.sub_le s a
    have hsym : s.choose a = s.choose (s - a) := (Nat.choose_symm (by omega : a ≤ s)).symm
    rw [hsym]
    exact choose_mono_le_half (by omega) (by omega)

private lemma choose_le_third {s a : Nat} (hs : 2 ≤ s) (has : a ≤ s)
    (hside : a ≤ (s + 2) / 3 ∨ s - (s + 2) / 3 ≤ a) :
    s.choose a ≤ s.choose ((s + 2) / 3) := by
  have ht : 2 * ((s + 2) / 3) ≤ s := by omega
  rcases hside with h1 | h2
  · exact choose_mono_le_half h1 ht
  · have hsym : s.choose a = s.choose (s - a) := (Nat.choose_symm has).symm
    rw [hsym]
    exact choose_mono_le_half (by omega) ht

-- =========================================================================
-- 2. Binary row-tree helpers
-- =========================================================================

private lemma tree_contains_singletons {n : Nat} (T : Finset (Finset (Fin n)))
    (hne : ∀ U ∈ T, U.Nonempty)
    (hsplit : ∀ U ∈ T, 2 ≤ U.card → ∃ L ∈ T, ∃ R ∈ T, Disjoint L R ∧ L ∪ R = U) :
    ∀ U ∈ T, ∀ i ∈ U, ({i} : Finset (Fin n)) ∈ T := by
  suffices ∀ (k : Nat) (U : Finset (Fin n)), U.card = k → U ∈ T → ∀ i ∈ U, ({i} : Finset (Fin n)) ∈ T by
    intro U hU i hi
    exact this U.card U rfl hU i hi
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro U hcard hU i hi
    by_cases h1 : k ≤ 1
    · have hk1 : U.card = 1 := by
        have hpos : 0 < U.card := Finset.card_pos.mpr ⟨i, hi⟩
        omega
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hk1
      rw [hj] at hi hU
      rw [Finset.mem_singleton.mp hi]
      exact hU
    · obtain ⟨L, hLT, R, hRT, hdisj, hunion⟩ := hsplit U hU (by omega)
      have hcard_sum : L.card + R.card = U.card := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hLpos : 0 < L.card := Finset.card_pos.mpr (hne L hLT)
      have hRpos : 0 < R.card := Finset.card_pos.mpr (hne R hRT)
      rw [← hunion, Finset.mem_union] at hi
      rcases hi with hiL | hiR
      · exact ih L.card (by omega) L rfl hLT i hiL
      · exact ih R.card (by omega) R rfl hRT i hiR

private lemma tree_exists_mid_weight {n : Nat} (T : Finset (Finset (Fin n)))
    (hne : ∀ U ∈ T, U.Nonempty)
    (hsplit : ∀ U ∈ T, 2 ≤ U.card → ∃ L ∈ T, ∃ R ∈ T, Disjoint L R ∧ L ∪ R = U)
    (B : Finset (Fin n)) (bound : Nat) (hbound : 1 ≤ bound) :
    ∀ S ∈ T, bound < (S ∩ B).card →
      ∃ U ∈ T, (U ∩ B).card ≤ bound ∧ bound < 2 * (U ∩ B).card := by
  suffices ∀ (k : Nat) (S : Finset (Fin n)), S.card = k → S ∈ T → bound < (S ∩ B).card →
      ∃ U ∈ T, (U ∩ B).card ≤ bound ∧ bound < 2 * (U ∩ B).card by
    intro S hS hgt
    exact this S.card S rfl hS hgt
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hcard hS hgt
    have hSge2 : 2 ≤ S.card := by
      have hle : (S ∩ B).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
      omega
    obtain ⟨L, hLT, R, hRT, hdisj, hunion⟩ := hsplit S hS hSge2
    have hcard_sum : L.card + R.card = S.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hLpos : 0 < L.card := Finset.card_pos.mpr (hne L hLT)
    have hRpos : 0 < R.card := Finset.card_pos.mpr (hne R hRT)
    have hw_sum : (L ∩ B).card + (R ∩ B).card = (S ∩ B).card := by
      rw [← hunion, Finset.union_inter_distrib_right,
          Finset.card_union_of_disjoint (hdisj.mono Finset.inter_subset_left Finset.inter_subset_left)]
    by_cases hLR : (R ∩ B).card ≤ (L ∩ B).card
    · by_cases hLle : (L ∩ B).card ≤ bound
      · exact ⟨L, hLT, hLle, by omega⟩
      · exact ih L.card (by omega) L rfl hLT (by omega)
    · by_cases hRle : (R ∩ B).card ≤ bound
      · exact ⟨R, hRT, hRle, by omega⟩
      · exact ih R.card (by omega) R rfl hRT (by omega)

-- =========================================================================
-- 3. Single-block clique and cycle permutation counts
-- =========================================================================

private lemma exists_perm_image_eq {s : Nat} (A B : Finset (Fin s)) (hcard : A.card = B.card) :
    ∃ σ : Equiv.Perm (Fin s), A.image σ = B := by
  have hc_card : Aᶜ.card = Bᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hcard]
  have e1 : {x : Fin s // x ∈ A} ≃ {x : Fin s // x ∈ B} :=
    Fintype.equivOfCardEq (by simp [hcard])
  have e2 : {x : Fin s // x ∉ A} ≃ {x : Fin s // x ∉ B} :=
    Fintype.equivOfCardEq (by
      have h1 : Fintype.card {x : Fin s // x ∉ A} = Aᶜ.card := by
        rw [Fintype.card_subtype]; congr 1; ext x; simp
      have h2 : Fintype.card {x : Fin s // x ∉ B} = Bᶜ.card := by
        rw [Fintype.card_subtype]; congr 1; ext x; simp
      rw [h1, h2, hc_card])
  let f : Fin s → Fin s := fun x => if hx : x ∈ A then (e1 ⟨x, hx⟩).1 else (e2 ⟨x, hx⟩).1
  let g : Fin s → Fin s := fun y => if hy : y ∈ B then (e1.symm ⟨y, hy⟩).1 else (e2.symm ⟨y, hy⟩).1
  have hfg : Function.LeftInverse g f := by
    intro x
    dsimp only [f, g]
    by_cases hx : x ∈ A
    · rw [dif_pos hx, dif_pos (e1 ⟨x, hx⟩).2]
      have := e1.symm_apply_apply ⟨x, hx⟩
      exact congrArg Subtype.val this
    · rw [dif_neg hx, dif_neg (e2 ⟨x, hx⟩).2]
      have := e2.symm_apply_apply ⟨x, hx⟩
      exact congrArg Subtype.val this
  have hgf : Function.RightInverse g f := by
    intro y
    dsimp only [f, g]
    by_cases hy : y ∈ B
    · rw [dif_pos hy, dif_pos (e1.symm ⟨y, hy⟩).2]
      have := e1.apply_symm_apply ⟨y, hy⟩
      exact congrArg Subtype.val this
    · rw [dif_neg hy, dif_neg (e2.symm ⟨y, hy⟩).2]
      have := e2.apply_symm_apply ⟨y, hy⟩
      exact congrArg Subtype.val this
  refine ⟨⟨f, g, hfg, hgf⟩, ?_⟩
  ext y
  simp only [Finset.mem_image, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨x, hxA, rfl⟩
    dsimp only [f]; rw [dif_pos hxA]; exact (e1 ⟨x, hxA⟩).2
  · intro hyB
    refine ⟨(e1.symm ⟨y, hyB⟩).1, (e1.symm ⟨y, hyB⟩).2, ?_⟩
    dsimp only [f]; rw [dif_pos (e1.symm ⟨y, hyB⟩).2]
    exact congrArg Subtype.val (e1.apply_symm_apply ⟨y, hyB⟩)

private lemma clique_states_eq_choose {s : Nat} (A : Finset (Fin s)) :
    ((Finset.univ : Finset (Equiv.Perm (Fin s))).image (fun σ : Equiv.Perm _ => A.image ⇑σ)).card = s.choose A.card := by
  have heq : (Finset.univ : Finset (Equiv.Perm (Fin s))).image (fun σ : Equiv.Perm _ => A.image ⇑σ) =
      Finset.powersetCard A.card (Finset.univ : Finset (Fin s)) := by
    ext B
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · rintro ⟨σ, rfl⟩
      exact Finset.card_image_of_injective A σ.injective
    · intro hcard
      exact exists_perm_image_eq A B hcard.symm
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

-- Cycle adjacency & live permutations on Fin s (s ≥ 4)
private def cycleAdj (s : Nat) (u v : Fin s) : Prop :=
  u = v ∨ (u.val + 1) % s = v.val ∨ (v.val + 1) % s = u.val

private def cycleNext {s : Nat} (hs : 0 < s) (u : Fin s) : Fin s :=
  ⟨(u.val + 1) % s, Nat.mod_lt _ hs⟩

private def cyclePrev {s : Nat} (hs : 0 < s) (u : Fin s) : Fin s :=
  ⟨(u.val + s - 1) % s, Nat.mod_lt _ hs⟩

private lemma cyclePrev_cycleNext {s : Nat} (hs : 0 < s) (u : Fin s) :
    cyclePrev hs (cycleNext hs u) = u := by
  apply Fin.ext
  dsimp only [cyclePrev, cycleNext]
  by_cases h : u.val + 1 < s
  · rw [Nat.mod_eq_of_lt h, show u.val + 1 + s - 1 = u.val + s by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
  · have hu : u.val + 1 = s := by omega
    rw [hu, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : s - 1 < s)]
    omega

private lemma cycleNext_cyclePrev {s : Nat} (hs : 0 < s) (u : Fin s) :
    cycleNext hs (cyclePrev hs u) = u := by
  apply Fin.ext
  dsimp only [cycleNext, cyclePrev]
  by_cases h : u.val = 0
  · rw [h, zero_add, Nat.mod_eq_of_lt (by omega : s - 1 < s),
        show s - 1 + 1 = s by omega, Nat.mod_self]
  · rw [show u.val + s - 1 = (u.val - 1) + s by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : u.val - 1 < s),
        show u.val - 1 + 1 = u.val by omega, Nat.mod_eq_of_lt u.isLt]

private def cycleNextPerm {s : Nat} (hs : 0 < s) : Equiv.Perm (Fin s) :=
  ⟨cycleNext hs, cyclePrev hs, cyclePrev_cycleNext hs, cycleNext_cyclePrev hs⟩

private def cyclePrevPerm {s : Nat} (hs : 0 < s) : Equiv.Perm (Fin s) :=
  (cycleNextPerm hs).symm

private lemma cycleAdj_iff {s : Nat} (hs : 0 < s) (u v : Fin s) :
    cycleAdj s u v ↔ v = u ∨ v = cycleNext hs u ∨ v = cyclePrev hs u := by
  constructor
  · rintro (rfl | h1 | h2)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Fin.ext h1.symm))
    · right; right
      have h : cycleNext hs v = u := Fin.ext h2
      rw [← h, cyclePrev_cycleNext]
  · rintro (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · right; right
      exact congrArg Fin.val (cycleNext_cyclePrev hs u)

private lemma cycleNext_ne_self {s : Nat} (hs : 2 ≤ s) (u : Fin s) :
    cycleNext (by omega) u ≠ u := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [cycleNext] at hv
  by_cases hlt : u.val + 1 < s
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have : u.val + 1 = s := by omega
    rw [this, Nat.mod_self] at hv; omega

private lemma cycleNext_ne_prev {s : Nat} (hs : 3 ≤ s) (u : Fin s) :
    cycleNext (by omega) u ≠ cyclePrev (by omega) u := by
  intro h
  have h2 : cycleNext (by omega) (cycleNext (by omega) u) = u := by
    rw [h, cycleNext_cyclePrev]
  have hv := congrArg Fin.val h2
  dsimp only [cycleNext] at hv
  by_cases h1 : u.val + 1 < s
  · rw [Nat.mod_eq_of_lt h1] at hv
    by_cases h2' : u.val + 1 + 1 < s
    · rw [Nat.mod_eq_of_lt h2'] at hv; omega
    · have : u.val + 1 + 1 = s := by omega
      rw [this, Nat.mod_self] at hv; omega
  · have hu : u.val + 1 = s := by omega
    rw [hu, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : 1 < s)] at hv
    omega

private lemma cycleNext_iter_surj {s : Nat} (hs : 0 < s) (u v : Fin s) :
    ∃ k : Nat, ((cycleNext hs)^[k]) u = v := by
  have hval : ∀ k : Nat, (((cycleNext hs)^[k]) u).val = (u.val + k) % s := by
    intro k
    induction k with
    | zero => simp [Nat.mod_eq_of_lt u.isLt]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [cycleNext]
      rw [ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  refine ⟨(v.val + s - u.val) % s, Fin.ext ?_⟩
  rw [hval, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h : u.val + (v.val + s - u.val) = v.val + s := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]

private noncomputable def cycleLive (s : Nat) : Finset (Equiv.Perm (Fin s)) :=
  Finset.univ.filter (fun σ => ∀ u, cycleAdj s u (σ u))

private lemma cycleNextPerm_mem_live {s : Nat} (hs : 0 < s) : cycleNextPerm hs ∈ cycleLive s := by
  simp only [cycleLive, Finset.mem_filter, Finset.mem_univ, true_and]
  intro u; exact Or.inr (Or.inl rfl)

private lemma cyclePrevPerm_mem_live {s : Nat} (hs : 0 < s) : cyclePrevPerm hs ∈ cycleLive s := by
  simp only [cycleLive, Finset.mem_filter, Finset.mem_univ, true_and]
  intro u; rw [cycleAdj_iff hs]; exact Or.inr (Or.inr rfl)

private lemma cycleSwap_mem_live {s : Nat} (hs : 0 < s) (u : Fin s) :
    Equiv.swap u (cycleNext hs u) ∈ cycleLive s := by
  simp only [cycleLive, Finset.mem_filter, Finset.mem_univ, true_and]
  intro x
  by_cases hx1 : x = u
  · subst hx1; rw [Equiv.swap_apply_left]; exact Or.inr (Or.inl rfl)
  · by_cases hx2 : x = cycleNext hs u
    · subst hx2; rw [Equiv.swap_apply_right, cycleAdj_iff hs]
      exact Or.inr (Or.inr (cyclePrev_cycleNext hs u).symm)
    · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]; exact Or.inl rfl

private lemma cycleLive_next_of_step {s : Nat} (hs : 3 ≤ s) {σ : Equiv.Perm (Fin s)}
    (hσ : σ ∈ cycleLive s) (u0 : Fin s)
    (h1 : σ u0 = cycleNext (by omega) u0) (hu0 : σ (σ u0) ≠ u0) :
    σ = cycleNextPerm (by omega) := by
  have hs0 : 0 < s := by omega
  have hadj : ∀ u, σ u = u ∨ σ u = cycleNext hs0 u ∨ σ u = cyclePrev hs0 u := fun u =>
    (cycleAdj_iff hs0 u (σ u)).mp ((Finset.mem_filter.mp hσ).2 u)
  have hiter : ∀ k : Nat, σ (((cycleNext hs0)^[k]) u0) = cycleNext hs0 (((cycleNext hs0)^[k]) u0) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => exact h1
      | succ k1 =>
        have hk1 : σ (((cycleNext hs0)^[k1]) u0) = cycleNext hs0 (((cycleNext hs0)^[k1]) u0) := ih k1 (by omega)
        rw [Function.iterate_succ_apply']
        rcases hadj (cycleNext hs0 (((cycleNext hs0)^[k1]) u0)) with ha | hb | hc
        · exfalso
          have := σ.injective (hk1.trans ha.symm)
          exact cycleNext_ne_self (by omega) _ this.symm
        · exact hb
        · exfalso
          rw [cyclePrev_cycleNext] at hc
          cases k1 with
          | zero =>
            simp only [Function.iterate_zero, id_eq] at hc
            exact hu0 (by rw [h1, hc])
          | succ k2 =>
            have hk2 : σ (((cycleNext hs0)^[k2]) u0) = cycleNext hs0 (((cycleNext hs0)^[k2]) u0) := ih k2 (by omega)
            rw [Function.iterate_succ_apply'] at hc
            have hinj := σ.injective (hk2.trans hc.symm)
            have hne := cycleNext_ne_prev hs (cycleNext hs0 (((cycleNext hs0)^[k2]) u0))
            rw [cyclePrev_cycleNext] at hne
            exact hne hinj.symm
  apply Equiv.ext; intro v
  obtain ⟨k, rfl⟩ := cycleNext_iter_surj hs0 u0 v
  exact hiter k

private lemma cycleLive_symm {s : Nat} {σ : Equiv.Perm (Fin s)} (hσ : σ ∈ cycleLive s) :
    σ.symm ∈ cycleLive s := by
  simp only [cycleLive, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
  intro u
  have h := hσ (σ.symm u)
  rw [Equiv.apply_symm_apply] at h
  rcases h with h1 | h2 | h3
  · exact Or.inl h1.symm
  · exact Or.inr (Or.inr h2)
  · exact Or.inr (Or.inl h3)

private lemma cycleLive_dichotomy {s : Nat} (hs : 3 ≤ s) {σ : Equiv.Perm (Fin s)}
    (hσ : σ ∈ cycleLive s) :
    σ = cycleNextPerm (by omega) ∨ σ = cyclePrevPerm (by omega) ∨ (∀ u, σ (σ u) = u) := by
  have hs0 : 0 < s := by omega
  have hadj : ∀ u, σ u = u ∨ σ u = cycleNext hs0 u ∨ σ u = cyclePrev hs0 u := fun u =>
    (cycleAdj_iff hs0 u (σ u)).mp ((Finset.mem_filter.mp hσ).2 u)
  by_cases hinv : ∀ u, σ (σ u) = u
  · exact Or.inr (Or.inr hinv)
  · push_neg at hinv
    obtain ⟨u0, hu0⟩ := hinv
    rcases hadj u0 with h0 | h1 | h2
    · exfalso; apply hu0; rw [h0, h0]
    · exact Or.inl (cycleLive_next_of_step hs hσ u0 h1 hu0)
    · right; left
      have h1' : σ.symm (cyclePrev hs0 u0) = cycleNext hs0 (cyclePrev hs0 u0) := by
        rw [← h2, Equiv.symm_apply_apply, h2, cycleNext_cyclePrev]
      have hu0' : σ.symm (σ.symm (cyclePrev hs0 u0)) ≠ cyclePrev hs0 u0 := by
        intro heq
        apply hu0
        have := congrArg σ (congrArg σ heq)
        simp only [Equiv.apply_symm_apply] at this
        rw [← h2] at this
        exact σ.injective this.symm
      have hsym := cycleLive_next_of_step hs (cycleLive_symm hσ) (cyclePrev hs0 u0) h1' hu0'
      apply Equiv.ext; intro v
      have := congrArg Equiv.symm hsym
      simpa [cyclePrevPerm] using congrFun (congrArg DFunLike.coe this) v

private lemma cycle_symmDiff_swap {s : Nat} (hs : 0 < s) (A : Finset (Fin s)) (u : Fin s)
    (hcross : (u ∈ A ∧ cycleNext hs u ∉ A) ∨ (u ∉ A ∧ cycleNext hs u ∈ A)) :
    symmDiff A (A.image (Equiv.swap u (cycleNext hs u))) = {u, cycleNext hs u} := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  have hmem : (∃ y ∈ A, Equiv.swap u (cycleNext hs u) y = x) ↔ Equiv.swap u (cycleNext hs u) x ∈ A := by
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨Equiv.swap u (cycleNext hs u) x, hx, by simp⟩
  rw [hmem]
  by_cases hx1 : x = u
  · subst hx1; rw [Equiv.swap_apply_left]; rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  · by_cases hx2 : x = cycleNext hs u
    · subst hx2; rw [Equiv.swap_apply_right]; rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]; simp [hx1, hx2]

private lemma cycle_states_ge_six {s : Nat} (hs : 4 ≤ s) (A : Finset (Fin s))
    (hlo : 2 ≤ A.card) (hhi : A.card ≤ s - 2) :
    6 ≤ ((cycleLive s).image (fun σ : Equiv.Perm _ => A.image ⇑σ)).card := by
  have hs0 : 0 < s := by omega
  let Fp : Finset (Fin s) := Finset.univ.filter (fun u => u ∈ A ∧ cycleNext hs0 u ∉ A)
  let Fm : Finset (Fin s) := Finset.univ.filter (fun u => u ∉ A ∧ cycleNext hs0 u ∈ A)
  let F : Finset (Fin s) := Fp ∪ Fm
  have hdisj_pm : Disjoint Fp Fm := by
    rw [Finset.disjoint_left]; intro u h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  -- Prove Fp.card = Fm.card by telescoping sum over Fin s!
  have hcard_pm : Fp.card = Fm.card := by
    have hsum_eq : (∑ u : Fin s, if cycleNext hs0 u ∈ A then (1 : Int) else 0) =
        ∑ u : Fin s, if u ∈ A then (1 : Int) else 0 :=
      Equiv.sum_comp (cycleNextPerm hs0) (fun u => if u ∈ A then (1 : Int) else 0)
    have hdiff0 : ∑ u : Fin s, ((if u ∈ A then (1 : Int) else 0) - (if cycleNext hs0 u ∈ A then 1 else 0)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    have hsplit : ∑ u : Fin s, ((if u ∈ A then (1 : Int) else 0) - (if cycleNext hs0 u ∈ A then 1 else 0)) =
        (Fp.card : Int) - (Fm.card : Int) := by
      have h1 : (Fp.card : Int) = ∑ u : Fin s, if u ∈ A ∧ cycleNext hs0 u ∉ A then (1 : Int) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2 : (Fm.card : Int) = ∑ u : Fin s, if u ∉ A ∧ cycleNext hs0 u ∈ A then (1 : Int) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases hu : u ∈ A <;> by_cases hn : cycleNext hs0 u ∈ A <;> simp [hu, hn]
    omega
  -- Prove Fp.Nonempty (since 2 ≤ A.card ≤ s - 2)!
  have hFp_ne : Fp.Nonempty := by
    obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hAc_pos : 0 < Aᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
    obtain ⟨b, hbAc⟩ := Finset.card_pos.mp hAc_pos
    have hbA : b ∉ A := Finset.mem_compl.mp hbAc
    obtain ⟨k, hk⟩ := cycleNext_iter_surj hs0 a b
    have hex : ∀ m : Nat, ((cycleNext hs0)^[m]) a ∉ A → ∃ j < m, ((cycleNext hs0)^[j]) a ∈ A ∧
        cycleNext hs0 (((cycleNext hs0)^[j]) a) ∉ A := by
      intro m
      induction m with
      | zero => simp [haA]
      | succ m ihm =>
        intro hm
        by_cases hprev : ((cycleNext hs0)^[m]) a ∈ A
        · exact ⟨m, Nat.lt_succ_self m, hprev, by rwa [← Function.iterate_succ_apply' (cycleNext hs0) m a]⟩
        · obtain ⟨j, hj, h1, h2⟩ := ihm hprev
          exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
    obtain ⟨j, _, h1, h2⟩ := hex k (hk.symm ▸ hbA)
    exact ⟨((cycleNext hs0)^[j]) a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
  have hF_cross : ∀ u ∈ F, (u ∈ A ∧ cycleNext hs0 u ∉ A) ∨ (u ∉ A ∧ cycleNext hs0 u ∈ A) := by
    intro u hu
    rcases Finset.mem_union.mp hu with h1 | h2
    · exact Or.inl (Finset.mem_filter.mp h1).2
    · exact Or.inr (Finset.mem_filter.mp h2).2
  by_cases h2 : 2 ≤ Fp.card
  · -- Case 1: |Fp| ≥ 2, so |F| ≥ 4! Take {id} ∪ {swap u (next u) | u ∈ F} ∪ {swap i1 (next i1) * swap i2 (next i2)}!
    have hF_ge4 : 4 ≤ F.card := by rw [Finset.card_union_of_disjoint hdisj_pm]; omega
    obtain ⟨i1, hi1F⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
    let forbid : Finset (Fin s) := {cyclePrev hs0 i1, i1, cycleNext hs0 i1}
    have hforb_le : forbid.card ≤ 3 := by
      exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
    have hrem_pos : 0 < (F \ forbid).card := by
      have := Finset.card_sdiff_add_card_inter F forbid
      have hle : (F ∩ forbid).card ≤ forbid.card := Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨i2, hi2_mem⟩ := Finset.card_pos.mp hrem_pos
    have hi2F : i2 ∈ F := (Finset.mem_sdiff.mp hi2_mem).1
    have hi2_nf : i2 ∉ forbid := (Finset.mem_sdiff.mp hi2_mem).2
    have hi2_ne_i1 : i2 ≠ i1 := fun h => hi2_nf (by simp [forbid, h])
    have hi2_ne_next : i2 ≠ cycleNext hs0 i1 := fun h => hi2_nf (by simp [forbid, h])
    have hi2_ne_prev : i2 ≠ cyclePrev hs0 i1 := fun h => hi2_nf (by simp [forbid, h])
    have hnext2_ne_i1 : cycleNext hs0 i2 ≠ i1 := fun h => hi2_ne_prev (by rw [← h, cyclePrev_cycleNext])
    have hnext2_ne_next1 : cycleNext hs0 i2 ≠ cycleNext hs0 i1 := fun h =>
      hi2_ne_i1 ((cycleNextPerm hs0).injective h)
    let σ12 : Equiv.Perm (Fin s) := Equiv.swap i1 (cycleNext hs0 i1) * Equiv.swap i2 (cycleNext hs0 i2)
    have hσ12_live : σ12 ∈ cycleLive s := by
      simp only [cycleLive, Finset.mem_filter, Finset.mem_univ, true_and]
      intro x
      dsimp only [σ12, Equiv.Perm.mul_apply]
      by_cases hx2 : x = i2
      · subst hx2
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hnext2_ne_i1 hnext2_ne_next1]
        exact Or.inr (Or.inl rfl)
      · by_cases hx2n : x = cycleNext hs0 i2
        · subst hx2n
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hi2_ne_i1 hi2_ne_next, cycleAdj_iff hs0]
          exact Or.inr (Or.inr (cyclePrev_cycleNext hs0 i2).symm)
        · rw [Equiv.swap_apply_of_ne_of_ne hx2 hx2n]
          exact (Finset.mem_filter.mp (cycleSwap_mem_live hs0 i1)).2 x
    have hsd_12 : symmDiff A (A.image σ12) = {i1, cycleNext hs0 i1, i2, cycleNext hs0 i2} := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      have hinv12 : ∀ z, σ12 (σ12 z) = z := by
        intro z; dsimp only [σ12, Equiv.Perm.mul_apply]
        by_cases hz2 : z = i2
        · subst hz2; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hnext2_ne_i1 hnext2_ne_next1,
            Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hi2_ne_i1 hi2_ne_next]
        · by_cases hz2n : z = cycleNext hs0 i2
          · subst hz2n; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hi2_ne_i1 hi2_ne_next,
              Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hnext2_ne_i1 hnext2_ne_next1]
          · rw [Equiv.swap_apply_of_ne_of_ne hz2 hz2n]
            by_cases hz1 : z = i1
            · subst hz1; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hi2_ne_next.symm hnext2_ne_next1.symm, Equiv.swap_apply_right]
            · by_cases hz1n : z = cycleNext hs0 i1
              · subst hz1n; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hi2_ne_i1.symm hnext2_ne_i1.symm, Equiv.swap_apply_left]
              · rw [Equiv.swap_apply_of_ne_of_ne hz1 hz1n, Equiv.swap_apply_of_ne_of_ne hz2 hz2n, Equiv.swap_apply_of_ne_of_ne hz1 hz1n]
      have hmem : (∃ y ∈ A, σ12 y = x) ↔ σ12 x ∈ A := by
        constructor
        · rintro ⟨y, hy, rfl⟩; rw [hinv12]; exact hy
        · intro hx; exact ⟨σ12 x, hx, hinv12 x⟩
      rw [hmem]
      have hc1 := hF_cross i1 hi1F
      have hc2 := hF_cross i2 hi2F
      by_cases hx1 : x = i1
      · subst x
        have hval : σ12 i1 = cycleNext hs0 i1 := by
          dsimp only [σ12, Equiv.Perm.mul_apply]
          rw [Equiv.swap_apply_of_ne_of_ne hi2_ne_i1.symm hnext2_ne_i1.symm, Equiv.swap_apply_left]
        rw [hval]; rcases hc1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      · by_cases hx1n : x = cycleNext hs0 i1
        · subst x
          have hval : σ12 (cycleNext hs0 i1) = i1 := by
            dsimp only [σ12, Equiv.Perm.mul_apply]
            rw [Equiv.swap_apply_of_ne_of_ne hi2_ne_next.symm hnext2_ne_next1.symm, Equiv.swap_apply_right]
          rw [hval]; rcases hc1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
        · by_cases hx2 : x = i2
          · subst x
            have hval : σ12 i2 = cycleNext hs0 i2 := by
              dsimp only [σ12, Equiv.Perm.mul_apply]
              rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hnext2_ne_i1 hnext2_ne_next1]
            rw [hval]; rcases hc2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
          · by_cases hx2n : x = cycleNext hs0 i2
            · subst x
              have hval : σ12 (cycleNext hs0 i2) = i2 := by
                dsimp only [σ12, Equiv.Perm.mul_apply]
                rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hi2_ne_i1 hi2_ne_next]
              rw [hval]; rcases hc2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
            · have hval : σ12 x = x := by
                dsimp only [σ12, Equiv.Perm.mul_apply]
                rw [Equiv.swap_apply_of_ne_of_ne hx2 hx2n, Equiv.swap_apply_of_ne_of_ne hx1 hx1n]
              rw [hval]; simp [hx1, hx1n, hx2, hx2n]
    let imgF : Finset (Finset (Fin s)) := F.image (fun u => A.image (Equiv.swap u (cycleNext hs0 u)))
    have himgF_card : imgF.card = F.card := by
      refine Finset.card_image_of_injOn (fun u hu v hv heq => ?_)
      have hsd := congrArg (symmDiff A) heq
      rw [cycle_symmDiff_swap hs0 A u (hF_cross u hu), cycle_symmDiff_swap hs0 A v (hF_cross v hv)] at hsd
      have hu_mem : u ∈ ({v, cycleNext hs0 v} : Finset (Fin s)) := hsd ▸ Finset.mem_insert_self u _
      have hun_mem : cycleNext hs0 u ∈ ({v, cycleNext hs0 v} : Finset (Fin s)) :=
        hsd ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem hun_mem
      rcases hu_mem with rfl | h1
      · rfl
      · rcases hun_mem with h2 | h2
        · exfalso
          exact cycleNext_ne_prev (by omega) v (by rw [← h1, ← cyclePrev_cycleNext hs0 u, h2])
        · exact (cycleNextPerm hs0).injective h2
    have hA_not_imgF : A ∉ imgF := by
      simp only [imgF, Finset.mem_image, not_exists, not_and]
      intro u hu heq
      have hsd := congrArg (symmDiff A) heq
      rw [cycle_symmDiff_swap hs0 A u (hF_cross u hu), symmDiff_self, Finset.bot_eq_empty] at hsd
      have : u ∈ (∅ : Finset (Fin s)) := hsd ▸ Finset.mem_insert_self u _
      exact Finset.notMem_empty u this
    have h12_not_imgF : A.image σ12 ∉ imgF := by
      simp only [imgF, Finset.mem_image, not_exists, not_and]
      intro u hu heq
      have hsd := congrArg (fun S => (symmDiff A S).card) heq
      rw [cycle_symmDiff_swap hs0 A u (hF_cross u hu), hsd_12,
          Finset.card_pair (cycleNext_ne_self (by omega) u).symm] at hsd
      have h4 : ({i1, cycleNext hs0 i1, i2, cycleNext hs0 i2} : Finset (Fin s)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_pair (cycleNext_ne_self (by omega) i2).symm]
        · simp [hi2_ne_next.symm, hnext2_ne_next1.symm]
        · simp [(cycleNext_ne_self (by omega) i1).symm, hi2_ne_i1.symm, hnext2_ne_i1.symm]
      omega
    have h12_ne_A : A.image σ12 ≠ A := by
      intro heq
      have hsd := congrArg (symmDiff A) heq
      rw [hsd_12, symmDiff_self, Finset.bot_eq_empty] at hsd
      have : i1 ∈ (∅ : Finset (Fin s)) := hsd ▸ Finset.mem_insert_self i1 _
      exact Finset.notMem_empty i1 this
    have hsub : insert A (insert (A.image σ12) imgF) ⊆ (cycleLive s).image (fun σ : Equiv.Perm _ => A.image ⇑σ) := by
      intro S hS
      simp only [Finset.mem_insert, imgF, Finset.mem_image] at hS ⊢
      rcases hS with rfl | rfl | ⟨u, _, rfl⟩
      · exact ⟨1, by simp only [cycleLive, Finset.mem_filter, Finset.mem_univ, true_and]; intro u; exact Or.inl rfl, by simp⟩
      · exact ⟨σ12, hσ12_live, rfl⟩
      · exact ⟨Equiv.swap u (cycleNext hs0 u), cycleSwap_mem_live hs0 u, rfl⟩
    have hcard_ins : (insert A (insert (A.image σ12) imgF)).card = F.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [h12_ne_A.symm, hA_not_imgF]),
          Finset.card_insert_of_notMem h12_not_imgF, himgF_card]
    have hle := Finset.card_le_card hsub
    omega
  · -- Case 2: |Fp| = 1 and |Fm| = 1!
    have hFp1 : Fp.card = 1 := by have := Finset.card_pos.mpr hFp_ne; omega
    have hFm1 : Fm.card = 1 := by omega
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hFp1
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hFm1
    have hq_mem : q ∈ Fp := hq_eq ▸ Finset.mem_singleton_self q
    have hp_mem : p ∈ Fm := hp_eq ▸ Finset.mem_singleton_self p
    have hqA : q ∈ A := (Finset.mem_filter.mp hq_mem).2.1
    have hqnA : cycleNext hs0 q ∉ A := (Finset.mem_filter.mp hq_mem).2.2
    have hpA : p ∉ A := (Finset.mem_filter.mp hp_mem).2.1
    have hpnA : cycleNext hs0 p ∈ A := (Finset.mem_filter.mp hp_mem).2.2
    let a := cycleNext hs0 p
    let b := cycleNext hs0 q
    have haA : a ∈ A := hpnA
    have hbA : b ∉ A := hqnA
    -- Helper: value of next^[k] u
    have hiter_val : ∀ (u : Fin s) (k : Nat), (((cycleNext hs0)^[k]) u).val = (u.val + k) % s := by
      intro u k
      induction k with
      | zero => simp [Nat.mod_eq_of_lt u.isLt]
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        dsimp only [cycleNext]
        rw [ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hiter_ne_self : ∀ (u : Fin s) (k : Nat), 1 ≤ k → k < s → ((cycleNext hs0)^[k]) u ≠ u := by
      intro u k hk1 hks heq
      have hv := congrArg Fin.val heq
      rw [hiter_val] at hv
      by_cases h : u.val + k < s
      · rw [Nat.mod_eq_of_lt h] at hv; omega
      · rw [show u.val + k = (u.val + k - s) + s by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : u.val + k - s < s)] at hv
        omega
    -- Prove a ≠ q!
    have ha_ne_q : a ≠ q := by
      intro heq
      have hnotA : ∀ k : Nat, 1 ≤ k → k < s → ((cycleNext hs0)^[k]) q ∉ A := by
        intro k
        induction k with
        | zero => omega
        | succ k ih =>
          intro hk1 hks
          cases k with
          | zero => simpa using hqnA
          | succ k' =>
            have hprev : ((cycleNext hs0)^[k' + 1]) q ∉ A := ih (by omega) (by omega)
            intro hcur
            rw [Function.iterate_succ_apply'] at hcur
            have hmem_Fm : ((cycleNext hs0)^[k' + 1]) q ∈ Fm :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev, hcur⟩
            rw [hp_eq, Finset.mem_singleton] at hmem_Fm
            have hq_hit : ((cycleNext hs0)^[k' + 2]) q = q := by
              rw [Function.iterate_succ_apply', hmem_Fm]; exact heq
            exact hiter_ne_self q (k' + 2) (by omega) hks hq_hit
      have hA_sub : A ⊆ {q} := by
        intro x hxA
        rw [Finset.mem_singleton]
        by_contra hxq
        let k := (x.val + s - q.val) % s
        have hk_lt : k < s := Nat.mod_lt _ hs0
        have hkx : ((cycleNext hs0)^[k]) q = x := by
          apply Fin.ext; rw [hiter_val]
          dsimp only [k]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show q.val + (x.val + s - q.val) = x.val + s by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
        have hk_pos : 1 ≤ k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          rw [hk0] at hkx; simp at hkx; exact hxq hkx.symm
        exact hnotA k hk_pos hk_lt (hkx.symm ▸ hxA)
      have := Finset.card_le_card hA_sub
      simp at this; omega
    -- Prove b ≠ p!
    have hb_ne_p : b ≠ p := by
      intro heq
      have hinA : ∀ k : Nat, 1 ≤ k → k < s → ((cycleNext hs0)^[k]) p ∈ A := by
        intro k
        induction k with
        | zero => omega
        | succ k ih =>
          intro hk1 hks
          cases k with
          | zero => simpa using hpnA
          | succ k' =>
            have hprev : ((cycleNext hs0)^[k' + 1]) p ∈ A := ih (by omega) (by omega)
            by_contra hcur
            rw [Function.iterate_succ_apply'] at hcur
            have hmem_Fp : ((cycleNext hs0)^[k' + 1]) p ∈ Fp :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev, hcur⟩
            rw [hq_eq, Finset.mem_singleton] at hmem_Fp
            have hp_hit : ((cycleNext hs0)^[k' + 2]) p = p := by
              rw [Function.iterate_succ_apply', hmem_Fp]; exact heq
            exact hiter_ne_self p (k' + 2) (by omega) hks hp_hit
      have hAc_sub : Aᶜ ⊆ {p} := by
        intro x hxAc
        rw [Finset.mem_singleton]
        by_contra hxp
        let k := (x.val + s - p.val) % s
        have hk_lt : k < s := Nat.mod_lt _ hs0
        have hkx : ((cycleNext hs0)^[k]) p = x := by
          apply Fin.ext; rw [hiter_val]
          dsimp only [k]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show p.val + (x.val + s - p.val) = x.val + s by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
        have hk_pos : 1 ≤ k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          rw [hk0] at hkx; simp at hkx; exact hxp hkx.symm
        exact (Finset.mem_compl.mp hxAc) (hkx ▸ hinA k hk_pos hk_lt)
      have hle := Finset.card_le_card hAc_sub
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton] at hle
      omega
    -- Now p, a, q, b are 4 pairwise distinct elements of Fin s!
    have hp_ne_a : p ≠ a := fun h => hpA (h ▸ haA)
    have hp_ne_q : p ≠ q := fun h => hpA (h ▸ hqA)
    have hp_ne_b : p ≠ b := hb_ne_p.symm
    have ha_ne_b : a ≠ b := fun h => hbA (h ▸ haA)
    have hq_ne_b : q ≠ b := fun h => hbA (h ▸ hqA)
    -- Construct the 6 live permutations and compute their symmetric differences with A!
    let σ1 : Equiv.Perm (Fin s) := 1
    let σ2 : Equiv.Perm (Fin s) := Equiv.swap p a
    let σ3 : Equiv.Perm (Fin s) := Equiv.swap q b
    let σ4 : Equiv.Perm (Fin s) := Equiv.swap p a * Equiv.swap q b
    let σ5 : Equiv.Perm (Fin s) := cycleNextPerm hs0
    let σ6 : Equiv.Perm (Fin s) := cyclePrevPerm hs0
    have hσ1 : σ1 ∈ cycleLive s := by simp only [σ1, cycleLive, Finset.mem_filter, Finset.mem_univ, true_and]; intro u; exact Or.inl rfl
    have hσ2 : σ2 ∈ cycleLive s := cycleSwap_mem_live hs0 p
    have hσ3 : σ3 ∈ cycleLive s := cycleSwap_mem_live hs0 q
    have hσ4 : σ4 ∈ cycleLive s := by
      simp only [cycleLive, Finset.mem_filter, Finset.mem_univ, true_and]
      intro x
      dsimp only [σ4, Equiv.Perm.mul_apply]
      by_cases hxq : x = q
      · subst hxq; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hp_ne_b.symm ha_ne_b.symm]
        exact Or.inr (Or.inl rfl)
      · by_cases hxb : x = b
        · subst hxb; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hp_ne_q.symm ha_ne_q.symm, cycleAdj_iff hs0]
          exact Or.inr (Or.inr (cyclePrev_cycleNext hs0 q).symm)
        · rw [Equiv.swap_apply_of_ne_of_ne hxq hxb]
          exact (Finset.mem_filter.mp hσ2).2 x
    have hσ5 : σ5 ∈ cycleLive s := cycleNextPerm_mem_live hs0
    have hσ6 : σ6 ∈ cycleLive s := cyclePrevPerm_mem_live hs0
    have hsd1 : symmDiff A (A.image σ1) = ∅ := by simp [σ1]
    have hsd2 : symmDiff A (A.image σ2) = {p, a} := cycle_symmDiff_swap hs0 A p (Or.inr ⟨hpA, haA⟩)
    have hsd3 : symmDiff A (A.image σ3) = {q, b} := cycle_symmDiff_swap hs0 A q (Or.inl ⟨hqA, hbA⟩)
    have hsd4 : symmDiff A (A.image σ4) = {p, a, q, b} := by
      have hinv4 : ∀ z, σ4 (σ4 z) = z := by
        intro z; dsimp only [σ4, Equiv.Perm.mul_apply]
        by_cases hzq : z = q
        · subst hzq; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hp_ne_b.symm ha_ne_b.symm,
            Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hp_ne_q.symm ha_ne_q.symm]
        · by_cases hzb : z = b
          · subst hzb; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hp_ne_q.symm ha_ne_q.symm,
              Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hp_ne_b.symm ha_ne_b.symm]
          · rw [Equiv.swap_apply_of_ne_of_ne hzq hzb]
            by_cases hzp : z = p
            · subst hzp; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ha_ne_q ha_ne_b, Equiv.swap_apply_right]
            · by_cases hza : z = a
              · subst hza; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hp_ne_q hp_ne_b, Equiv.swap_apply_left]
              · rw [Equiv.swap_apply_of_ne_of_ne hzp hza, Equiv.swap_apply_of_ne_of_ne hzq hzb, Equiv.swap_apply_of_ne_of_ne hzp hza]
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      have hmem : (∃ y ∈ A, σ4 y = x) ↔ σ4 x ∈ A :=
        ⟨by rintro ⟨y, hy, rfl⟩; rw [hinv4]; exact hy, fun hx => ⟨σ4 x, hx, hinv4 x⟩⟩
      rw [hmem]
      by_cases hxp : x = p
      · subst x
        have hv : σ4 p = a := by dsimp only [σ4, Equiv.Perm.mul_apply]; rw [Equiv.swap_apply_of_ne_of_ne hp_ne_q hp_ne_b, Equiv.swap_apply_left]
        rw [hv]; simp [hpA, haA]
      · by_cases hxa : x = a
        · subst x
          have hv : σ4 a = p := by dsimp only [σ4, Equiv.Perm.mul_apply]; rw [Equiv.swap_apply_of_ne_of_ne ha_ne_q ha_ne_b, Equiv.swap_apply_right]
          rw [hv]; simp [hpA, haA]
        · by_cases hxq : x = q
          · subst x
            have hv : σ4 q = b := by dsimp only [σ4, Equiv.Perm.mul_apply]; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hp_ne_b.symm ha_ne_b.symm]
            rw [hv]; simp [hqA, hbA]
          · by_cases hxb : x = b
            · subst x
              have hv : σ4 b = q := by dsimp only [σ4, Equiv.Perm.mul_apply]; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hp_ne_q.symm ha_ne_q.symm]
              rw [hv]; simp [hqA, hbA]
            · have hv : σ4 x = x := by dsimp only [σ4, Equiv.Perm.mul_apply]; rw [Equiv.swap_apply_of_ne_of_ne hxq hxb, Equiv.swap_apply_of_ne_of_ne hxp hxa]
              rw [hv]; simp [hxp, hxa, hxq, hxb]
    have hsd5 : symmDiff A (A.image σ5) = {a, b} := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      have hmem : (∃ y ∈ A, σ5 y = x) ↔ cyclePrev hs0 x ∈ A := by
        constructor
        · rintro ⟨y, hy, rfl⟩; simpa [σ5, cycleNextPerm, cyclePrev_cycleNext] using hy
        · intro hx; exact ⟨cyclePrev hs0 x, hx, cycleNext_cyclePrev hs0 x⟩
      rw [hmem]
      constructor
      · rintro (⟨hxA, hpr⟩ | ⟨hpr, hxA⟩)
        · have hmemF : cyclePrev hs0 x ∈ Fm := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr, by rw [cycleNext_cyclePrev]; exact hxA⟩
          rw [hp_eq, Finset.mem_singleton] at hmemF
          left; dsimp only [a]; rw [← hmemF, cycleNext_cyclePrev]
        · have hmemF : cyclePrev hs0 x ∈ Fp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr, by rw [cycleNext_cyclePrev]; exact hxA⟩
          rw [hq_eq, Finset.mem_singleton] at hmemF
          right; dsimp only [b]; rw [← hmemF, cycleNext_cyclePrev]
      · rintro (rfl | rfl)
        · left; exact ⟨haA, by simpa [a, cyclePrev_cycleNext] using hpA⟩
        · right; exact ⟨by simpa [b, cyclePrev_cycleNext] using hqA, hbA⟩
    have hsd6 : symmDiff A (A.image σ6) = {p, q} := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      have hmem : (∃ y ∈ A, σ6 y = x) ↔ cycleNext hs0 x ∈ A := by
        constructor
        · rintro ⟨y, hy, rfl⟩; simpa [σ6, cyclePrevPerm, cycleNextPerm, cycleNext_cyclePrev] using hy
        · intro hx; exact ⟨cycleNext hs0 x, hx, cyclePrev_cycleNext hs0 x⟩
      rw [hmem]
      constructor
      · rintro (⟨hxA, hn⟩ | ⟨hn, hxA⟩)
        · have hmemF : x ∈ Fp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA, hn⟩
          rw [hq_eq, Finset.mem_singleton] at hmemF; exact Or.inr hmemF
        · have hmemF : x ∈ Fm := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA, hn⟩
          rw [hp_eq, Finset.mem_singleton] at hmemF; exact Or.inl hmemF
      · rintro (rfl | rfl)
        · exact Or.inr ⟨haA, hpA⟩
        · exact Or.inl ⟨hqA, hbA⟩
    -- All 6 images are pairwise distinct because their symmetric differences with A are pairwise distinct!
    let S6 : Finset (Finset (Fin s)) := {A.image σ1, A.image σ2, A.image σ3, A.image σ4, A.image σ5, A.image σ6}
    have hS6_sub : S6 ⊆ (cycleLive s).image (fun σ : Equiv.Perm _ => A.image ⇑σ) := by
      intro U hU
      simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_image.mpr ⟨σ1, hσ1, rfl⟩
      · exact Finset.mem_image.mpr ⟨σ2, hσ2, rfl⟩
      · exact Finset.mem_image.mpr ⟨σ3, hσ3, rfl⟩
      · exact Finset.mem_image.mpr ⟨σ4, hσ4, rfl⟩
      · exact Finset.mem_image.mpr ⟨σ5, hσ5, rfl⟩
      · exact Finset.mem_image.mpr ⟨σ6, hσ6, rfl⟩
    have hS6_card : S6.card = 6 := by
      have hsd_inj : (S6.image (symmDiff A)).card ≤ S6.card := Finset.card_image_le
      have himg_eq : S6.image (symmDiff A) = {∅, {p, a}, {q, b}, {p, a, q, b}, {a, b}, {p, q}} := by
        simp [S6, hsd1, hsd2, hsd3, hsd4, hsd5, hsd6]
      have h6 : ({∅, {p, a}, {q, b}, {p, a, q, b}, {a, b}, {p, q}} : Finset (Finset (Fin s))).card = 6 := by
        have hne_pair : ∀ (X Y : Finset (Fin s)), (∃ x, (x ∈ X ∧ x ∉ Y) ∨ (x ∉ X ∧ x ∈ Y)) → X ≠ Y := by
          intro X Y ⟨x, hx⟩ h; subst h
          rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h2 h1
          · exact h1 h2
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_pair]
        · exact hne_pair _ _ ⟨a, Or.inl ⟨by simp, by simp [hp_ne_a.symm, ha_ne_q]⟩⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne_pair _ _ ⟨p, Or.inl ⟨by simp, by simp [hp_ne_a, hp_ne_b]⟩⟩,
                 hne_pair _ _ ⟨a, Or.inl ⟨by simp, by simp [hp_ne_a.symm, ha_ne_q]⟩⟩⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne_pair _ _ ⟨p, Or.inr ⟨by simp [hp_ne_q, hp_ne_b], by simp⟩⟩,
                 hne_pair _ _ ⟨q, Or.inl ⟨by simp, by simp [ha_ne_q.symm, hq_ne_b]⟩⟩,
                 hne_pair _ _ ⟨b, Or.inl ⟨by simp, by simp [hp_ne_b.symm, hq_ne_b.symm]⟩⟩⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne_pair _ _ ⟨p, Or.inl ⟨by simp, by simp [hp_ne_q, hp_ne_b]⟩⟩,
                 hne_pair _ _ ⟨q, Or.inr ⟨by simp [hp_ne_q.symm, ha_ne_q.symm], by simp⟩⟩,
                 hne_pair _ _ ⟨p, Or.inl ⟨by simp, by simp [hp_ne_a, hp_ne_b]⟩⟩,
                 hne_pair _ _ ⟨a, Or.inl ⟨by simp, by simp [hp_ne_a.symm, ha_ne_q]⟩⟩⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne_pair _ _ ⟨p, Or.inr ⟨by simp, by simp⟩⟩,
                 hne_pair _ _ ⟨q, Or.inr ⟨by simp, by simp⟩⟩,
                 hne_pair _ _ ⟨p, Or.inr ⟨by simp, by simp⟩⟩,
                 hne_pair _ _ ⟨a, Or.inr ⟨by simp, by simp⟩⟩,
                 hne_pair _ _ ⟨p, Or.inr ⟨by simp, by simp⟩⟩⟩
      have hle6 : S6.card ≤ 6 := by
        exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
          (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
            (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
              (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
                (le_trans (Finset.card_insert_le _ _) (by simp)) 1)) 1)) 1)) 1)
      rw [himg_eq, h6] at hsd_inj
      omega
    exact hS6_card ▸ Finset.card_le_card hS6_sub

-- Upper bound: any contiguous arc (at most 1 exit and 1 entry) has ≤ 6 cycle-live images!
private lemma cycle_arc_states_le_six {s : Nat} (hs : 4 ≤ s) (A : Finset (Fin s))
    (hcut : (Finset.univ.filter (fun u : Fin s => (u ∈ A ∧ cycleNext (by omega) u ∉ A) ∨
                                                  (u ∉ A ∧ cycleNext (by omega) u ∈ A))).card ≤ 2) :
    ((cycleLive s).image (fun σ : Equiv.Perm _ => A.image ⇑σ)).card ≤ 6 := by
  have hs0 : 0 < s := by omega
  let F : Finset (Fin s) := Finset.univ.filter (fun u : Fin s =>
    (u ∈ A ∧ cycleNext hs0 u ∉ A) ∨ (u ∉ A ∧ cycleNext hs0 u ∈ A))
  have hF_le2 : F.card ≤ 2 := hcut
  -- Pick two vertices f1, f2 covering F (if F is empty, pick 0, 0)!
  have hex_cov : ∃ f1 f2 : Fin s, F ⊆ {f1, f2} := by
    by_cases h0 : F.card = 0
    · rw [Finset.card_eq_zero.mp h0]; exact ⟨⟨0, hs0⟩, ⟨0, hs0⟩, Finset.empty_subset _⟩
    · by_cases h1 : F.card = 1
      · obtain ⟨f1, hf1⟩ := Finset.card_eq_one.mp h1
        exact ⟨f1, f1, by rw [hf1]; simp⟩
      · have h2 : F.card = 2 := by omega
        obtain ⟨f1, f2, _, hf12⟩ := Finset.card_eq_two.mp h2
        exact ⟨f1, f2, by rw [hf12]⟩
  obtain ⟨f1, f2, hFsub⟩ := hex_cov
  -- Map each involution σ ∈ cycleLive s to (decide (σ f1 = next f1), decide (σ f2 = next f2)) : Bool × Bool!
  -- Show any two involutions with the same pair give the SAME image A.image σ!
  let invSet : Finset (Equiv.Perm (Fin s)) := (cycleLive s).filter (fun σ => ∀ u, σ (σ u) = u)
  have hinv_le4 : (invSet.image (fun σ : Equiv.Perm _ => A.image ⇑σ)).card ≤ 4 := by
    let key : Equiv.Perm (Fin s) → Bool × Bool := fun σ =>
      (if σ f1 = cycleNext hs0 f1 then true else false, if σ f2 = cycleNext hs0 f2 then true else false)
    have hdet : ∀ σ1 ∈ invSet, ∀ σ2 ∈ invSet, key σ1 = key σ2 → A.image σ1 = A.image σ2 := by
      intro σ1 h1 σ2 h2 hkey
      have h1L : σ1 ∈ cycleLive s := (Finset.mem_filter.mp h1).1
      have h1I : ∀ u, σ1 (σ1 u) = u := (Finset.mem_filter.mp h1).2
      have h2L : σ2 ∈ cycleLive s := (Finset.mem_filter.mp h2).1
      have h2I : ∀ u, σ2 (σ2 u) = u := (Finset.mem_filter.mp h2).2
      have hk1 : σ1 f1 = cycleNext hs0 f1 ↔ σ2 f1 = cycleNext hs0 f1 := by
        have h := congrArg Prod.fst hkey
        dsimp only [key] at h
        by_cases ha : σ1 f1 = cycleNext hs0 f1 <;> by_cases hb : σ2 f1 = cycleNext hs0 f1 <;> simp [ha, hb] at h ⊢
      have hk2 : σ1 f2 = cycleNext hs0 f2 ↔ σ2 f2 = cycleNext hs0 f2 := by
        have h := congrArg Prod.snd hkey
        dsimp only [key] at h
        by_cases ha : σ1 f2 = cycleNext hs0 f2 <;> by_cases hb : σ2 f2 = cycleNext hs0 f2 <;> simp [ha, hb] at h ⊢
      have hF_iff : ∀ u : Fin s, u ∈ F ↔ ¬ (cycleNext hs0 u ∈ A ↔ u ∈ A) := by
        intro u
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hu : u ∈ A <;> by_cases hn : cycleNext hs0 u ∈ A <;> simp [hu, hn]
      have hchar : ∀ (σ : Equiv.Perm (Fin s)), σ ∈ cycleLive s → (∀ u, σ (σ u) = u) →
          ∀ x : Fin s, (σ x ∈ A ↔ x ∈ A) ↔
            ¬ ((x = f1 ∧ f1 ∈ F ∧ σ f1 = cycleNext hs0 f1) ∨
               (x = cycleNext hs0 f1 ∧ f1 ∈ F ∧ σ f1 = cycleNext hs0 f1) ∨
               (x = f2 ∧ f2 ∈ F ∧ σ f2 = cycleNext hs0 f2) ∨
               (x = cycleNext hs0 f2 ∧ f2 ∈ F ∧ σ f2 = cycleNext hs0 f2)) := by
        intro σ hL hI x
        have hxadj := (cycleAdj_iff hs0 x (σ x)).mp ((Finset.mem_filter.mp hL).2 x)
        have hswap_iff : ∀ u : Fin s, σ u = cycleNext hs0 u → σ (cycleNext hs0 u) = u := fun u hu => by
          rw [← hu, hI]
        constructor
        · intro heq hbad
          rcases hbad with ⟨hx, hf, hsf⟩ | ⟨hx, hf, hsf⟩ | ⟨hx, hf, hsf⟩ | ⟨hx, hf, hsf⟩
          · rw [hx, hsf] at heq; exact (hF_iff f1).mp hf heq
          · rw [hx, hswap_iff f1 hsf] at heq; exact (hF_iff f1).mp hf heq.symm
          · rw [hx, hsf] at heq; exact (hF_iff f2).mp hf heq
          · rw [hx, hswap_iff f2 hsf] at heq; exact (hF_iff f2).mp hf heq.symm
        · intro hnot
          rcases hxadj with h0 | h1' | h2'
          · rw [h0]
          · rw [h1']
            by_contra hne
            have hxF : x ∈ F := (hF_iff x).mpr hne
            have hx12 := hFsub hxF
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx12
            rcases hx12 with hxf1 | hxf2
            · exact hnot (Or.inl ⟨hxf1, hxf1 ▸ hxF, hxf1 ▸ h1'⟩)
            · exact hnot (Or.inr (Or.inr (Or.inl ⟨hxf2, hxf2 ▸ hxF, hxf2 ▸ h1'⟩)))
          · rw [h2']
            by_contra hne
            let u := cyclePrev hs0 x
            have hxu : x = cycleNext hs0 u := (cycleNext_cyclePrev hs0 x).symm
            have hsu : σ u = cycleNext hs0 u := by rw [← hxu]; dsimp only [u]; rw [← h2', hI]
            have huF : u ∈ F := (hF_iff u).mpr (by rw [← hxu]; exact fun h => hne h.symm)
            have hu12 := hFsub huF
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu12
            rcases hu12 with huf1 | huf2
            · exact hnot (Or.inr (Or.inl ⟨huf1 ▸ hxu, huf1 ▸ huF, huf1 ▸ hsu⟩))
            · exact hnot (Or.inr (Or.inr (Or.inr ⟨huf2 ▸ hxu, huf2 ▸ huF, huf2 ▸ hsu⟩)))
      ext x
      have hm1 : x ∈ A.image σ1 ↔ σ1 x ∈ A :=
        ⟨fun hx => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; rw [h1I]; exact hy,
         fun hx => Finset.mem_image.mpr ⟨σ1 x, hx, h1I x⟩⟩
      have hm2 : x ∈ A.image σ2 ↔ σ2 x ∈ A :=
        ⟨fun hx => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; rw [h2I]; exact hy,
         fun hx => Finset.mem_image.mpr ⟨σ2 x, hx, h2I x⟩⟩
      rw [hm1, hm2]
      have hc1 := hchar σ1 h1L h1I x
      have hc2 := hchar σ2 h2L h2I x
      rw [hk1, hk2] at hc1
      have heq12 : (σ1 x ∈ A ↔ x ∈ A) ↔ (σ2 x ∈ A ↔ x ∈ A) := hc1.trans hc2.symm
      by_cases hA : x ∈ A
      · simp only [hA, iff_true] at heq12; exact heq12
      · simp only [hA, iff_false] at heq12; exact not_iff_not.mp heq12
    -- Inject invSet.image (A.image ·) into Finset.univ : Finset (Bool × Bool) (card = 4)!
    have hpick : ∀ S ∈ invSet.image (fun σ : Equiv.Perm _ => A.image ⇑σ), ∃ σ ∈ invSet, A.image σ = S := fun S hS =>
      Finset.mem_image.mp hS
    let toKey : Finset (Fin s) → Bool × Bool := fun S =>
      if h : S ∈ invSet.image (fun σ : Equiv.Perm _ => A.image ⇑σ) then key (hpick S h).choose else (false, false)
    have hinj : Set.InjOn toKey (invSet.image (fun σ : Equiv.Perm _ => A.image ⇑σ)) := by
      intro S1 hS1 S2 hS2 heq
      have hS1' : S1 ∈ invSet.image (fun σ : Equiv.Perm _ => A.image ⇑σ) := Finset.mem_coe.mp hS1
      have hS2' : S2 ∈ invSet.image (fun σ : Equiv.Perm _ => A.image ⇑σ) := Finset.mem_coe.mp hS2
      dsimp only [toKey] at heq
      rw [dif_pos hS1', dif_pos hS2'] at heq
      have hs1 := (hpick S1 hS1').choose_spec
      have hs2 := (hpick S2 hS2').choose_spec
      rw [← hs1.2, ← hs2.2]
      exact hdet _ hs1.1 _ hs2.1 heq
    have hcard_eq := Finset.card_image_of_injOn hinj
    have hsub_univ : (invSet.image (fun σ : Equiv.Perm _ => A.image ⇑σ)).image toKey ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.card_le_card hsub_univ
    rw [hcard_eq] at hle
    simpa using hle
  -- Now every σ ∈ cycleLive s is either nextPerm, prevPerm, or in invSet!
  have hsub : (cycleLive s).image (fun σ : Equiv.Perm _ => A.image ⇑σ) ⊆
      insert (A.image (cycleNextPerm hs0)) (insert (A.image (cyclePrevPerm hs0)) (invSet.image (fun σ : Equiv.Perm _ => A.image ⇑σ))) := by
    intro S hS
    obtain ⟨σ, hσL, rfl⟩ := Finset.mem_image.mp hS
    rcases cycleLive_dichotomy (by omega) hσL with rfl | rfl | hinv
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨σ, Finset.mem_filter.mpr ⟨hσL, hinv⟩, rfl⟩))
  have hle := Finset.card_le_card hsub
  have hle2 := le_trans hle (Finset.card_insert_le _ _)
  have hle3 := le_trans hle2 (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
  omega

-- =========================================================================
-- 4. Cut-vertex bijection & block-cut tree decomposition
-- =========================================================================

private lemma cut_vertex_bijection {n : Nat} {E : Fin n → Fin n → Prop}
    {V1 V2 : Finset (Fin n)} {c : Fin n}
    (hc1 : c ∈ V1) (hc2 : c ∈ V2)
    (hinter : ∀ x, x ∈ V1 → x ∈ V2 → x = c)
    (hclosed : ∀ x y, E x y → (x ∈ V1 ∨ x ∈ V2) → (y ∈ V1 ∨ y ∈ V2))
    (hno_cross : ∀ x ∈ V1, ∀ y ∈ V2, x ≠ c → y ≠ c → ¬ E x y ∧ ¬ E y x)
    {π : Equiv.Perm (Fin n)} (hπ : ∀ i, E i (π i)) :
    (π c ∈ V2 → V2.image π = V2 ∧ (V1.erase c).image π = V1.erase c) ∧
    (π c ∈ V1 → V1.image π = V1 ∧ (V2.erase c).image π = V2.erase c) := by
  have hside : ∀ (A B : Finset (Fin n)), c ∈ A → c ∈ B →
      (∀ x, x ∈ A → x ∈ B → x = c) →
      (∀ x y, E x y → (x ∈ A ∨ x ∈ B) → (y ∈ A ∨ y ∈ B)) →
      (∀ x ∈ A, ∀ y ∈ B, x ≠ c → y ≠ c → ¬ E x y ∧ ¬ E y x) →
      π c ∈ B → B.image π = B ∧ (A.erase c).image π = A.erase c := by
    intro A B hca hcb hab hcl hnc hpc
    have hB_sub : B.image π ⊆ B := by
      intro y hy
      obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hy
      by_cases hxc : x = c
      · subst hxc; exact hpc
      · rcases hcl x (π x) (hπ x) (Or.inr hxB) with hA | hB
        · by_cases hpc' : π x = c
          · rw [hpc']; exact hcb
          · exfalso; exact (hnc (π x) hA x hxB hpc' hxc).2 (hπ x)
        · exact hB
    have hB_eq : B.image π = B :=
      Finset.eq_of_subset_of_card_le hB_sub (by rw [Finset.card_image_of_injective _ π.injective])
    have hA_sub : (A.erase c).image π ⊆ A.erase c := by
      intro y hy
      obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hy
      have hxc : x ≠ c := (Finset.mem_erase.mp hxA).1
      have hxA' : x ∈ A := (Finset.mem_erase.mp hxA).2
      have hpx_notB : π x ∉ B := by
        intro hpxB
        rw [← hB_eq] at hpxB
        obtain ⟨z, hzB, hz_eq⟩ := Finset.mem_image.mp hpxB
        have hzx : z = x := π.injective hz_eq
        exact hxc (hab x hxA' (hzx ▸ hzB))
      have hpx_or := hcl x (π x) (hπ x) (Or.inl hxA')
      have hpxA : π x ∈ A := hpx_or.resolve_right hpx_notB
      exact Finset.mem_erase.mpr ⟨fun h => hpx_notB (h ▸ hcb), hpxA⟩
    have hA_eq : (A.erase c).image π = A.erase c :=
      Finset.eq_of_subset_of_card_le hA_sub (by rw [Finset.card_image_of_injective _ π.injective])
    exact ⟨hB_eq, hA_eq⟩
  exact ⟨hside V1 V2 hc1 hc2 hinter hclosed hno_cross,
         hside V2 V1 hc2 hc1 (fun x h2 h1 => hinter x h1 h2)
           (fun x y hxy h => (hclosed x y hxy h.symm).symm)
           (fun x hx y hy hxc hyc => (hno_cross y hy x hx hyc hxc).symm)⟩

-- Helper: restrict a permutation fixing everything outside a set W with W.image π = W
private noncomputable def restrictPerm {n : Nat} (W : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hW : W.image π = W) : Equiv.Perm (Fin n) :=
  let f : Fin n → Fin n := fun x => if x ∈ W then π x else x
  let g : Fin n → Fin n := fun y => if y ∈ W then π.symm y else y
  have hmem_inv : ∀ y ∈ W, π.symm y ∈ W := by
    intro y hy
    rw [← hW] at hy
    obtain ⟨x, hxW, rfl⟩ := Finset.mem_image.mp hy
    simpa using hxW
  have hmem_fwd : ∀ x ∈ W, π x ∈ W := fun x hx => hW ▸ Finset.mem_image_of_mem π hx
  ⟨f, g,
    fun x => by
      dsimp only [f, g]
      by_cases hx : x ∈ W
      · rw [if_pos hx, if_pos (hmem_fwd x hx), Equiv.symm_apply_apply]
      · rw [if_neg hx, if_neg hx],
    fun y => by
      dsimp only [f, g]
      by_cases hy : y ∈ W
      · rw [if_pos hy, if_pos (hmem_inv y hy), Equiv.apply_symm_apply]
      · rw [if_neg hy, if_neg hy]⟩

-- =========================================================================
-- 5. Helper row-tree builders for peeling and clique subsets
-- =========================================================================

-- Peel a nonempty list of distinct elements (represented by a Finset + order or just Finset induction!)
private lemma exists_peel_tree {n : Nat} :
    ∀ (k : Nat) (U : Finset (Fin n)), U.card = k → U.Nonempty →
      ∃ T : Finset (Finset (Fin n)), U ∈ T ∧
        (∀ S ∈ T, S.Nonempty ∧ S ⊆ U) ∧
        (∀ S ∈ T, 2 ≤ S.card → ∃ L ∈ T, ∃ R ∈ T, Disjoint L R ∧ L ∪ R = S) := by
  intro k
  induction k with
  | zero => intro U hU hne; exact absurd (Finset.card_eq_zero.mp hU) hne.ne_empty
  | succ k ih =>
    intro U hU hne
    by_cases hk : k = 0
    · subst hk
      refine ⟨{U}, Finset.mem_singleton_self _, ?_, ?_⟩
      · intro S hS; rw [Finset.mem_singleton.mp hS]; exact ⟨hne, Finset.Subset.refl _⟩
      · intro S hS hge; rw [Finset.mem_singleton.mp hS] at hge; omega
    · obtain ⟨x, hxU⟩ := hne
      have hcard_er : (U.erase x).card = k := by have := Finset.card_erase_add_one hxU; omega
      have hne_er : (U.erase x).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨T', hU'_mem, hT'_prop, hT'_split⟩ := ih (U.erase x) hcard_er hne_er
      refine ⟨insert U (insert {x} T'), Finset.mem_insert_self _ _, ?_, ?_⟩
      · intro S hS
        simp only [Finset.mem_insert] at hS
        rcases hS with rfl | rfl | hS'
        · exact ⟨⟨x, hxU⟩, Finset.Subset.refl _⟩
        · exact ⟨Finset.singleton_nonempty x, Finset.singleton_subset_iff.mpr hxU⟩
        · exact ⟨(hT'_prop S hS').1, (hT'_prop S hS').2.trans (Finset.erase_subset x U)⟩
      · intro S hS hge
        simp only [Finset.mem_insert] at hS
        rcases hS with hSU | hSx | hS'
        · rw [hSU]
          refine ⟨{x}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), U.erase x,
                  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU'_mem), by simp, ?_⟩
          ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
          by_cases hzx : z = x
          · subst hzx; simp [hxU]
          · simp [hzx]
        · rw [hSx] at hge; simp at hge
        · obtain ⟨L, hLT, R, hRT, hdisj, hunion⟩ := hT'_split S hS' hge
          exact ⟨L, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hLT),
                 R, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hRT), hdisj, hunion⟩

-- Clique subset tree: given U ⊆ B (|B| = s ≥ 1, U.Nonempty, U.card ≤ s),
-- builds a tree T on U where every S ∈ T satisfies S.card ≤ t ∨ s - t ≤ S.card (for t = (s + 2) / 3)!
private lemma exists_clique_tree {n : Nat} (s : Nat) (hs : 1 ≤ s) :
    ∀ (k : Nat) (U : Finset (Fin n)), U.card = k → U.Nonempty → U.card ≤ s →
      (U.card ≤ (s + 2) / 3 ∨ s - (s + 2) / 3 ≤ U.card) →
      ∃ T : Finset (Finset (Fin n)), U ∈ T ∧
        (∀ S ∈ T, S.Nonempty ∧ S ⊆ U ∧ (S.card ≤ (s + 2) / 3 ∨ s - (s + 2) / 3 ≤ S.card)) ∧
        (∀ S ∈ T, 2 ≤ S.card → ∃ L ∈ T, ∃ R ∈ T, Disjoint L R ∧ L ∪ R = S) := by
  let t := (s + 2) / 3
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro U hU hne hUle hside
    by_cases hle_t : U.card ≤ t
    · obtain ⟨T, hUm, hTp, hTs⟩ := exists_peel_tree U.card U rfl hne
      refine ⟨T, hUm, ?_, hTs⟩
      intro S hS
      exact ⟨(hTp S hS).1, (hTp S hS).2, Or.inl (le_trans (Finset.card_le_card (hTp S hS).2) hle_t)⟩
    · by_cases hgt : s - t < U.card
      · -- Peel off 1 element x ∈ U so U.erase x has card U.card - 1 ≥ s - t!
        obtain ⟨x, hxU⟩ := hne
        have hcard_er : (U.erase x).card = U.card - 1 := by have := Finset.card_erase_add_one hxU; omega
        have hne_er : (U.erase x).Nonempty := Finset.card_pos.mp (by dsimp only [t] at hgt; omega)
        obtain ⟨T', hU'm, hT'p, hT's⟩ := ih (U.erase x).card (by omega) (U.erase x) rfl hne_er (by omega) (Or.inr (by dsimp only [t] at hgt; omega))
        refine ⟨insert U (insert {x} T'), Finset.mem_insert_self _ _, ?_, ?_⟩
        · intro S hS
          simp only [Finset.mem_insert] at hS
          rcases hS with rfl | rfl | hS'
          · exact ⟨⟨x, hxU⟩, Finset.Subset.refl _, Or.inr (by omega)⟩
          · exact ⟨Finset.singleton_nonempty x, Finset.singleton_subset_iff.mpr hxU, Or.inl (by simp; omega)⟩
          · exact ⟨(hT'p S hS').1, (hT'p S hS').2.1.trans (Finset.erase_subset x U), (hT'p S hS').2.2⟩
        · intro S hS hge
          simp only [Finset.mem_insert] at hS
          rcases hS with hSU | hSx | hS'
          · rw [hSU]
            refine ⟨{x}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), U.erase x,
                    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU'm), by simp, ?_⟩
            ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
            by_cases hzx : z = x
            · subst hzx; simp [hxU]
            · simp [hzx]
          · rw [hSx] at hge; simp at hge
          · obtain ⟨L, hLT, R, hRT, hdisj, hunion⟩ := hT's S hS' hge
            exact ⟨L, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hLT),
                   R, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hRT), hdisj, hunion⟩
      · -- Now t < U.card = s - t ≤ 2 * t! Split U into L (card = t) and R = U \ L (1 ≤ card ≤ t)!
        have ht_le : t ≤ U.card := by omega
        obtain ⟨L, hLU, hLcard⟩ := Finset.exists_subset_card_eq ht_le
        let R := U \ L
        have hLne : L.Nonempty := Finset.card_pos.mp (by omega)
        have hRcard : R.card = U.card - t := by
          have := Finset.card_sdiff_add_card_eq_card hLU; dsimp only [R]; omega
        have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
        have hRle_t : R.card ≤ t := by omega
        obtain ⟨TL, hLm, hTLp, hTLs⟩ := exists_peel_tree L.card L rfl hLne
        obtain ⟨TR, hRm, hTRp, hTRs⟩ := exists_peel_tree R.card R rfl hRne
        refine ⟨insert U (TL ∪ TR), Finset.mem_insert_self _ _, ?_, ?_⟩
        · intro S hS
          simp only [Finset.mem_insert, Finset.mem_union] at hS
          rcases hS with rfl | hSL | hSR
          · exact ⟨hne, Finset.Subset.refl _, hside⟩
          · exact ⟨(hTLp S hSL).1, (hTLp S hSL).2.trans hLU, Or.inl (le_trans (Finset.card_le_card (hTLp S hSL).2) (by omega))⟩
          · exact ⟨(hTRp S hSR).1, (hTRp S hSR).2.trans Finset.sdiff_subset, Or.inl (le_trans (Finset.card_le_card (hTRp S hSR).2) hRle_t)⟩
        · intro S hS hge
          simp only [Finset.mem_insert, Finset.mem_union] at hS
          rcases hS with hSU | hSL | hSR
          · rw [hSU]
            refine ⟨L, Finset.mem_insert_of_mem (Finset.mem_union_left TR hLm),
                    R, Finset.mem_insert_of_mem (Finset.mem_union_right TL hRm),
                    Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hLU⟩
          · obtain ⟨A, hAT, B, hBT, hdisj, hunion⟩ := hTLs S hSL hge
            exact ⟨A, Finset.mem_insert_of_mem (Finset.mem_union_left TR hAT),
                   B, Finset.mem_insert_of_mem (Finset.mem_union_left TR hBT), hdisj, hunion⟩
          · obtain ⟨A, hAT, B, hBT, hdisj, hunion⟩ := hTRs S hSR hge
            exact ⟨A, Finset.mem_insert_of_mem (Finset.mem_union_right TL hAT),
                   B, Finset.mem_insert_of_mem (Finset.mem_union_right TL hBT), hdisj, hunion⟩

-- Cycle arc tree: given an arc [start, start+1, ..., start+len-1] in Fin s (1 ≤ len ≤ s, s ≥ 4),
-- builds a row-tree on the image under p where EVERY node is a contiguous arc (at most 2 boundary edges)!
private def arcFinset {s : Nat} (hs : 0 < s) (start len : Nat) : Finset (Fin s) :=
  (Finset.range len).image (fun j => ⟨(start + j) % s, Nat.mod_lt _ hs⟩)

private lemma arcFinset_card {s : Nat} (hs : 0 < s) (start len : Nat) (hlen : len ≤ s) :
    (arcFinset hs start len).card = len := by
  dsimp only [arcFinset]
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro j1 hj1 j2 hj2 heq
  simp only [Finset.mem_coe, Finset.mem_range] at hj1 hj2
  have hv := congrArg Fin.val heq
  have hd : ∀ a b, a < s → b < s → (start + a) % s = (start + b) % s → a = b := by
    intro a b ha hb hmod
    have h1 : (start % s + a) % s = (start % s + b) % s := by
      rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact hmod
    set r := start % s
    have hr : r < s := Nat.mod_lt _ hs
    by_cases ha' : r + a < s <;> by_cases hb' : r + b < s
    · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h1; omega
    · rw [Nat.mod_eq_of_lt ha', show r + b = (r + b - s) + s by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : r + b - s < s)] at h1; omega
    · rw [Nat.mod_eq_of_lt hb', show r + a = (r + a - s) + s by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : r + a - s < s)] at h1; omega
    · rw [show r + a = (r + a - s) + s by omega, show r + b = (r + b - s) + s by omega,
          Nat.add_mod_right, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : r + a - s < s), Nat.mod_eq_of_lt (by omega : r + b - s < s)] at h1
      omega
  exact hd j1 j2 (by omega) (by omega) hv

private lemma arcFinset_cut_le_two {s : Nat} (hs : 4 ≤ s) (start len : Nat) (hlen : len ≤ s) :
    (Finset.univ.filter (fun u : Fin s =>
      (u ∈ arcFinset (by omega) start len ∧ cycleNext (by omega) u ∉ arcFinset (by omega) start len) ∨
      (u ∉ arcFinset (by omega) start len ∧ cycleNext (by omega) u ∈ arcFinset (by omega) start len))).card ≤ 2 := by
  have hs0 : 0 < s := by omega
  by_cases h0 : len = 0
  · subst h0
    have hemp : arcFinset hs0 start 0 = ∅ := by simp [arcFinset]
    rw [hemp]; simp
  · by_cases hall : len = s
    · subst len
      have huniv : arcFinset hs0 start s = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [arcFinset_card hs0 start s le_rfl, Fintype.card_fin])
      rw [huniv]; simp
    · let u_out : Fin s := ⟨(start + (len - 1)) % s, Nat.mod_lt _ hs0⟩
      let u_in : Fin s := cyclePrev hs0 ⟨start % s, Nat.mod_lt _ hs0⟩
      have hsub : Finset.univ.filter (fun u : Fin s =>
          (u ∈ arcFinset hs0 start len ∧ cycleNext hs0 u ∉ arcFinset hs0 start len) ∨
          (u ∉ arcFinset hs0 start len ∧ cycleNext hs0 u ∈ arcFinset hs0 start len)) ⊆ {u_out, u_in} := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hu with ⟨huA, hnA⟩ | ⟨huA, hnA⟩
        · left
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp huA
          simp only [Finset.mem_range] at hj
          by_cases hlast : j = len - 1
          · subst hlast; rfl
          · exfalso; apply hnA
            refine Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
            dsimp only [cycleNext]
            rw [Nat.mod_add_mod, Nat.add_assoc]
        · right
          obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hnA
          simp only [Finset.mem_range] at hj
          by_cases hfirst : j = 0
          · subst hfirst
            have h1 : cycleNext hs0 u = ⟨start % s, Nat.mod_lt _ hs0⟩ := hjeq.symm
            dsimp only [u_in]; rw [← h1, cyclePrev_cycleNext]
          · exfalso; apply huA
            refine Finset.mem_image.mpr ⟨j - 1, Finset.mem_range.mpr (by omega), ?_⟩
            apply (cycleNextPerm hs0).injective
            change cycleNext hs0 _ = cycleNext hs0 u
            rw [← hjeq]
            apply Fin.ext; dsimp only [cycleNext]
            rw [Nat.mod_add_mod, show start + (j - 1) + 1 = start + j by omega]
      exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)

private lemma exists_arc_tree {s : Nat} (hs : 4 ≤ s) (start : Nat) :
    ∀ (len : Nat), 1 ≤ len → len ≤ s →
      ∃ T : Finset (Finset (Fin s)), arcFinset (by omega) start len ∈ T ∧
        (∀ A ∈ T, A.Nonempty ∧ A ⊆ arcFinset (by omega) start len ∧
          ∃ st ln, 1 ≤ ln ∧ ln ≤ s ∧ A = arcFinset (by omega) st ln) ∧
        (∀ A ∈ T, 2 ≤ A.card → ∃ L ∈ T, ∃ R ∈ T, Disjoint L R ∧ L ∪ R = A) := by
  have hs0 : 0 < s := by omega
  intro len
  induction len with
  | zero => omega
  | succ len ih =>
    intro _ hle
    by_cases h0 : len = 0
    · subst h0
      refine ⟨{arcFinset hs0 start 1}, Finset.mem_singleton_self _, ?_, ?_⟩
      · intro A hA; rw [Finset.mem_singleton.mp hA]
        exact ⟨Finset.card_pos.mp (by rw [arcFinset_card hs0 start 1 (by omega)]; omega),
               Finset.Subset.refl _, start, 1, le_rfl, by omega, rfl⟩
      · intro A hA hge; rw [Finset.mem_singleton.mp hA, arcFinset_card hs0 start 1 (by omega)] at hge; omega
    · obtain ⟨T', hA'm, hT'p, hT's⟩ := ih (by omega) (by omega)
      let x : Fin s := ⟨(start + len) % s, Nat.mod_lt _ hs0⟩
      have hx_eq : ({x} : Finset (Fin s)) = arcFinset hs0 (start + len) 1 := by
        simp [arcFinset, x]
      have hx_not : x ∉ arcFinset hs0 start len := by
        intro hx
        obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hx
        simp only [Finset.mem_range] at hj
        have hcard1 := arcFinset_card hs0 start (len + 1) hle
        have hsub : arcFinset hs0 start (len + 1) ⊆ arcFinset hs0 start len := by
          intro y hy
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
          simp only [Finset.mem_range] at hi
          by_cases hil : i < len
          · exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hil, rfl⟩
          · have : i = len := by omega
            subst this; exact hx
        have hle' := Finset.card_le_card hsub
        rw [hcard1, arcFinset_card hs0 start len (by omega)] at hle'; omega
      have hunion_eq : {x} ∪ arcFinset hs0 start len = arcFinset hs0 start (len + 1) := by
        ext y; simp only [Finset.mem_union, Finset.mem_singleton, arcFinset, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨len, Nat.lt_succ_self len, rfl⟩
          · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          by_cases hjl : j < len
          · exact Or.inr ⟨j, hjl, rfl⟩
          · left
            have : j = len := by omega
            subst this; rfl
      refine ⟨insert (arcFinset hs0 start (len + 1)) (insert {x} T'), Finset.mem_insert_self _ _, ?_, ?_⟩
      · intro A hA
        simp only [Finset.mem_insert] at hA
        rcases hA with rfl | rfl | hA'
        · exact ⟨Finset.card_pos.mp (by rw [arcFinset_card hs0 start (len + 1) hle]; omega),
                 Finset.Subset.refl _, start, len + 1, by omega, hle, rfl⟩
        · exact ⟨Finset.singleton_nonempty x, by rw [← hunion_eq]; exact Finset.subset_union_left,
                 start + len, 1, le_rfl, by omega, hx_eq⟩
        · exact ⟨(hT'p A hA').1, (hT'p A hA').2.1.trans (by rw [← hunion_eq]; exact Finset.subset_union_right), (hT'p A hA').2.2⟩
      · intro A hA hge
        simp only [Finset.mem_insert] at hA
        rcases hA with hAA | hAx | hA'
        · rw [hAA]
          exact ⟨{x}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
                 arcFinset hs0 start len, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hA'm),
                 Finset.disjoint_singleton_left.mpr hx_not, hunion_eq⟩
        · rw [hAx] at hge; simp at hge
        · obtain ⟨L, hLT, R, hRT, hdisj, hunion⟩ := hT's A hA' hge
          exact ⟨L, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hLT),
                 R, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hRT), hdisj, hunion⟩

-- =========================================================================
-- 6. Embedding / pulling back permutations on a single block + main proofs
-- =========================================================================

private noncomputable def embedBlockPerm {n s : Nat} (p : Fin s → Fin n)
    (hp : Function.Injective p) (σ : Equiv.Perm (Fin s)) : Equiv.Perm (Fin n) :=
  let B : Finset (Fin n) := Finset.univ.image p
  let inv : ∀ x, x ∈ B → Fin s := fun x hx => (Finset.mem_image.mp hx).choose
  have hinv_spec : ∀ x hx, p (inv x hx) = x := fun x hx => (Finset.mem_image.mp hx).choose_spec.2
  have hinv_p : ∀ u hx, inv (p u) hx = u := fun u hx => hp (hinv_spec (p u) hx)
  let f : Fin n → Fin n := fun x => if hx : x ∈ B then p (σ (inv x hx)) else x
  let g : Fin n → Fin n := fun y => if hy : y ∈ B then p (σ.symm (inv y hy)) else y
  ⟨f, g,
    fun x => by
      dsimp only [f, g]
      by_cases hx : x ∈ B
      · have hm : p (σ (inv x hx)) ∈ B := Finset.mem_image_of_mem p (Finset.mem_univ _)
        rw [dif_pos hx, dif_pos hm, hinv_p (σ (inv x hx)) hm, Equiv.symm_apply_apply, hinv_spec x hx]
      · rw [dif_neg hx, dif_neg hx],
    fun y => by
      dsimp only [f, g]
      by_cases hy : y ∈ B
      · have hm : p (σ.symm (inv y hy)) ∈ B := Finset.mem_image_of_mem p (Finset.mem_univ _)
        rw [dif_pos hy, dif_pos hm, hinv_p (σ.symm (inv y hy)) hm, Equiv.apply_symm_apply, hinv_spec y hy]
      · rw [dif_neg hy, dif_neg hy]⟩

private lemma embedBlockPerm_apply_p {n s : Nat} (p : Fin s → Fin n)
    (hp : Function.Injective p) (σ : Equiv.Perm (Fin s)) (u : Fin s) :
    embedBlockPerm p hp σ (p u) = p (σ u) := by
  dsimp only [embedBlockPerm, Equiv.coe_fn_mk]
  have hm : p u ∈ Finset.univ.image p := Finset.mem_image_of_mem p (Finset.mem_univ u)
  rw [dif_pos hm]
  congr 1; congr 1
  exact hp (Finset.mem_image.mp hm).choose_spec.2

private lemma embedBlockPerm_apply_not_mem {n s : Nat} (p : Fin s → Fin n)
    (hp : Function.Injective p) (σ : Equiv.Perm (Fin s)) {x : Fin n}
    (hx : x ∉ Finset.univ.image p) :
    embedBlockPerm p hp σ x = x := by
  dsimp only [embedBlockPerm, Equiv.coe_fn_mk]
  rw [dif_neg hx]

private noncomputable def pullBlockPerm {n s : Nat} (p : Fin s → Fin n)
    (hp : Function.Injective p) (π : Equiv.Perm (Fin n))
    (hB : (Finset.univ.image p).image π = Finset.univ.image p) : Equiv.Perm (Fin s) :=
  let B : Finset (Fin n) := Finset.univ.image p
  let inv : ∀ x, x ∈ B → Fin s := fun x hx => (Finset.mem_image.mp hx).choose
  have hinv_spec : ∀ x hx, p (inv x hx) = x := fun x hx => (Finset.mem_image.mp hx).choose_spec.2
  have hfwd : ∀ u : Fin s, π (p u) ∈ B := by
    intro u; dsimp only [B]; rw [← hB]
    exact Finset.mem_image_of_mem π (Finset.mem_image_of_mem p (Finset.mem_univ u))
  have hbwd : ∀ v : Fin s, π.symm (p v) ∈ B := by
    intro v
    have hv : p v ∈ Finset.univ.image p := Finset.mem_image_of_mem p (Finset.mem_univ v)
    rw [← hB] at hv
    obtain ⟨x, hxB, hxeq⟩ := Finset.mem_image.mp hv
    have : π.symm (p v) = x := by rw [← hxeq, Equiv.symm_apply_apply]
    rw [this]; exact hxB
  let f : Fin s → Fin s := fun u => inv (π (p u)) (hfwd u)
  let g : Fin s → Fin s := fun v => inv (π.symm (p v)) (hbwd v)
  ⟨f, g,
    fun u => by
      dsimp only [f, g]
      have h1 : p (inv (π (p u)) (hfwd u)) = π (p u) := hinv_spec (π (p u)) (hfwd u)
      have h2 := hinv_spec (π.symm (p (inv (π (p u)) (hfwd u)))) (hbwd (inv (π (p u)) (hfwd u)))
      apply hp
      rw [h2, h1, Equiv.symm_apply_apply],
    fun v => by
      dsimp only [f, g]
      have h1 : p (inv (π.symm (p v)) (hbwd v)) = π.symm (p v) := hinv_spec (π.symm (p v)) (hbwd v)
      have h2 := hinv_spec (π (p (inv (π.symm (p v)) (hbwd v)))) (hfwd (inv (π.symm (p v)) (hbwd v)))
      apply hp
      rw [h2, h1, Equiv.apply_symm_apply]⟩

private lemma pullBlockPerm_spec {n s : Nat} (p : Fin s → Fin n)
    (hp : Function.Injective p) (π : Equiv.Perm (Fin n))
    (hB : (Finset.univ.image p).image π = Finset.univ.image p) (u : Fin s) :
    p (pullBlockPerm p hp π hB u) = π (p u) := by
  dsimp only [pullBlockPerm, Equiv.coe_fn_mk]
  have hmem : π (p u) ∈ Finset.univ.image p := by
    rw [← hB]; exact Finset.mem_image_of_mem π (Finset.mem_image_of_mem p (Finset.mem_univ u))
  exact (Finset.mem_image.mp hmem).choose_spec.2

private def Erel {n m : Nat} (s : Fin (m + 1) → Nat) (p : (idx : Fin (m + 1)) → Fin (s idx) → Fin n)
    (clique : Fin (m + 1) → Bool) (i j : Fin n) : Prop :=
  i = j ∨ ∃ idx u v, p idx u = i ∧ p idx v = j ∧
    (clique idx = true ∨ (u.val + 1) % (s idx) = v.val ∨ (v.val + 1) % (s idx) = u.val)

private lemma Erel_symm {n m : Nat} {s : Fin (m + 1) → Nat}
    {p : (idx : Fin (m + 1)) → Fin (s idx) → Fin n} {clique : Fin (m + 1) → Bool}
    {i j : Fin n} (h : Erel s p clique i j) : Erel s p clique j i := by
  rcases h with rfl | ⟨idx, u, v, hu, hv, hc⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨idx, v, u, hv, hu, ?_⟩
    rcases hc with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h3)

private lemma part_fwd {n m K : Nat} (s : Fin (m + 1) → Nat)
    (p : (idx : Fin (m + 1)) → Fin (s idx) → Fin n) (clique : Fin (m + 1) → Bool)
    (hpos_inj : ∀ idx, 0 < s idx ∧ Function.Injective (p idx))
    (hcyc4 : ∀ idx, clique idx = false → 4 ≤ s idx)
    (T : Finset (Finset (Fin n))) (huniv : Finset.univ ∈ T)
    (hT : ∀ S ∈ T, S.Nonempty ∧
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, Erel s p clique i (π i))).image
        (fun π : Equiv.Perm _ => S.image ⇑π)).card ≤ K)
    (hsplit : ∀ S ∈ T, 2 ≤ S.card → ∃ L ∈ T, ∃ R ∈ T, Disjoint L R ∧ L ∪ R = S) :
    (∀ i : Fin n, (Finset.univ.filter (fun j => Erel s p clique i j)).card ≤ K) ∧
    (∀ idx : Fin (m + 1), (if clique idx then (s idx).choose ((s idx + 2) / 3) else 6) ≤ K) := by
  let live : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, Erel s p clique i (π i))
  constructor
  · -- Singleton lower bound!
    intro i
    have hsing : ({i} : Finset (Fin n)) ∈ T :=
      tree_contains_singletons T (fun U hU => (hT U hU).1) hsplit Finset.univ huniv i (Finset.mem_univ i)
    have hK := (hT {i} hsing).2
    let nbrs : Finset (Fin n) := Finset.univ.filter (fun j => Erel s p clique i j)
    have hinj : (nbrs.image (fun j => ({j} : Finset (Fin n)))).card = nbrs.card :=
      Finset.card_image_of_injective _ Finset.singleton_injective
    have hsub : nbrs.image (fun j => ({j} : Finset (Fin n))) ⊆ live.image (fun π : Equiv.Perm _ => ({i} : Finset (Fin n)).image ⇑π) := by
      intro U hU
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hU
      have hEij : Erel s p clique i j := (Finset.mem_filter.mp hj).2
      refine Finset.mem_image.mpr ⟨Equiv.swap i j, ?_, by simp⟩
      simp only [live, Finset.mem_filter, Finset.mem_univ, true_and]
      intro x
      by_cases hx1 : x = i
      · subst hx1; rw [Equiv.swap_apply_left]; exact hEij
      · by_cases hx2 : x = j
        · subst hx2; rw [Equiv.swap_apply_right]; exact Erel_symm hEij
        · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]; exact Or.inl rfl
    have hle := Finset.card_le_card hsub
    rw [hinj] at hle
    exact le_trans hle hK
  · -- Block lower bound!
    intro idx
    let B : Finset (Fin n) := Finset.univ.image (p idx)
    have hB_card : B.card = s idx := by
      dsimp only [B]; rw [Finset.card_image_of_injective _ (hpos_inj idx).2, Finset.card_univ, Fintype.card_fin]
    -- Embedding lemma: for any S ∈ T and any set of block-live perms Lblk,
    -- states(S) ≥ (Lblk.image (fun σ : Equiv.Perm _ => A.image ⇑σ)).card where A = Finset.univ.filter (fun u => p idx u ∈ S)!
    have hblock_lb : ∀ (S : Finset (Fin n)) (Lblk : Finset (Equiv.Perm (Fin (s idx)))),
        (∀ σ ∈ Lblk, ∀ u : Fin (s idx), clique idx = true ∨ cycleAdj (s idx) u (σ u)) →
        (Lblk.image (fun σ : Equiv.Perm _ => (Finset.univ.filter (fun u => p idx u ∈ S)).image ⇑σ)).card ≤
          (live.image (fun π : Equiv.Perm _ => S.image ⇑π)).card := by
      intro S Lblk hLblk
      let A : Finset (Fin (s idx)) := Finset.univ.filter (fun u => p idx u ∈ S)
      let liftImg : Finset (Fin (s idx)) → Finset (Fin n) := fun X => X.image (p idx) ∪ (S \ B)
      have hlift_inj : Set.InjOn liftImg (Lblk.image (fun σ : Equiv.Perm _ => A.image ⇑σ)) := by
        intro X1 _ X2 _ heq
        ext v
        have hmem : p idx v ∈ liftImg X1 ↔ p idx v ∈ liftImg X2 := by rw [heq]
        have hpB : p idx v ∈ B := Finset.mem_image_of_mem (p idx) (Finset.mem_univ v)
        simp only [liftImg, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, hpB, not_true_eq_false, and_false, or_false] at hmem
        constructor
        · intro hv1
          obtain ⟨w, hw2, hweq⟩ := hmem.mp ⟨v, hv1, rfl⟩
          exact (hpos_inj idx).2 hweq ▸ hw2
        · intro hv2
          obtain ⟨w, hw1, hweq⟩ := hmem.mpr ⟨v, hv2, rfl⟩
          exact (hpos_inj idx).2 hweq ▸ hw1
      have hsub : (Lblk.image (fun σ : Equiv.Perm _ => A.image ⇑σ)).image liftImg ⊆ live.image (fun π : Equiv.Perm _ => S.image ⇑π) := by
        intro U hU
        obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hU
        obtain ⟨σ, hσL, rfl⟩ := Finset.mem_image.mp hX
        refine Finset.mem_image.mpr ⟨embedBlockPerm (p idx) (hpos_inj idx).2 σ, ?_, ?_⟩
        · simp only [live, Finset.mem_filter, Finset.mem_univ, true_and]
          intro x
          by_cases hxB : x ∈ B
          · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hxB
            rw [embedBlockPerm_apply_p]
            rcases hLblk σ hσL u with hcl | hadj
            · exact Or.inr ⟨idx, u, σ u, rfl, rfl, Or.inl hcl⟩
            · rcases hadj with heq | h1 | h2
              · left; exact congrArg (p idx) heq
              · exact Or.inr ⟨idx, u, σ u, rfl, rfl, Or.inr (Or.inl h1)⟩
              · exact Or.inr ⟨idx, u, σ u, rfl, rfl, Or.inr (Or.inr h2)⟩
          · rw [embedBlockPerm_apply_not_mem _ _ _ hxB]; exact Or.inl rfl
        · ext y
          simp only [liftImg, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff]
          constructor
          · rintro ⟨x, hxS, rfl⟩
            by_cases hxB : x ∈ B
            · left
              obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hxB
              rw [embedBlockPerm_apply_p]
              exact ⟨σ u, ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩, rfl⟩, rfl⟩
            · right
              rw [embedBlockPerm_apply_not_mem _ _ _ hxB]
              exact ⟨hxS, hxB⟩
          · rintro (⟨v, ⟨u, huA, rfl⟩, rfl⟩ | ⟨hyS, hyB⟩)
            · refine ⟨p idx u, (Finset.mem_filter.mp huA).2, embedBlockPerm_apply_p _ _ _ _⟩
            · exact ⟨y, hyS, embedBlockPerm_apply_not_mem _ _ _ hyB⟩
      have hcard_eq := Finset.card_image_of_injOn hlift_inj
      rw [← hcard_eq]
      exact Finset.card_le_card hsub
    have hA_card : ∀ S : Finset (Fin n), (Finset.univ.filter (fun u => p idx u ∈ S)).card = (S ∩ B).card := by
      intro S
      have heq : (Finset.univ.filter (fun u => p idx u ∈ S)).image (p idx) = S ∩ B := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, B]
        constructor
        · rintro ⟨u, huS, rfl⟩; exact ⟨huS, u, rfl⟩
        · rintro ⟨hxS, u, rfl⟩; exact ⟨u, hxS, rfl⟩
      rw [← heq, Finset.card_image_of_injective _ (hpos_inj idx).2]
    cases hcl : clique idx
    · -- Cycle block (s idx ≥ 4)
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hs4 : 4 ≤ s idx := hcyc4 idx hcl
      have huniv_wt : s idx - 2 < (Finset.univ ∩ B).card := by rw [Finset.univ_inter, hB_card]; omega
      obtain ⟨U, hUT, hUle, hUgt⟩ :=
        tree_exists_mid_weight T (fun S hS => (hT S hS).1) hsplit B (s idx - 2) (by omega) Finset.univ huniv huniv_wt
      have hA_lo : 2 ≤ (Finset.univ.filter (fun u => p idx u ∈ U)).card := by rw [hA_card]; omega
      have hA_hi : (Finset.univ.filter (fun u => p idx u ∈ U)).card ≤ s idx - 2 := by rw [hA_card]; omega
      have h6 := cycle_states_ge_six hs4 (Finset.univ.filter (fun u => p idx u ∈ U)) hA_lo hA_hi
      have hlb := hblock_lb U (cycleLive (s idx)) (fun σ hσ u => Or.inr ((Finset.mem_filter.mp hσ).2 u))
      exact le_trans h6 (le_trans hlb (hT U hUT).2)
    · -- Clique block
      simp only [↓reduceIte]
      by_cases hs1 : s idx = 1
      · rw [hs1]; simp only [Nat.choose_self]
        have h1 : 1 ≤ (live.image (fun π : Equiv.Perm _ => (Finset.univ : Finset (Fin n)).image ⇑π)).card :=
          Finset.card_pos.mpr ⟨Finset.univ.image (1 : Equiv.Perm (Fin n)),
            Finset.mem_image.mpr ⟨1, by simp [live, Erel], rfl⟩⟩
        exact le_trans h1 (hT Finset.univ huniv).2
      · have hs2 : 2 ≤ s idx := by have := (hpos_inj idx).1; omega
        let t := (s idx + 2) / 3
        have hbound1 : 1 ≤ s idx - t := by omega
        have huniv_wt : s idx - t < (Finset.univ ∩ B).card := by rw [Finset.univ_inter, hB_card]; omega
        obtain ⟨U, hUT, hUle, hUgt⟩ :=
          tree_exists_mid_weight T (fun S hS => (hT S hS).1) hsplit B (s idx - t) hbound1 Finset.univ huniv huniv_wt
        have hA_lo : t ≤ (Finset.univ.filter (fun u => p idx u ∈ U)).card := by rw [hA_card]; omega
        have hA_hi : (Finset.univ.filter (fun u => p idx u ∈ U)).card ≤ s idx - t := by rw [hA_card]; omega
        have hch := choose_ge_third hs2 hA_lo hA_hi
        have hcl_eq := clique_states_eq_choose (Finset.univ.filter (fun u => p idx u ∈ U))
        have hlb := hblock_lb U Finset.univ (fun _ _ _ => Or.inl hcl)
        rw [hcl_eq] at hlb
        exact le_trans hch (le_trans hlb (hT U hUT).2)

-- Prefix graph definitions for induction on blocks 0..k
private def Vpref {n m : Nat} (s : Fin (m + 1) → Nat)
    (p : (idx : Fin (m + 1)) → Fin (s idx) → Fin n) (k : Nat) : Finset (Fin n) :=
  Finset.univ.biUnion (fun idx : Fin (m + 1) => if idx.val ≤ k then Finset.univ.image (p idx) else ∅)

private def Epref {n m : Nat} (s : Fin (m + 1) → Nat)
    (p : (idx : Fin (m + 1)) → Fin (s idx) → Fin n) (clique : Fin (m + 1) → Bool)
    (k : Nat) (i j : Fin n) : Prop :=
  i = j ∨ ∃ idx : Fin (m + 1), idx.val ≤ k ∧ ∃ u v, p idx u = i ∧ p idx v = j ∧
    (clique idx = true ∨ (u.val + 1) % (s idx) = v.val ∨ (v.val + 1) % (s idx) = u.val)

private noncomputable def livePref {n m : Nat} (s : Fin (m + 1) → Nat)
    (p : (idx : Fin (m + 1)) → Fin (s idx) → Fin n) (clique : Fin (m + 1) → Bool)
    (k : Nat) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, Epref s p clique k i (π i))

private lemma part_bwd {n m K : Nat} (s : Fin (m + 1) → Nat)
    (p : (idx : Fin (m + 1)) → Fin (s idx) → Fin n) (clique : Fin (m + 1) → Bool)
    (hpos_inj : ∀ idx, 0 < s idx ∧ Function.Injective (p idx))
    (hcyc4 : ∀ idx, clique idx = false → 4 ≤ s idx)
    (hcov : ∀ i, ∃ idx j, p idx j = i)
    (hjoin : ∀ idx : Fin (m + 1), idx ≠ 0 →
      ∃! i, i ∈ Finset.univ.image (p idx) ∧ ∃ prev : Fin (m + 1), prev < idx ∧ i ∈ Finset.univ.image (p prev))
    (hdeg : ∀ i : Fin n, (Finset.univ.filter (fun j => Erel s p clique i j)).card ≤ K)
    (hblk : ∀ idx : Fin (m + 1), (if clique idx then (s idx).choose ((s idx + 2) / 3) else 6) ≤ K) :
    ∃ T : Finset (Finset (Fin n)), Finset.univ ∈ T ∧
      (∀ S ∈ T, S.Nonempty ∧
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, Erel s p clique i (π i))).image
          (fun π : Equiv.Perm _ => S.image ⇑π)).card ≤ K) ∧
      (∀ S ∈ T, 2 ≤ S.card → ∃ L ∈ T, ∃ R ∈ T, Disjoint L R ∧ L ∪ R = S) := by
  -- Helper: bound states of any subset S ⊆ bag idx when all perms in L preserve bag idx and respect block idx edges!
  have hsingle_block_bound : ∀ (idx : Fin (m + 1)) (L : Finset (Equiv.Perm (Fin n)))
      (hL_pres : ∀ π ∈ L, (Finset.univ.image (p idx)).image π = Finset.univ.image (p idx))
      (hL_edge : ∀ π (hπ : π ∈ L) (u : Fin (s idx)),
        clique idx = true ∨ cycleAdj (s idx) u (pullBlockPerm (p idx) (hpos_inj idx).2 π (hL_pres π hπ) u))
      (S : Finset (Fin n)), S ⊆ Finset.univ.image (p idx) →
      (clique idx = true → S.card ≤ (s idx + 2) / 3 ∨ s idx - (s idx + 2) / 3 ≤ S.card) →
      (clique idx = false → ∃ st ln, 1 ≤ ln ∧ ln ≤ s idx ∧ S = (arcFinset (hpos_inj idx).1 st ln).image (p idx)) →
      (L.image (fun π : Equiv.Perm _ => S.image ⇑π)).card ≤ K := by
    intro idx L hL_pres hL_edge S hSB hcl_cond hcyc_cond
    let A : Finset (Fin (s idx)) := Finset.univ.filter (fun u => p idx u ∈ S)
    have hAS : A.image (p idx) = S := by
      ext x; simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, huS, rfl⟩; exact huS
      · intro hxS; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (hSB hxS); exact ⟨u, hxS, rfl⟩
    have hA_card : A.card = S.card := by rw [← hAS, Finset.card_image_of_injective _ (hpos_inj idx).2]
    have himage_eq : ∀ π (hπ : π ∈ L),
        S.image π = (A.image (pullBlockPerm (p idx) (hpos_inj idx).2 π (hL_pres π hπ))).image (p idx) := by
      intro π hπ
      rw [← hAS, Finset.image_image, Finset.image_image]
      refine Finset.image_congr (fun u _ => ?_)
      exact (pullBlockPerm_spec (p idx) (hpos_inj idx).2 π (hL_pres π hπ) u).symm
    cases hcl : clique idx
    · -- Cycle block
      obtain ⟨st, ln, _, hln_le, hS_arc⟩ := hcyc_cond hcl
      have hA_arc : A = arcFinset (hpos_inj idx).1 st ln := by
        have : A.image (p idx) = (arcFinset (hpos_inj idx).1 st ln).image (p idx) := hAS.trans hS_arc
        ext u; constructor <;> intro hu
        · have : p idx u ∈ (arcFinset (hpos_inj idx).1 st ln).image (p idx) := this ▸ Finset.mem_image_of_mem _ hu
          obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp this
          exact (hpos_inj idx).2 hveq ▸ hv
        · have : p idx u ∈ A.image (p idx) := this.symm ▸ Finset.mem_image_of_mem _ hu
          obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp this
          exact (hpos_inj idx).2 hveq ▸ hv
      have hsub : L.image (fun π : Equiv.Perm _ => S.image ⇑π) ⊆
          ((cycleLive (s idx)).image (fun σ : Equiv.Perm _ => A.image ⇑σ)).image (fun X => X.image (p idx)) := by
        intro U hU
        obtain ⟨π, hπL, rfl⟩ := Finset.mem_image.mp hU
        rw [himage_eq π hπL]
        refine Finset.mem_image.mpr ⟨A.image (pullBlockPerm (p idx) (hpos_inj idx).2 π (hL_pres π hπL)), ?_, rfl⟩
        refine Finset.mem_image.mpr ⟨pullBlockPerm (p idx) (hpos_inj idx).2 π (hL_pres π hπL), ?_, rfl⟩
        simp only [cycleLive, Finset.mem_filter, Finset.mem_univ, true_and]
        intro u
        rcases hL_edge π hπL u with h1 | h2
        · rw [hcl] at h1; cases h1
        · exact h2
      have hle1 := le_trans (Finset.card_le_card hsub) Finset.card_image_le
      have hs4 := hcyc4 idx hcl
      have hcut := arcFinset_cut_le_two hs4 st ln hln_le
      have hle6 := cycle_arc_states_le_six hs4 A (hA_arc ▸ hcut)
      have hK := hblk idx; rw [hcl] at hK; simp only [Bool.false_eq_true, ↓reduceIte] at hK
      omega
    · -- Clique block
      have hsub : L.image (fun π : Equiv.Perm _ => S.image ⇑π) ⊆
          ((Finset.univ : Finset (Equiv.Perm (Fin (s idx)))).image (fun σ : Equiv.Perm _ => A.image ⇑σ)).image (fun X => X.image (p idx)) := by
        intro U hU
        obtain ⟨π, hπL, rfl⟩ := Finset.mem_image.mp hU
        rw [himage_eq π hπL]
        exact Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, rfl⟩
      have hle1 := le_trans (Finset.card_le_card hsub) Finset.card_image_le
      rw [clique_states_eq_choose A, hA_card] at hle1
      have hK := hblk idx; rw [hcl] at hK; simp only [↓reduceIte] at hK
      have hSle : S.card ≤ s idx := by
        have hBc : (Finset.univ.image (p idx)).card = s idx := by
          rw [Finset.card_image_of_injective _ (hpos_inj idx).2, Finset.card_univ, Fintype.card_fin]
        exact hBc ▸ Finset.card_le_card hSB
      by_cases hs1 : s idx = 1
      · have : S.card ≤ 1 := by omega
        have hch1 : (1 : Nat).choose S.card ≤ (1 : Nat).choose 1 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h0 | h1
          · rw [h0]; simp
          · rw [h1]
        rw [hs1] at hle1 hK; exact le_trans hle1 (le_trans hch1 hK)
      · have hs2 : 2 ≤ s idx := by have := (hpos_inj idx).1; omega
        exact le_trans hle1 (le_trans (choose_le_third hs2 hSle (hcl_cond hcl)) hK)
  -- Main induction on k ≤ m: build row-tree T on Vpref k with all statesPref k ≤ K!
  have hind : ∀ k : Nat, k ≤ m →
      ∃ T : Finset (Finset (Fin n)), Vpref s p k ∈ T ∧
        (∀ S ∈ T, S.Nonempty ∧ S ⊆ Vpref s p k ∧
          ((livePref s p clique k).image (fun π : Equiv.Perm _ => S.image ⇑π)).card ≤ K) ∧
        (∀ S ∈ T, 2 ≤ S.card → ∃ L ∈ T, ∃ R ∈ T, Disjoint L R ∧ L ∪ R = S) := by
    intro k
    induction k with
    | zero =>
      intro _
      let idx0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
      let B0 : Finset (Fin n) := Finset.univ.image (p idx0)
      have hV0 : Vpref s p 0 = B0 := by
        ext x; simp only [Vpref, Finset.mem_biUnion, Finset.mem_univ, true_and, B0]
        constructor
        · rintro ⟨idx, hx⟩
          by_cases h0 : idx.val ≤ 0
          · rw [if_pos h0] at hx
            have : idx = idx0 := Fin.ext (by dsimp only [idx0]; omega)
            rw [← this]; exact hx
          · rw [if_neg h0] at hx; exact absurd hx (Finset.notMem_empty _)
        · intro hx; exact ⟨idx0, by simp only [idx0, Nat.le_refl, ↓reduceIte]; exact hx⟩
      have hB0_pres : ∀ π ∈ livePref s p clique 0, B0.image π = B0 := by
        intro π hπ
        have hsub : B0.image π ⊆ B0 := by
          intro y hy
          obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hy
          rcases (Finset.mem_filter.mp hπ).2 x with hEq | ⟨idx, hidx0, u, v, _, hv, _⟩
          · rw [← hEq]; exact hxB
          · have : idx = idx0 := Fin.ext (by dsimp only [idx0]; omega)
            subst this; exact hv ▸ Finset.mem_image_of_mem (p idx0) (Finset.mem_univ v)
        exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ π.injective])
      have hB0_edge : ∀ π (hπ : π ∈ livePref s p clique 0) (u : Fin (s idx0)),
          clique idx0 = true ∨ cycleAdj (s idx0) u (pullBlockPerm (p idx0) (hpos_inj idx0).2 π (hB0_pres π hπ) u) := by
        intro π hπ u
        rcases (Finset.mem_filter.mp hπ).2 (p idx0 u) with hEq | ⟨idx, hidx0, u', v', hu', hv', hc⟩
        · right; left
          apply (hpos_inj idx0).2
          rw [pullBlockPerm_spec (p idx0) (hpos_inj idx0).2 π (hB0_pres π hπ) u, ← hEq]
        · have hidx_eq : idx = idx0 := Fin.ext (by dsimp only [idx0]; omega)
          subst hidx_eq
          have hu_eq : u' = u := (hpos_inj idx0).2 hu'
          subst u'
          have hv_eq : v' = pullBlockPerm (p idx0) (hpos_inj idx0).2 π (hB0_pres π hπ) u :=
            (hpos_inj idx0).2 (hv'.trans (pullBlockPerm_spec (p idx0) (hpos_inj idx0).2 π (hB0_pres π hπ) u).symm)
          subst v'
          rcases hc with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr h3))
      have hB0_ne : B0.Nonempty := ⟨p idx0 ⟨0, (hpos_inj idx0).1⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have hB0_card : B0.card = s idx0 := by
        dsimp only [B0]; rw [Finset.card_image_of_injective _ (hpos_inj idx0).2, Finset.card_univ, Fintype.card_fin]
      cases hcl0 : clique idx0
      · -- Cycle base block
        have hs4 := hcyc4 idx0 hcl0
        obtain ⟨TA, hAm, hTAp, hTAs⟩ := exists_arc_tree hs4 0 (s idx0) (by omega) le_rfl
        have harc_univ : arcFinset (hpos_inj idx0).1 0 (s idx0) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [arcFinset_card (hpos_inj idx0).1 0 (s idx0) le_rfl, Fintype.card_fin])
        let T : Finset (Finset (Fin n)) := TA.image (fun A => A.image (p idx0))
        refine ⟨T, ?_, ?_, ?_⟩
        · rw [hV0]; exact Finset.mem_image.mpr ⟨Finset.univ, harc_univ ▸ hAm, rfl⟩
        · intro S hS
          obtain ⟨A, hAT, rfl⟩ := Finset.mem_image.mp hS
          obtain ⟨hAne, _, st, ln, hln1, hlnle, rfl⟩ := hTAp A hAT
          refine ⟨hAne.image _, by rw [hV0]; exact Finset.image_subset_image (Finset.subset_univ _), ?_⟩
          exact hsingle_block_bound idx0 (livePref s p clique 0) hB0_pres hB0_edge _
            (Finset.image_subset_image (Finset.subset_univ _))
            (fun h => by rw [hcl0] at h; cases h)
            (fun _ => ⟨st, ln, hln1, hlnle, rfl⟩)
        · intro S hS hge
          obtain ⟨A, hAT, rfl⟩ := Finset.mem_image.mp hS
          rw [Finset.card_image_of_injective _ (hpos_inj idx0).2] at hge
          obtain ⟨L, hLT, R, hRT, hdisj, hunion⟩ := hTAs A hAT hge
          refine ⟨L.image (p idx0), Finset.mem_image_of_mem _ hLT,
                  R.image (p idx0), Finset.mem_image_of_mem _ hRT, ?_, ?_⟩
          · rw [Finset.disjoint_left]; intro x hxL hxR
            obtain ⟨u, huL, rfl⟩ := Finset.mem_image.mp hxL
            obtain ⟨v, hvR, hveq⟩ := Finset.mem_image.mp hxR
            exact Finset.disjoint_left.mp hdisj huL ((hpos_inj idx0).2 hveq ▸ hvR)
          · rw [← Finset.image_union, hunion]
      · -- Clique base block
        obtain ⟨T, hB0m, hTp, hTs⟩ := exists_clique_tree (s idx0) (hpos_inj idx0).1 B0.card B0 rfl hB0_ne (by omega)
          (Or.inr (by omega))
        refine ⟨T, hV0 ▸ hB0m, ?_, hTs⟩
        intro S hS
        refine ⟨(hTp S hS).1, hV0 ▸ (hTp S hS).2.1, ?_⟩
        exact hsingle_block_bound idx0 (livePref s p clique 0) hB0_pres hB0_edge S (hTp S hS).2.1
          (fun _ => (hTp S hS).2.2) (fun h => by rw [hcl0] at h; cases h)
    | succ k ih =>
      intro hk_le
      obtain ⟨Tprev, hVpm, hTpp, hTps⟩ := ih (by omega)
      let idx : Fin (m + 1) := ⟨k + 1, by omega⟩
      have hidx_ne0 : idx ≠ 0 := fun h => by have := congrArg Fin.val h; simp [idx] at this
      obtain ⟨c, ⟨hcB, prev, hprev_lt, hc_prev⟩, hc_uniq⟩ := hjoin idx hidx_ne0
      let V1 : Finset (Fin n) := Vpref s p k
      let V2 : Finset (Fin n) := Finset.univ.image (p idx)
      have hc1 : c ∈ V1 := by
        simp only [V1, Vpref, Finset.mem_biUnion, Finset.mem_univ, true_and]
        have hple : prev.val ≤ k := by have : prev.val < k + 1 := hprev_lt; omega
        exact ⟨prev, by rw [if_pos hple]; exact hc_prev⟩
      have hc2 : c ∈ V2 := hcB
      have hinter : ∀ x, x ∈ V1 → x ∈ V2 → x = c := by
        intro x hx1 hx2
        simp only [V1, Vpref, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx1
        obtain ⟨j, hj⟩ := hx1
        by_cases hjk : j.val ≤ k
        · rw [if_pos hjk] at hj
          exact hc_uniq x ⟨hx2, j, by show j.val < k + 1; omega, hj⟩
        · rw [if_neg hjk] at hj; exact absurd hj (Finset.notMem_empty _)
      have hV_union : Vpref s p (k + 1) = V1 ∪ V2 := by
        ext x
        simp only [Vpref, V1, V2, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj⟩
          by_cases hjk1 : j.val ≤ k + 1
          · rw [if_pos hjk1] at hj
            by_cases hjk : j.val ≤ k
            · left; exact ⟨j, by rw [if_pos hjk]; exact hj⟩
            · right; have : j = idx := Fin.ext (by dsimp only [idx]; omega); subst j; exact hj
          · rw [if_neg hjk1] at hj; exact absurd hj (Finset.notMem_empty _)
        · rintro (⟨j, hj⟩ | hx2)
          · by_cases hjk : j.val ≤ k
            · rw [if_pos hjk] at hj
              exact ⟨j, by rw [if_pos (by omega : j.val ≤ k + 1)]; exact hj⟩
            · rw [if_neg hjk] at hj; exact absurd hj (Finset.notMem_empty _)
          · exact ⟨idx, by rw [if_pos (le_refl (k + 1))]; exact hx2⟩
      have hclosed : ∀ x y, Epref s p clique (k + 1) x y → (x ∈ V1 ∨ x ∈ V2) → (y ∈ V1 ∨ y ∈ V2) := by
        intro x y hE hx
        rcases hE with rfl | ⟨j, hjk1, u, v, _, hv, _⟩
        · exact hx
        · by_cases hjk : j.val ≤ k
          · left; simp only [V1, Vpref, Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨j, by rw [if_pos hjk]; exact hv ▸ Finset.mem_image_of_mem (p j) (Finset.mem_univ v)⟩
          · right; have : j = idx := Fin.ext (by dsimp only [idx]; omega); subst j
            exact hv ▸ Finset.mem_image_of_mem (p idx) (Finset.mem_univ v)
      have hno_cross : ∀ x ∈ V1, ∀ y ∈ V2, x ≠ c → y ≠ c →
          ¬ Epref s p clique (k + 1) x y ∧ ¬ Epref s p clique (k + 1) y x := by
        intro x hx1 y hy2 hxc hyc
        have haux : ∀ a b, a ∈ V1 → b ∈ V2 → a ≠ c → b ≠ c → ¬ Epref s p clique (k + 1) a b := by
          intro a b ha1 hb2 hac hbc hE
          rcases hE with rfl | ⟨j, hjk1, u, v, hu, hv, _⟩
          · exact hac (hinter a ha1 hb2)
          · by_cases hjk : j.val ≤ k
            · have hb1 : b ∈ V1 := by
                simp only [V1, Vpref, Finset.mem_biUnion, Finset.mem_univ, true_and]
                exact ⟨j, by rw [if_pos hjk]; exact hv ▸ Finset.mem_image_of_mem (p j) (Finset.mem_univ v)⟩
              exact hbc (hinter b hb1 hb2)
            · have : j = idx := Fin.ext (by dsimp only [idx]; omega); subst j
              have ha2 : a ∈ V2 := hu ▸ Finset.mem_image_of_mem (p idx) (Finset.mem_univ u)
              exact hac (hinter a ha1 ha2)
        refine ⟨haux x y hx1 hy2 hxc hyc, fun hE => ?_⟩
        rcases hE with rfl | ⟨j, hjk1, u, v, hu, hv, hc⟩
        · exact hyc (hinter y hx1 hy2)
        · apply haux x y hx1 hy2 hxc hyc
          refine Or.inr ⟨j, hjk1, v, u, hv, hu, ?_⟩
          rcases hc with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)
          · exact Or.inr (Or.inl h3)
      -- Check if V2.erase c is empty (i.e. s idx = 1)!
      let B' : Finset (Fin n) := V2.erase c
      by_cases hB'emp : B' = ∅
      · -- s idx = 1, so V2 = {c} ⊆ V1, hence Vpref (k+1) = V1 and Epref (k+1) = Epref k!
        have hVeq : Vpref s p (k + 1) = V1 := by
          rw [hV_union]; ext x; simp only [Finset.mem_union, or_iff_left_iff_imp]
          intro hx2
          by_cases hxc : x = c
          · rw [hxc]; exact hc1
          · exfalso; have : x ∈ B' := Finset.mem_erase.mpr ⟨hxc, hx2⟩
            rw [hB'emp] at this; exact Finset.notMem_empty x this
        have hLive_eq : livePref s p clique (k + 1) = livePref s p clique k := by
          ext π; simp only [livePref, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hπ i
            rcases hπ i with hEq | ⟨j, hjk1, u, v, hu, hv, hc⟩
            · exact Or.inl hEq
            · by_cases hjk : j.val ≤ k
              · exact Or.inr ⟨j, hjk, u, v, hu, hv, hc⟩
              · have : j = idx := Fin.ext (by dsimp only [idx]; omega); subst j
                have hu2 : i ∈ V2 := hu ▸ Finset.mem_image_of_mem (p idx) (Finset.mem_univ u)
                have hv2 : π i ∈ V2 := hv ▸ Finset.mem_image_of_mem (p idx) (Finset.mem_univ v)
                have hic : i = c := by by_contra h; exact Finset.notMem_empty i (hB'emp ▸ Finset.mem_erase.mpr ⟨h, hu2⟩)
                have hpic : π i = c := by by_contra h; exact Finset.notMem_empty (π i) (hB'emp ▸ Finset.mem_erase.mpr ⟨h, hv2⟩)
                exact Or.inl (hic.trans hpic.symm)
          · intro hπ i
            rcases hπ i with hEq | ⟨j, hjk, u, v, hu, hv, hc⟩
            · exact Or.inl hEq
            · exact Or.inr ⟨j, by omega, u, v, hu, hv, hc⟩
        exact ⟨Tprev, hVeq ▸ hVpm, fun S hS => by
          rw [hVeq, hLive_eq]; exact hTpp S hS, hTps⟩
      · -- Main case: B' = V2.erase c is NONEMPTY!
        have hB'ne : B'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB'emp
        have hdisj_V1_B' : Disjoint V1 B' := by
          rw [Finset.disjoint_left]; intro x hx1 hxB'
          exact (Finset.mem_erase.mp hxB').1 (hinter x hx1 (Finset.mem_erase.mp hxB').2)
        -- Key property of every π ∈ livePref (k+1):
        have hpi_restrict : ∀ π ∈ livePref s p clique (k + 1),
            (∃ σ1 ∈ livePref s p clique k,
              (∀ x ∈ V1.erase c, σ1 x = π x) ∧
              (π c ∈ V1 → σ1 c = π c ∧ B'.image π = B') ∧
              (π c ∉ V1 → σ1 c = c ∧ V2.image π = V2)) ∧
            (∃ (σ2 : Equiv.Perm (Fin n)) (hV2σ : V2.image σ2 = V2),
              (∀ x ∈ B', σ2 x = π x) ∧
              (∀ u : Fin (s idx), clique idx = true ∨
                cycleAdj (s idx) u (pullBlockPerm (p idx) (hpos_inj idx).2 σ2 hV2σ u))) := by
          intro π hπ
          have hπE : ∀ i, Epref s p clique (k + 1) i (π i) := (Finset.mem_filter.mp hπ).2
          have hcut := cut_vertex_bijection hc1 hc2 hinter hclosed hno_cross hπE
          have hpc_in : π c ∈ V1 ∨ π c ∈ V2 := hclosed c (π c) (hπE c) (Or.inl hc1)
          have hE_in_V1 : ∀ x, x ∈ V1 → π x ∈ V1 → x ≠ c ∨ π x ≠ c → Epref s p clique k x (π x) := by
            intro x hx1 hpx1 hne_both
            rcases hπE x with hEq | ⟨j, hjk1, u, v, hu, hv, hc⟩
            · exact Or.inl hEq
            · by_cases hjk : j.val ≤ k
              · exact Or.inr ⟨j, hjk, u, v, hu, hv, hc⟩
              · have : j = idx := Fin.ext (by dsimp only [idx]; omega); subst j
                have hx2 : x ∈ V2 := hu ▸ Finset.mem_image_of_mem (p idx) (Finset.mem_univ u)
                have hpx2 : π x ∈ V2 := hv ▸ Finset.mem_image_of_mem (p idx) (Finset.mem_univ v)
                have h1 : x = c := hinter x hx1 hx2
                have h2 : π x = c := hinter (π x) hpx1 hpx2
                exact Or.inl (h1.trans h2.symm)
          have hE_in_V2 : ∀ x, x ∈ V2 → π x ∈ V2 →
              x = π x ∨ ∃ u v, p idx u = x ∧ p idx v = π x ∧
                (clique idx = true ∨ (u.val + 1) % s idx = v.val ∨ (v.val + 1) % s idx = u.val) := by
            intro x hx2 hpx2
            rcases hπE x with hEq | ⟨j, hjk1, u, v, hu, hv, hc⟩
            · exact Or.inl hEq
            · by_cases hjk : j.val ≤ k
              · have hx1 : x ∈ V1 := by
                  simp only [V1, Vpref, Finset.mem_biUnion, Finset.mem_univ, true_and]
                  exact ⟨j, by rw [if_pos hjk]; exact hu ▸ Finset.mem_image_of_mem (p j) (Finset.mem_univ u)⟩
                have hpx1 : π x ∈ V1 := by
                  simp only [V1, Vpref, Finset.mem_biUnion, Finset.mem_univ, true_and]
                  exact ⟨j, by rw [if_pos hjk]; exact hv ▸ Finset.mem_image_of_mem (p j) (Finset.mem_univ v)⟩
                exact Or.inl ((hinter x hx1 hx2).trans (hinter (π x) hpx1 hpx2).symm)
              · have : j = idx := Fin.ext (by dsimp only [idx]; omega); subst j
                exact Or.inr ⟨u, v, hu, hv, hc⟩
          by_cases hpc1 : π c ∈ V1
          · obtain ⟨hV1_eq, hB'_eq⟩ := hcut.2 hpc1
            let σ1 := restrictPerm V1 π hV1_eq
            let σ2 := restrictPerm B' π hB'_eq
            have hσ1_live : σ1 ∈ livePref s p clique k := by
              simp only [livePref, Finset.mem_filter, Finset.mem_univ, true_and]
              intro x
              dsimp only [σ1, restrictPerm, Equiv.coe_fn_mk]
              by_cases hx1 : x ∈ V1
              · rw [if_pos hx1]
                have hpx1 : π x ∈ V1 := hV1_eq ▸ Finset.mem_image_of_mem π hx1
                by_cases hxc : x = c
                · by_cases hpxc : π x = c
                  · exact Or.inl (hxc.trans hpxc.symm)
                  · exact hE_in_V1 x hx1 hpx1 (Or.inr hpxc)
                · exact hE_in_V1 x hx1 hpx1 (Or.inl hxc)
              · rw [if_neg hx1]; exact Or.inl rfl
            have hσ2_V2 : V2.image σ2 = V2 := by
              ext y; simp only [Finset.mem_image]
              constructor
              · rintro ⟨x, hx2, rfl⟩
                dsimp only [σ2, restrictPerm, Equiv.coe_fn_mk]
                by_cases hxB' : x ∈ B'
                · rw [if_pos hxB']; exact (Finset.mem_erase.mp (hB'_eq ▸ Finset.mem_image_of_mem π hxB')).2
                · rw [if_neg hxB']; exact hx2
              · intro hy2
                by_cases hyc : y = c
                · subst y; refine ⟨c, hc2, ?_⟩
                  dsimp only [σ2, restrictPerm, Equiv.coe_fn_mk]; rw [if_neg (Finset.notMem_erase c V2)]
                · have hyB' : y ∈ V2.erase c := Finset.mem_erase.mpr ⟨hyc, hy2⟩
                  rw [← hB'_eq] at hyB'
                  obtain ⟨x, hxB', rfl⟩ := Finset.mem_image.mp hyB'
                  refine ⟨x, (Finset.mem_erase.mp hxB').2, ?_⟩
                  dsimp only [σ2, restrictPerm, Equiv.coe_fn_mk]; rw [if_pos hxB']
            refine ⟨⟨σ1, hσ1_live,
              fun x hx => by dsimp only [σ1, restrictPerm, Equiv.coe_fn_mk]; rw [if_pos (Finset.mem_erase.mp hx).2],
              fun _ => ⟨by dsimp only [σ1, restrictPerm, Equiv.coe_fn_mk]; rw [if_pos hc1], hB'_eq⟩,
              fun h => absurd hpc1 h⟩,
              ⟨σ2, hσ2_V2,
              fun x hx => by dsimp only [σ2, restrictPerm, Equiv.coe_fn_mk]; rw [if_pos hx],
              fun u => by
                have hpu2 : p idx u ∈ V2 := Finset.mem_image_of_mem (p idx) (Finset.mem_univ u)
                by_cases hpuB' : p idx u ∈ B'
                · have hval : σ2 (p idx u) = π (p idx u) := by
                    dsimp only [σ2, restrictPerm, Equiv.coe_fn_mk]; rw [if_pos hpuB']
                  have hpx2 : π (p idx u) ∈ V2 := (Finset.mem_erase.mp (hB'_eq ▸ Finset.mem_image_of_mem π hpuB')).2
                  rcases hE_in_V2 (p idx u) hpu2 hpx2 with hEq | ⟨u', v', hu', hv', hc⟩
                  · right; left; apply (hpos_inj idx).2; rw [pullBlockPerm_spec (p idx) (hpos_inj idx).2 σ2 hσ2_V2 u, hval, ← hEq]
                  · have hu_eq : u' = u := (hpos_inj idx).2 hu'; subst u'
                    have hv_eq : v' = pullBlockPerm (p idx) (hpos_inj idx).2 σ2 hσ2_V2 u :=
                      (hpos_inj idx).2 (hv'.trans (hval.symm.trans (pullBlockPerm_spec _ _ _ _ _).symm))
                    subst v'
                    rcases hc with h1 | h2 | h3
                    · exact Or.inl h1
                    · exact Or.inr (Or.inr (Or.inl h2))
                    · exact Or.inr (Or.inr (Or.inr h3))
                · have hval : σ2 (p idx u) = p idx u := by
                    dsimp only [σ2, restrictPerm, Equiv.coe_fn_mk]; rw [if_neg hpuB']
                  right; left; apply (hpos_inj idx).2; rw [pullBlockPerm_spec (p idx) (hpos_inj idx).2 σ2 hσ2_V2 u, hval]⟩⟩
          · -- π c ∉ V1, so π c ∈ V2!
            have hpc2 : π c ∈ V2 := hpc_in.resolve_left hpc1
            obtain ⟨hV2_eq, hV1'_eq⟩ := hcut.1 hpc2
            let σ1 := restrictPerm (V1.erase c) π hV1'_eq
            let σ2 := restrictPerm V2 π hV2_eq
            have hσ1_live : σ1 ∈ livePref s p clique k := by
              simp only [livePref, Finset.mem_filter, Finset.mem_univ, true_and]
              intro x
              dsimp only [σ1, restrictPerm, Equiv.coe_fn_mk]
              by_cases hx1' : x ∈ V1.erase c
              · rw [if_pos hx1']
                have hpx1' : π x ∈ V1.erase c := hV1'_eq ▸ Finset.mem_image_of_mem π hx1'
                exact hE_in_V1 x (Finset.mem_erase.mp hx1').2 (Finset.mem_erase.mp hpx1').2 (Or.inl (Finset.mem_erase.mp hx1').1)
              · rw [if_neg hx1']; exact Or.inl rfl
            have hσ2_V2 : V2.image σ2 = V2 := by
              conv_rhs => rw [← hV2_eq]
              refine Finset.image_congr (fun x hx2 => ?_)
              dsimp only [σ2, restrictPerm, Equiv.coe_fn_mk]; rw [if_pos (Finset.mem_coe.mp hx2)]
            refine ⟨⟨σ1, hσ1_live,
              fun x hx => by dsimp only [σ1, restrictPerm, Equiv.coe_fn_mk]; rw [if_pos hx],
              fun h => absurd h hpc1,
              fun _ => ⟨by dsimp only [σ1, restrictPerm, Equiv.coe_fn_mk]; rw [if_neg (Finset.notMem_erase c V1)], hV2_eq⟩⟩,
              ⟨σ2, hσ2_V2,
              fun x hx => by dsimp only [σ2, restrictPerm, Equiv.coe_fn_mk]; rw [if_pos (Finset.mem_erase.mp hx).2],
              fun u => by
                have hpu2 : p idx u ∈ V2 := Finset.mem_image_of_mem (p idx) (Finset.mem_univ u)
                have hval : σ2 (p idx u) = π (p idx u) := by
                  dsimp only [σ2, restrictPerm, Equiv.coe_fn_mk]; rw [if_pos hpu2]
                have hpx2 : π (p idx u) ∈ V2 := hV2_eq ▸ Finset.mem_image_of_mem π hpu2
                rcases hE_in_V2 (p idx u) hpu2 hpx2 with hEq | ⟨u', v', hu', hv', hc⟩
                · right; left; apply (hpos_inj idx).2; rw [pullBlockPerm_spec (p idx) (hpos_inj idx).2 σ2 hσ2_V2 u, hval, ← hEq]
                · have hu_eq : u' = u := (hpos_inj idx).2 hu'; subst u'
                  have hv_eq : v' = pullBlockPerm (p idx) (hpos_inj idx).2 σ2 hσ2_V2 u :=
                    (hpos_inj idx).2 (hv'.trans (hval.symm.trans (pullBlockPerm_spec _ _ _ _ _).symm))
                  subst v'
                  rcases hc with h1 | h2 | h3
                  · exact Or.inl h1
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr h3))⟩⟩
        -- Build tree TB on B' = V2.erase c with all nodes having statesPref (k+1) ≤ K!
        have hTB_exists : ∃ TB : Finset (Finset (Fin n)), B' ∈ TB ∧
            (∀ S ∈ TB, S.Nonempty ∧ S ⊆ B' ∧
              ((livePref s p clique (k + 1)).image (fun π : Equiv.Perm _ => S.image ⇑π)).card ≤ K) ∧
            (∀ S ∈ TB, 2 ≤ S.card → ∃ L ∈ TB, ∃ R ∈ TB, Disjoint L R ∧ L ∪ R = S) := by
          -- Helper: bound statesPref (k+1) S for S ⊆ B' via pulling σ2 into L2!
          let L2 : Finset (Equiv.Perm (Fin n)) :=
            Finset.univ.filter (fun σ2 : Equiv.Perm (Fin n) =>
              ∃ hB2 : V2.image σ2 = V2, ∀ u : Fin (s idx), clique idx = true ∨
                cycleAdj (s idx) u (pullBlockPerm (p idx) (hpos_inj idx).2 σ2 hB2 u))
          have hsub_L2 : ∀ S ⊆ B',
              (livePref s p clique (k + 1)).image (fun π : Equiv.Perm _ => S.image ⇑π) ⊆ L2.image (fun σ2 : Equiv.Perm _ => S.image ⇑σ2) := by
            intro S hSB' U hU
            obtain ⟨π, hπL, rfl⟩ := Finset.mem_image.mp hU
            obtain ⟨σ2, hV2σ, hag, hedge⟩ := (hpi_restrict π hπL).2
            refine Finset.mem_image.mpr ⟨σ2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV2σ, hedge⟩, ?_⟩
            exact Finset.image_congr (fun x hxS => hag x (hSB' hxS))
          have hL2_pres : ∀ σ2 ∈ L2, V2.image σ2 = V2 := fun σ2 h => (Finset.mem_filter.mp h).2.1
          have hL2_edge : ∀ σ2 (h : σ2 ∈ L2) (u : Fin (s idx)),
              clique idx = true ∨ cycleAdj (s idx) u (pullBlockPerm (p idx) (hpos_inj idx).2 σ2 (hL2_pres σ2 h) u) :=
            fun σ2 h u => (Finset.mem_filter.mp h).2.2 u
          have hV2_card : V2.card = s idx := by
            dsimp only [V2]; rw [Finset.card_image_of_injective _ (hpos_inj idx).2, Finset.card_univ, Fintype.card_fin]
          have hB'_card : B'.card = s idx - 1 := by
            have := Finset.card_erase_add_one hc2; dsimp only [B']; omega
          cases hcl : clique idx
          · -- Cycle: B' is the arc of length s idx - 1 starting right after c!
            have hs4 := hcyc4 idx hcl
            obtain ⟨uc, _, huc⟩ := Finset.mem_image.mp hc2
            obtain ⟨TA, hAm, hTAp, hTAs⟩ := exists_arc_tree hs4 (uc.val + 1) (s idx - 1) (by omega) (by omega)
            have harc_B' : (arcFinset (hpos_inj idx).1 (uc.val + 1) (s idx - 1)).image (p idx) = B' := by
              have hsub : (arcFinset (hpos_inj idx).1 (uc.val + 1) (s idx - 1)).image (p idx) ⊆ B' := by
                intro x hx
                obtain ⟨u, huA, rfl⟩ := Finset.mem_image.mp hx
                refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
                intro hpeq
                have hu_eq : u = uc := (hpos_inj idx).2 (hpeq.trans huc.symm)
                subst u
                obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp huA
                simp only [Finset.mem_range] at hj
                have hv : (uc.val + 1 + j) % s idx = uc.val := congrArg Fin.val hjeq
                by_cases hlt : uc.val + 1 + j < s idx
                · rw [Nat.mod_eq_of_lt hlt] at hv; omega
                · rw [show uc.val + 1 + j = (uc.val + 1 + j - s idx) + s idx by omega, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega : uc.val + 1 + j - s idx < s idx)] at hv
                  omega
              apply Finset.eq_of_subset_of_card_le hsub
              rw [Finset.card_image_of_injective _ (hpos_inj idx).2,
                  arcFinset_card (hpos_inj idx).1 (uc.val + 1) (s idx - 1) (by omega), hB'_card]
            let TB : Finset (Finset (Fin n)) := TA.image (fun A => A.image (p idx))
            refine ⟨TB, harc_B' ▸ Finset.mem_image_of_mem _ hAm, ?_, ?_⟩
            · intro S hS
              obtain ⟨A, hAT, rfl⟩ := Finset.mem_image.mp hS
              obtain ⟨hAne, hAsub, st, ln, hln1, hlnle, rfl⟩ := hTAp A hAT
              have hSB' : (arcFinset (hpos_inj idx).1 st ln).image (p idx) ⊆ B' :=
                harc_B' ▸ Finset.image_subset_image hAsub
              refine ⟨hAne.image _, hSB', le_trans (Finset.card_le_card (hsub_L2 _ hSB')) ?_⟩
              exact hsingle_block_bound idx L2 hL2_pres hL2_edge _ (hSB'.trans (Finset.erase_subset c V2))
                (fun h => by rw [hcl] at h; cases h)
                (fun _ => ⟨st, ln, hln1, hlnle, rfl⟩)
            · intro S hS hge
              obtain ⟨A, hAT, rfl⟩ := Finset.mem_image.mp hS
              rw [Finset.card_image_of_injective _ (hpos_inj idx).2] at hge
              obtain ⟨L, hLT, R, hRT, hdisj, hunion⟩ := hTAs A hAT hge
              refine ⟨L.image (p idx), Finset.mem_image_of_mem _ hLT,
                      R.image (p idx), Finset.mem_image_of_mem _ hRT, ?_, ?_⟩
              · rw [Finset.disjoint_left]; intro x hxL hxR
                obtain ⟨u, huL, rfl⟩ := Finset.mem_image.mp hxL
                obtain ⟨v, hvR, hveq⟩ := Finset.mem_image.mp hxR
                exact Finset.disjoint_left.mp hdisj huL ((hpos_inj idx).2 hveq ▸ hvR)
              · rw [← Finset.image_union, hunion]
          · -- Clique: use exists_clique_tree on B' (card = s idx - 1 ≥ s idx - t)!
            have hs_ge2 : 2 ≤ s idx := by have := Finset.card_pos.mpr hB'ne; omega
            obtain ⟨TB, hB'm, hTBp, hTBs⟩ := exists_clique_tree (s idx) (hpos_inj idx).1 B'.card B' rfl hB'ne
              (by omega) (Or.inr (by omega))
            refine ⟨TB, hB'm, ?_, hTBs⟩
            intro S hS
            have hSB' := (hTBp S hS).2.1
            refine ⟨(hTBp S hS).1, hSB', le_trans (Finset.card_le_card (hsub_L2 S hSB')) ?_⟩
            exact hsingle_block_bound idx L2 hL2_pres hL2_edge S (hSB'.trans (Finset.erase_subset c V2))
              (fun _ => (hTBp S hS).2.2) (fun h => by rw [hcl] at h; cases h)
        obtain ⟨TB, hB'm, hTBp, hTBs⟩ := hTB_exists
        -- Lift Tprev via liftU U := if c ∈ U then U ∪ B' else U!
        let liftU (U : Finset (Fin n)) : Finset (Fin n) := if c ∈ U then U ∪ B' else U
        let T : Finset (Finset (Fin n)) := insert {c} (Tprev.image liftU ∪ TB)
        have hlift_V1 : liftU V1 = Vpref s p (k + 1) := by
          simp only [liftU, hc1, ↓reduceIte, hV_union, B']
          ext x; simp only [Finset.mem_union, Finset.mem_erase]
          by_cases hxc : x = c
          · subst hxc; simp [hc1]
          · simp [hxc]
        -- Bound statesPref (k+1) (liftU U) ≤ statesPref k U for every U ∈ Tprev!
        have hlift_states : ∀ U ∈ Tprev,
            ((livePref s p clique (k + 1)).image (fun π : Equiv.Perm _ => (liftU U).image ⇑π)).card ≤ K := by
          intro U hUT
          have hUV1 : U ⊆ V1 := (hTpp U hUT).2.1
          have hUK : ((livePref s p clique k).image (fun σ : Equiv.Perm _ => U.image ⇑σ)).card ≤ K := (hTpp U hUT).2.2
          by_cases hcU : c ∈ U
          · simp only [liftU, hcU, ↓reduceIte]
            have hsub : (livePref s p clique (k + 1)).image (fun π : Equiv.Perm _ => (U ∪ B').image ⇑π) ⊆
                ((livePref s p clique k).image (fun σ : Equiv.Perm _ => U.image ⇑σ)).image (fun X => X ∪ B') := by
              intro W hW
              obtain ⟨π, hπL, rfl⟩ := Finset.mem_image.mp hW
              obtain ⟨σ1, hσ1L, hag, hcase1, hcase2⟩ := (hpi_restrict π hπL).1
              refine Finset.mem_image.mpr ⟨U.image σ1, Finset.mem_image.mpr ⟨σ1, hσ1L, rfl⟩, ?_⟩
              by_cases hpc1 : π c ∈ V1
              · obtain ⟨hσc, hB'eq⟩ := hcase1 hpc1
                rw [Finset.image_union, hB'eq]
                congr 1
                refine Finset.image_congr (fun x hxU => ?_)
                by_cases hxc : x = c
                · subst hxc; exact hσc
                · exact hag x (Finset.mem_erase.mpr ⟨hxc, hUV1 hxU⟩)
              · obtain ⟨hσc, hV2eq⟩ := hcase2 hpc1
                have hUB'_eq : U ∪ B' = (U.erase c) ∪ V2 := by
                  ext x; simp only [Finset.mem_union, Finset.mem_erase, B']
                  by_cases hxc : x = c
                  · subst hxc; simp [hcU, hc2]
                  · simp [hxc]
                have hU_eq : U = insert c (U.erase c) := (Finset.insert_erase hcU).symm
                have hUσ : U.image σ1 = insert c ((U.erase c).image σ1) := by
                  conv_lhs => rw [hU_eq]
                  rw [Finset.image_insert, hσc]
                have hag' : (U.erase c).image σ1 = (U.erase c).image π :=
                  Finset.image_congr (fun x hx => hag x (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hUV1 (Finset.mem_erase.mp hx).2⟩))
                rw [hUB'_eq, Finset.image_union, hV2eq, hUσ, hag']
                ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, B']
                by_cases hxc : x = c
                · subst hxc; simp [hc2]
                · simp [hxc]
            exact le_trans (le_trans (Finset.card_le_card hsub) Finset.card_image_le) hUK
          · simp only [liftU, hcU, ↓reduceIte]
            have hsub : (livePref s p clique (k + 1)).image (fun π : Equiv.Perm _ => U.image ⇑π) ⊆
                (livePref s p clique k).image (fun σ : Equiv.Perm _ => U.image ⇑σ) := by
              intro W hW
              obtain ⟨π, hπL, rfl⟩ := Finset.mem_image.mp hW
              obtain ⟨σ1, hσ1L, hag, _, _⟩ := (hpi_restrict π hπL).1
              refine Finset.mem_image.mpr ⟨σ1, hσ1L, ?_⟩
              exact Finset.image_congr (fun x hxU => hag x (Finset.mem_erase.mpr ⟨fun h => hcU (h ▸ hxU), hUV1 hxU⟩))
            exact le_trans (Finset.card_le_card hsub) hUK
        -- Bound statesPref (k+1) {c} ≤ K!
        have hc_states : ((livePref s p clique (k + 1)).image (fun π : Equiv.Perm _ => ({c} : Finset (Fin n)).image ⇑π)).card ≤ K := by
          let nbrs : Finset (Fin n) := Finset.univ.filter (fun j => Erel s p clique c j)
          have hsub : (livePref s p clique (k + 1)).image (fun π : Equiv.Perm _ => ({c} : Finset (Fin n)).image ⇑π) ⊆
              nbrs.image (fun j => ({j} : Finset (Fin n))) := by
            intro W hW
            obtain ⟨π, hπL, rfl⟩ := Finset.mem_image.mp hW
            refine Finset.mem_image.mpr ⟨π c, ?_, by simp⟩
            simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases (Finset.mem_filter.mp hπL).2 c with hEq | ⟨j, _, u, v, hu, hv, hc⟩
            · exact Or.inl hEq
            · exact Or.inr ⟨j, u, v, hu, hv, hc⟩
          exact le_trans (le_trans (Finset.card_le_card hsub) Finset.card_image_le) (hdeg c)
        -- Assemble T!
        refine ⟨T, Finset.mem_insert_of_mem (Finset.mem_union_left TB (Finset.mem_image.mpr ⟨V1, hVpm, hlift_V1⟩)), ?_, ?_⟩
        · intro S hS
          simp only [T, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hS
          rcases hS with rfl | ⟨U, hUT, rfl⟩ | hSB
          · exact ⟨Finset.singleton_nonempty c, Finset.singleton_subset_iff.mpr (hV_union ▸ Finset.mem_union_left V2 hc1), hc_states⟩
          · refine ⟨?_, ?_, hlift_states U hUT⟩
            · by_cases hcU : c ∈ U
              · simp only [liftU, hcU, ↓reduceIte]; exact (hTpp U hUT).1.mono Finset.subset_union_left
              · simp only [liftU, hcU, ↓reduceIte]; exact (hTpp U hUT).1
            · rw [hV_union]
              by_cases hcU : c ∈ U
              · simp only [liftU, hcU, ↓reduceIte]
                exact Finset.union_subset ((hTpp U hUT).2.1.trans Finset.subset_union_left)
                  ((Finset.erase_subset c V2).trans Finset.subset_union_right)
              · simp only [liftU, hcU, ↓reduceIte]
                exact (hTpp U hUT).2.1.trans Finset.subset_union_left
          · exact ⟨(hTBp S hSB).1, hV_union ▸ ((hTBp S hSB).2.1.trans ((Finset.erase_subset c V2).trans Finset.subset_union_right)),
                   (hTBp S hSB).2.2⟩
        · intro S hS hge2
          simp only [T, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hS
          rcases hS with hSc | ⟨U, hUT, rfl⟩ | hSB
          · rw [hSc] at hge2; simp at hge2
          · by_cases hUc : U = {c}
            · subst hUc
              have hlift_c : liftU {c} = {c} ∪ B' := by simp [liftU]
              refine ⟨{c}, Finset.mem_insert_self _ _,
                      B', Finset.mem_insert_of_mem (Finset.mem_union_right _ hB'm),
                      Finset.disjoint_singleton_left.mpr (Finset.notMem_erase c V2), hlift_c.symm⟩
            · have hUge2 : 2 ≤ U.card := by
                by_contra hlt
                have hU1 : U.card = 1 := by have := Finset.card_pos.mpr (hTpp U hUT).1; omega
                obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hU1
                have hxc : x ≠ c := fun h => hUc (by rw [h])
                have hc_not : c ∉ ({x} : Finset (Fin n)) := by simp [hxc.symm]
                simp only [liftU, hc_not, ↓reduceIte, Finset.card_singleton] at hge2
                omega
              obtain ⟨L, hLT, R, hRT, hdisj, hunion⟩ := hTps U hUT hUge2
              have hLV1 : L ⊆ V1 := (hTpp L hLT).2.1
              have hRV1 : R ⊆ V1 := (hTpp R hRT).2.1
              refine ⟨liftU L, Finset.mem_insert_of_mem (Finset.mem_union_left TB (Finset.mem_image_of_mem _ hLT)),
                      liftU R, Finset.mem_insert_of_mem (Finset.mem_union_left TB (Finset.mem_image_of_mem _ hRT)), ?_, ?_⟩
              · by_cases hcL : c ∈ L
                · have hcR : c ∉ R := Finset.disjoint_left.mp hdisj hcL
                  simp only [liftU, hcL, hcR, ↓reduceIte]
                  exact Finset.disjoint_union_left.mpr ⟨hdisj, (hdisj_V1_B'.mono_left hRV1).symm⟩
                · by_cases hcR : c ∈ R
                  · simp only [liftU, hcL, hcR, ↓reduceIte]
                    exact Finset.disjoint_union_right.mpr ⟨hdisj, hdisj_V1_B'.mono_left hLV1⟩
                  · simp only [liftU, hcL, hcR, ↓reduceIte]; exact hdisj
              · by_cases hcL : c ∈ L
                · have hcR : c ∉ R := Finset.disjoint_left.mp hdisj hcL
                  have hcU : c ∈ U := hunion ▸ Finset.mem_union_left R hcL
                  simp only [liftU, hcL, hcR, hcU, ↓reduceIte]
                  rw [← hunion]; ext x; simp only [Finset.mem_union]; tauto
                · by_cases hcR : c ∈ R
                  · have hcU : c ∈ U := hunion ▸ Finset.mem_union_right L hcR
                    simp only [liftU, hcL, hcR, hcU, ↓reduceIte]
                    rw [← hunion]; ext x; simp only [Finset.mem_union]; tauto
                  · have hcU : c ∉ U := by rw [← hunion, Finset.mem_union]; tauto
                    simp only [liftU, hcL, hcR, hcU, ↓reduceIte]; exact hunion
          · obtain ⟨L, hLT, R, hRT, hdisj, hunion⟩ := hTBs S hSB hge2
            exact ⟨L, Finset.mem_insert_of_mem (Finset.mem_union_right _ hLT),
                   R, Finset.mem_insert_of_mem (Finset.mem_union_right _ hRT), hdisj, hunion⟩
  -- Specialize k = m!
  obtain ⟨T, hVm, hTp, hTs⟩ := hind m le_rfl
  have hV_univ : Vpref s p m = Finset.univ := by
    ext i
    simp only [Vpref, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    obtain ⟨idx, j, hj⟩ := hcov i
    exact ⟨idx, by rw [if_pos (Nat.lt_succ_iff.mp idx.isLt)]; exact hj ▸ Finset.mem_image_of_mem (p idx) (Finset.mem_univ j)⟩
  have hLive_eq : livePref s p clique m =
      Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, Erel s p clique i (π i)) := by
    ext π; simp only [livePref, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h i
      rcases h i with h1 | ⟨idx, _, u, v, hu, hv, hc⟩
      · exact Or.inl h1
      · exact Or.inr ⟨idx, u, v, hu, hv, hc⟩
    · intro h i
      rcases h i with h1 | ⟨idx, u, v, hu, hv, hc⟩
      · exact Or.inl h1
      · exact Or.inr ⟨idx, Nat.lt_succ_iff.mp idx.isLt, u, v, hu, hv, hc⟩
  refine ⟨T, hV_univ ▸ hVm, ?_, hTs⟩
  intro S hS
  rw [← hLive_eq]
  exact ⟨(hTp S hS).1, (hTp S hS).2.2⟩

end PEqualNP.Outside.L_lib_1672_aux

theorem PEqualNP.Outside.L_lib_1672 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (n m : Nat) (s : Fin (m+1) → Nat) (p : (idx : Fin (m+1)) → Fin (s idx) → Fin n)
      (clique : Fin (m+1) → Bool),
      (∀ idx, 0 < s idx ∧ Function.Injective (p idx)) →
      (∀ idx, clique idx = false → 4 ≤ s idx) →
      (∀ i, ∃ idx j, p idx j = i) →
      let bag := fun idx => Finset.univ.image (p idx)
      (∀ idx, idx ≠ 0 → ∃! i, i ∈ bag idx ∧ ∃ prev, prev < idx ∧ i ∈ bag prev) →
      let E := fun i j : Fin n => i = j ∨
        ∃ idx u v, p idx u = i ∧ p idx v = j ∧
          (clique idx = true ∨ (u.val+1) % (s idx) = v.val ∨ (v.val+1) % (s idx) = u.val)
      let RowSet := Finset (Fin n)
      let live := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, E i (π i))
      let states := fun S : RowSet => (live.image (fun π => S.image (fun i => π i))).card
      ∀ K : Nat,
        (∃ T : Finset RowSet, Finset.univ ∈ T ∧
          (∀ S ∈ T, S.Nonempty ∧ states S ≤ K) ∧
          ∀ S ∈ T, 2 ≤ S.card → ∃ L ∈ T, ∃ R ∈ T, Disjoint L R ∧ L ∪ R = S) ↔
        (∀ i, (Finset.univ.filter (fun j => E i j)).card ≤ K) ∧
        (∀ idx, (if clique idx then (s idx).choose ((s idx + 2)/3) else 6) ≤ K) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n m s p clique hpos_inj hcyc4 hcov
  dsimp only
  intro hjoin K
  have hbag_eq : ∀ idx : Fin (m + 1),
      Finset.univ.image (p idx) = @Finset.image _ _ (instDecidableEqFin n) (p idx) Finset.univ := by
    intro idx; ext x; simp
  have hjoin' : ∀ idx : Fin (m + 1), idx ≠ 0 →
      ∃! i, i ∈ @Finset.image _ _ (instDecidableEqFin n) (p idx) Finset.univ ∧
        ∃ prev : Fin (m + 1), prev < idx ∧ i ∈ @Finset.image _ _ (instDecidableEqFin n) (p prev) Finset.univ := by
    intro idx hne
    simpa only [← hbag_eq] using hjoin idx hne
  have hstates_eq : ∀ S : Finset (Fin n),
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
        ∀ i, i = π i ∨ ∃ idx u v, p idx u = i ∧ p idx v = π i ∧
          (clique idx = true ∨ (u.val + 1) % s idx = v.val ∨ (v.val + 1) % s idx = u.val))).image
        (fun π => S.image (fun i => π i))).card =
      ((@Finset.filter _ (fun π : Equiv.Perm (Fin n) => ∀ i, PEqualNP.Outside.L_lib_1672_aux.Erel s p clique i (π i))
        (Classical.decPred _) Finset.univ).image
        (fun π : Equiv.Perm (Fin n) => @Finset.image _ _ (instDecidableEqFin n) ⇑π S)).card := by
    intro S
    congr 1
    ext U
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨π, hπ, rfl⟩
      exact ⟨π, hπ, by ext x; simp⟩
    · rintro ⟨π, hπ, rfl⟩
      exact ⟨π, hπ, by ext x; simp⟩
  have hdeg_eq : ∀ i : Fin n,
      (Finset.univ.filter (fun j => i = j ∨ ∃ idx u v, p idx u = i ∧ p idx v = j ∧
        (clique idx = true ∨ (u.val + 1) % s idx = v.val ∨ (v.val + 1) % s idx = u.val))).card =
      (@Finset.filter _ (fun j => PEqualNP.Outside.L_lib_1672_aux.Erel s p clique i j)
        (Classical.decPred _) Finset.univ).card := by
    intro i
    have hfilt : Finset.univ.filter (fun j => i = j ∨ ∃ idx u v, p idx u = i ∧ p idx v = j ∧
        (clique idx = true ∨ (u.val + 1) % s idx = v.val ∨ (v.val + 1) % s idx = u.val)) =
      @Finset.filter _ (fun j => PEqualNP.Outside.L_lib_1672_aux.Erel s p clique i j)
        (Classical.decPred _) Finset.univ := by
      ext j; simp [PEqualNP.Outside.L_lib_1672_aux.Erel]
    rw [hfilt]
  constructor
  · rintro ⟨T, huniv, hT, hsplit⟩
    have hres := PEqualNP.Outside.L_lib_1672_aux.part_fwd s p clique hpos_inj hcyc4 T huniv
      (fun S hS => ⟨(hT S hS).1, by convert (hstates_eq S ▸ (hT S hS).2) using 1; congr 1; ext U; simp⟩)
      (fun S hS hge => by
        obtain ⟨L, hL, R, hR, hdisj, hunion⟩ := hsplit S hS hge
        exact ⟨L, hL, R, hR, hdisj, by convert hunion using 1; ext x; simp⟩)
    exact ⟨fun i => by rw [hdeg_eq]; convert hres.1 i using 1,
           fun idx => by have := hres.2 idx; cases hc : clique idx <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at this ⊢ <;> exact this⟩
  · rintro ⟨hdeg, hblk⟩
    have hdeg' : ∀ i : Fin n,
        (@Finset.filter _ (fun j => PEqualNP.Outside.L_lib_1672_aux.Erel s p clique i j)
          (Classical.decPred _) Finset.univ).card ≤ K := by
      intro i; rw [← hdeg_eq]; exact hdeg i
    obtain ⟨T, huniv, hT, hsplit⟩ :=
      PEqualNP.Outside.L_lib_1672_aux.part_bwd s p clique hpos_inj hcyc4 hcov hjoin'
        (fun i => by convert hdeg' i using 1)
        (fun idx => by have := hblk idx; cases hc : clique idx <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at this ⊢ <;> exact this)
    refine ⟨T, huniv, ?_, ?_⟩
    · intro S hS
      refine ⟨(hT S hS).1, ?_⟩
      rw [hstates_eq]; convert (hT S hS).2 using 1; congr 1; ext U; simp
    · intro S hS hge
      obtain ⟨L, hL, R, hR, hdisj, hunion⟩ := hsplit S hS hge
      exact ⟨L, hL, R, hR, hdisj, by convert hunion using 1; ext x; simp⟩



