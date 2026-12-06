import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_2490_aux

open Classical

private abbrev Idx (w : Nat) := Bool × Fin w
private abbrev Box (w : Nat) := Idx w → Option Bool

private def fits {w : Nat} (B : Box w) (x : Finset (Idx w)) : Prop :=
  ∀ i, B i = none ∨ B i = some (decide (i ∉ x))

private def posSet {w : Nat} (B : Box w) : Finset (Idx w) :=
  Finset.univ.filter (fun i => B i = some true)

private def negSet {w : Nat} (B : Box w) : Finset (Idx w) :=
  Finset.univ.filter (fun i => B i = some false)

private def mkBox {w : Nat} (P N : Finset (Idx w)) : Box w :=
  fun i => if i ∈ N then some false else if i ∈ P then some true else none

private lemma fits_mkBox {w : Nat} {P N : Finset (Idx w)} (hdisj : Disjoint P N) (x : Finset (Idx w)) :
    fits (mkBox P N) x ↔ Disjoint x P ∧ N ⊆ x := by
  constructor
  · intro h
    constructor
    · rw [Finset.disjoint_left]
      intro i hix hiP
      have hiN : i ∉ N := Finset.disjoint_left.mp hdisj hiP
      rcases h i with h1 | h2
      · simp [mkBox, hiN, hiP] at h1
      · simp only [mkBox, hiN, ↓reduceIte, hiP] at h2
        exact (of_decide_eq_true (Option.some.inj h2.symm)) hix
    · intro i hiN
      rcases h i with h1 | h2
      · simp [mkBox, hiN] at h1
      · simp only [mkBox, hiN, ↓reduceIte] at h2
        have hd := Option.some.inj h2.symm
        by_contra hni
        rw [decide_eq_true hni] at hd; cases hd
  · rintro ⟨hd, hsub⟩ i
    by_cases hiN : i ∈ N
    · right; simp [mkBox, hiN, hsub hiN]
    · by_cases hiP : i ∈ P
      · right; simp [mkBox, hiN, hiP, Finset.disjoint_right.mp hd hiP]
      · left; simp [mkBox, hiN, hiP]

private lemma fits_iff_disjoint_subset {w : Nat} (B : Box w) (x : Finset (Idx w)) :
    fits B x ↔ Disjoint x (posSet B) ∧ negSet B ⊆ x := by
  constructor
  · intro h
    constructor
    · rw [Finset.disjoint_left]
      intro i hix hip
      simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and] at hip
      rcases h i with h1 | h2
      · rw [h1] at hip; cases hip
      · rw [h2] at hip
        exact (of_decide_eq_true (Option.some.inj hip)) hix
    · intro i hin
      simp only [negSet, Finset.mem_filter, Finset.mem_univ, true_and] at hin
      rcases h i with h1 | h2
      · rw [h1] at hin; cases hin
      · rw [h2] at hin
        have hd := Option.some.inj hin.symm
        by_contra hni
        rw [decide_eq_true hni] at hd; cases hd
  · rintro ⟨hdisj, hsub⟩ i
    cases hBi : B i with
    | none => exact Or.inl rfl
    | some b =>
      right; congr 1
      cases b
      · have hin : i ∈ negSet B := by simp [negSet, hBi]
        simp [hsub hin]
      · have hip : i ∈ posSet B := by simp [posSet, hBi]
        simp [Finset.disjoint_right.mp hdisj hip]

private lemma disjoint_pos_neg {w : Nat} (B : Box w) : Disjoint (posSet B) (negSet B) := by
  rw [Finset.disjoint_left]
  intro i hp hn
  simp only [posSet, negSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp hn
  rw [hp] at hn; cases hn

private def sideSet (w : Nat) (s : Bool) : Finset (Idx w) :=
  Finset.univ.filter (fun i => i.1 = s)

private lemma mem_sideSet {w : Nat} {s : Bool} {i : Idx w} :
    i ∈ sideSet w s ↔ i.1 = s := by
  simp [sideSet]

private lemma neg_one_pow_sum_powerset {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have h2 : ∑ x ∈ s.powerset, (-1 : ℤ) ^ (insert a x).card =
            - ∑ x ∈ s.powerset, (-1 : ℤ) ^ x.card := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun x hx => ?_)
          have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
          rw [Finset.card_insert_of_notMem hax, pow_succ]
          ring
        rw [h2, add_neg_cancel, if_neg (Finset.insert_ne_empty a s)]
      · intro x hx y hy hxy
        have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
        ext z
        by_cases hza : z = a
        · subst hza; simp [hax, hay]
        · have := Finset.ext_iff.mp hxy z
          simpa [Finset.mem_insert, hza] using this
    · rw [Finset.disjoint_left]
      intro T hT hT2
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT2
      exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a U))

private lemma sum_interval_alt {α : Type*} [DecidableEq α] {T A : Finset α} (hTA : T ⊆ A) :
    ∑ U ∈ A.powerset.filter (T ⊆ ·), (-1 : ℤ) ^ (U.card - T.card) = if T = A then 1 else 0 := by
  have heq : A.powerset.filter (T ⊆ ·) = (A \ T).powerset.image (fun V => T ∪ V) := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hUA, hTU⟩
      exact ⟨U \ T, Finset.sdiff_subset_sdiff hUA (Finset.Subset.refl T), Finset.union_sdiff_of_subset hTU⟩
    · rintro ⟨V, hV, rfl⟩
      exact ⟨Finset.union_subset hTA (hV.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  rw [heq, Finset.sum_image]
  · have hsum : ∑ V ∈ (A \ T).powerset, (-1 : ℤ) ^ ((T ∪ V).card - T.card) =
        ∑ V ∈ (A \ T).powerset, (-1 : ℤ) ^ V.card := by
      refine Finset.sum_congr rfl (fun V hV => ?_)
      have hdisj : Disjoint T V := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hV)
      rw [Finset.card_union_of_disjoint hdisj, Nat.add_sub_cancel_left]
    rw [hsum, neg_one_pow_sum_powerset]
    by_cases h : T = A
    · subst h; simp
    · have hne : A \ T ≠ ∅ := fun hemp =>
        h (Finset.Subset.antisymm hTA (Finset.sdiff_eq_empty_iff_subset.mp hemp))
      simp [h, hne]
  · intro V1 hV1 V2 hV2 hU
    have hd1 : Disjoint T V1 := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hV1)
    have hd2 : Disjoint T V2 := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hV2)
    ext z
    by_cases hzT : z ∈ T
    · simp [Finset.disjoint_left.mp hd1 hzT, Finset.disjoint_left.mp hd2 hzT]
    · have := Finset.ext_iff.mp hU z
      simpa [Finset.mem_union, hzT] using this

private lemma sum_interval_alt_top {α : Type*} [DecidableEq α] {S A : Finset α} (hSA : S ⊆ A) :
    ∑ T ∈ A.powerset.filter (S ⊆ ·), (-1 : ℤ) ^ (A.card - T.card) = if S = A then 1 else 0 := by
  have heq : ∀ T ∈ A.powerset.filter (S ⊆ ·),
      (-1 : ℤ) ^ (A.card - T.card) = (-1 : ℤ) ^ (A.card - S.card) * (-1 : ℤ) ^ (T.card - S.card) := by
    intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT
    have hc1 : S.card ≤ T.card := Finset.card_le_card hT.2
    have hc2 : T.card ≤ A.card := Finset.card_le_card hT.1
    have hexp : (A.card - S.card) + (T.card - S.card) = (A.card - T.card) + 2 * (T.card - S.card) := by omega
    rw [← pow_add, hexp, pow_add, pow_mul]
    simp
  rw [Finset.sum_congr rfl heq, ← Finset.mul_sum, sum_interval_alt hSA]
  by_cases h : S = A
  · subst h; simp
  · simp [h]

private lemma sum_card_alt_powerset {k : Nat} (hk : 2 ≤ k) :
    ∑ T : Finset (Fin k), (T.card : ℤ) * (-1 : ℤ) ^ (k - T.card) = 0 := by
  have h1 : ∀ T : Finset (Fin k),
      (T.card : ℤ) * (-1 : ℤ) ^ (k - T.card) =
      ∑ x ∈ (Finset.univ : Finset (Fin k)), if x ∈ T then (-1 : ℤ) ^ (k - T.card) else 0 := by
    intro T
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  calc _ = ∑ T : Finset (Fin k), ∑ x : Fin k, if x ∈ T then (-1 : ℤ) ^ (k - T.card) else 0 :=
        Finset.sum_congr rfl (fun T _ => h1 T)
    _ = ∑ x : Fin k, ∑ T : Finset (Fin k), if x ∈ T then (-1 : ℤ) ^ (k - T.card) else 0 :=
        Finset.sum_comm
    _ = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        have hfilt : (Finset.univ : Finset (Finset (Fin k))).filter (x ∈ ·) =
            (Finset.univ : Finset (Fin k)).powerset.filter ({x} ⊆ ·) := by
          ext T; simp [Finset.singleton_subset_iff]
        rw [← Finset.sum_filter, hfilt]
        have hcard : (Finset.univ : Finset (Fin k)).card = k := by simp
        have heq : ∑ T ∈ (Finset.univ : Finset (Fin k)).powerset.filter ({x} ⊆ ·), (-1 : ℤ) ^ (k - T.card) =
            ∑ T ∈ (Finset.univ : Finset (Fin k)).powerset.filter ({x} ⊆ ·),
              (-1 : ℤ) ^ ((Finset.univ : Finset (Fin k)).card - T.card) := by
          rw [hcard]
        rw [heq, sum_interval_alt_top (Finset.subset_univ _)]
        have hne : ({x} : Finset (Fin k)) ≠ Finset.univ := by
          intro h
          have hc := congrArg Finset.card h
          simp at hc; omega
        simp [hne]

private lemma sum_alt_choose_tail (k s : Nat) (hs1 : 1 ≤ s) (hsk : s ≤ k) :
    ∑ j ∈ (Finset.range (k + 1)).filter (s ≤ ·), (-1 : ℤ) ^ (k - j) * (Nat.choose k j : ℤ) =
      (-1 : ℤ) ^ (k - s) * (Nat.choose (k - 1) (s - 1) : ℤ) := by
  obtain ⟨d, hd⟩ : ∃ d, k - s = d := ⟨k - s, rfl⟩
  induction d generalizing s with
  | zero =>
    have hsk_eq : s = k := by omega
    subst hsk_eq
    have hfilt : (Finset.range (s + 1)).filter (s ≤ ·) = {s} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
    rw [hfilt, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul, one_mul, Nat.choose_self, Nat.choose_self]
  | succ d ih =>
    have hfilt : (Finset.range (k + 1)).filter (s ≤ ·) =
        insert s ((Finset.range (k + 1)).filter (s + 1 ≤ ·)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; omega
    rw [hfilt, Finset.sum_insert (by simp)]
    rw [ih (s + 1) (by omega) (by omega) (by omega)]
    have hk_eq : k = (k - 1) + 1 := by omega
    have hs_eq : s = (s - 1) + 1 := by omega
    have hch : Nat.choose k s = Nat.choose (k - 1) (s - 1) + Nat.choose (k - 1) s := by
      conv_lhs => rw [hk_eq, hs_eq]
      rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, show s - 1 + 1 = s by omega]
    have hpow : (-1 : ℤ) ^ (k - s) = -((-1 : ℤ) ^ (k - (s + 1))) := by
      rw [show k - s = (k - (s + 1)) + 1 by omega, pow_succ]; ring
    rw [hch, Nat.cast_add, hpow, show s + 1 - 1 = s by omega]
    ring

private lemma choose_mid_le (k : Nat) (hk : 2 ≤ k) :
    Nat.choose (k - 1) (k / 2 - 1) ≤ Nat.choose (k - 1) (k / 2) := by
  let m := k / 2
  have hm1 : 1 ≤ m := by omega
  by_cases hev : k % 2 = 0
  · have : k - 1 - (m - 1) = m := by omega
    rw [← Nat.choose_symm (by omega : m - 1 ≤ k - 1), this]
  · have h1 : m * Nat.choose (2 * m) m = (2 * m - (m - 1)) * Nat.choose (2 * m) (m - 1) := by
      have := Nat.choose_succ_right_eq (2 * m) (m - 1)
      rw [show m - 1 + 1 = m by omega] at this
      linarith
    have h2 : k - 1 = 2 * m := by omega
    rw [show k / 2 = m from rfl, h2]
    have h3 : 2 * m - (m - 1) = m + 1 := by omega
    rw [h3] at h1
    nlinarith

private lemma choose_parity_bound (k : Nat) (hk : 2 ≤ k) (Δ : ℤ) (hΔ : Δ ≠ 0) :
    ∃ s : Nat, 1 ≤ s ∧ s ≤ k ∧
      (-1 : ℤ) ^ (k - s) * Δ ≤ -1 ∧
      Nat.choose (k - 1) ((k - 2) / 2) ≤ Nat.choose (k - 1) (s - 1) := by
  let m := k / 2
  have hm1 : 1 ≤ m := by omega
  have hmk : m + 1 ≤ k := by omega
  have hcm : Nat.choose (k - 1) ((k - 2) / 2) = Nat.choose (k - 1) (m - 1) := by
    congr 1; omega
  have hcm_le : Nat.choose (k - 1) (m - 1) ≤ Nat.choose (k - 1) m := choose_mid_le k hk
  have hsign_opp : (-1 : ℤ) ^ (k - m) = -((-1 : ℤ) ^ (k - (m + 1))) := by
    rw [show k - m = (k - (m + 1)) + 1 by omega, pow_succ]; ring
  by_cases hneg : (-1 : ℤ) ^ (k - m) * Δ < 0
  · refine ⟨m, hm1, by omega, by omega, by rw [hcm]⟩
  · have hpos : 0 < (-1 : ℤ) ^ (k - m) * Δ := by
      have hne : (-1 : ℤ) ^ (k - m) * Δ ≠ 0 := by
        intro hz
        rcases mul_eq_zero.mp hz with h1 | h2
        · exact pow_ne_zero (k - m) (by decide : (-1 : ℤ) ≠ 0) h1
        · exact hΔ h2
      omega
    refine ⟨m + 1, by omega, hmk, ?_, ?_⟩
    · rw [hsign_opp] at hpos; linarith
    · rw [hcm, Nat.add_sub_cancel]; exact hcm_le

private lemma backward_direction {w r : Nat} (hw : 0 < w) (hr : 0 < r)
    (A : Finset (Finset (Idx w)))
    (hprobes : (Finset.univ : Finset (Finset (Idx w))).filter (fun x =>
      x.card ≤ 2 ∨ ((∃ s : Bool, ∀ i ∈ x, i.1 = s) ∧
        Nat.choose (x.card - 1) ((x.card - 2) / 2) ≤ r)) ⊆ A)
    (d : Nat) (B : Fin d → Box w) (hd : d ≤ r * (w + 1))
    (hA : ∀ x ∈ A,
      ((Finset.univ : Finset (Fin d)).filter (fun i => fits (B i) x)).card =
      if ∃ s : Bool, ∀ i : Fin w, (s, i) ∉ x then r else 0) :
    ∀ x : Finset (Idx w),
      ((Finset.univ : Finset (Fin d)).filter (fun i => fits (B i) x)).card =
      if ∃ s : Bool, ∀ i : Fin w, (s, i) ∉ x then r else 0 := by
  let cnt (x : Finset (Idx w)) : Nat :=
    ((Finset.univ : Finset (Fin d)).filter (fun m => fits (B m) x)).card
  let tgt (x : Finset (Idx w)) : Nat :=
    if ∃ s : Bool, ∀ i : Fin w, (s, i) ∉ x then r else 0
  have hprobe_eq : ∀ x : Finset (Idx w),
      (x.card ≤ 2 ∨ ((∃ s : Bool, ∀ i ∈ x, i.1 = s) ∧
        Nat.choose (x.card - 1) ((x.card - 2) / 2) ≤ r)) → cnt x = tgt x := fun x hx =>
    hA x (hprobes (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))
  have htgt_empty : tgt ∅ = r := by
    simp only [tgt]; rw [if_pos ⟨false, fun _ => Finset.notMem_empty _⟩]
  have htgt_side : ∀ (s : Bool) (x : Finset (Idx w)), (∀ i ∈ x, i.1 = s) → tgt x = r := by
    intro s x hx
    simp only [tgt]
    rw [if_pos ⟨!s, fun i hi => by have := hx (!s, i) hi; cases s <;> cases this⟩]
  have htgt_mixed : ∀ (i j : Fin w), tgt {(false, i), (true, j)} = 0 := by
    intro i j
    simp only [tgt]
    rw [if_neg]
    rintro ⟨s, hs⟩
    cases s
    · exact hs i (Finset.mem_insert_self _ _)
    · exact hs j (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hcnt_empty : cnt ∅ = r := by
    rw [hprobe_eq ∅ (Or.inl (by simp)), htgt_empty]
  have hcnt_sing : ∀ (s : Bool) (i : Fin w), cnt {(s, i)} = r := fun s i => by
    rw [hprobe_eq {(s, i)} (Or.inl (by simp)), htgt_side s _ (by intro u hu; simp at hu; rw [hu])]
  have hcnt_mixed : ∀ (i j : Fin w), cnt {(false, i), (true, j)} = 0 := fun i j => by
    rw [hprobe_eq {(false, i), (true, j)} (Or.inl (by
      have hne : ((false, i) : Idx w) ≠ (true, j) := by intro h; cases h
      simp [Finset.card_pair hne])), htgt_mixed]
  let E0 : Finset (Fin d) := Finset.univ.filter (fun m => negSet (B m) = ∅)
  have hE0_card : E0.card = r := by
    have heq : E0 = Finset.univ.filter (fun m => fits (B m) ∅) := by
      ext m; simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and, fits_iff_disjoint_subset]
      simp [Finset.subset_empty]
    rw [heq]; exact hcnt_empty
  have hE0_side : ∀ m ∈ E0, sideSet w false ⊆ posSet (B m) ∨ sideSet w true ⊆ posSet (B m) := by
    intro m hm
    simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    by_contra hnot
    push_neg at hnot
    obtain ⟨u, huL, hup⟩ := Finset.not_subset.mp hnot.1
    obtain ⟨v, hvR, hvp⟩ := Finset.not_subset.mp hnot.2
    rw [mem_sideSet] at huL hvR
    rcases u with ⟨su, i⟩; rcases v with ⟨sv, j⟩
    dsimp only at huL hvR; subst huL; subst hvR
    have hfit : fits (B m) {(false, i), (true, j)} := by
      rw [fits_iff_disjoint_subset]
      refine ⟨?_, by rw [hm]; exact Finset.empty_subset _⟩
      rw [Finset.disjoint_left]
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hpos : 0 < cnt {(false, i), (true, j)} :=
      Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfit⟩⟩
    have hzero := hcnt_mixed i j
    omega
  let E0_both := E0.filter (fun m => sideSet w false ⊆ posSet (B m) ∧ sideSet w true ⊆ posSet (B m))
  let E0_L := E0.filter (fun m => sideSet w false ⊆ posSet (B m) ∧ ¬ sideSet w true ⊆ posSet (B m))
  let E0_R := E0.filter (fun m => sideSet w true ⊆ posSet (B m) ∧ ¬ sideSet w false ⊆ posSet (B m))
  have hE0_part : E0_both.card + E0_L.card + E0_R.card = r := by
    have hu : E0 = E0_both ∪ (E0_L ∪ E0_R) := by
      ext m; simp only [E0_both, E0_L, E0_R, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hm
        rcases hE0_side m hm with hL | hR
        · by_cases hR' : sideSet w true ⊆ posSet (B m)
          · exact Or.inl ⟨hm, hL, hR'⟩
          · exact Or.inr (Or.inl ⟨hm, hL, hR'⟩)
        · by_cases hL' : sideSet w false ⊆ posSet (B m)
          · exact Or.inl ⟨hm, hL', hR⟩
          · exact Or.inr (Or.inr ⟨hm, hR, hL'⟩)
      · rintro (⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
    have hd1 : Disjoint E0_L E0_R := by
      rw [Finset.disjoint_left]; intro m h1 h2
      simp only [E0_L, E0_R, Finset.mem_filter] at h1 h2; exact h1.2.2 h2.2.1
    have hd2 : Disjoint E0_both (E0_L ∪ E0_R) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      simp only [E0_both, E0_L, E0_R, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h2 with h2 | h2
      · exact h2.2.2 h1.2.2
      · exact h2.2.2 h1.2.1
    rw [← hE0_card, hu, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, add_assoc]
  let SL (i : Fin w) : Finset (Fin d) := Finset.univ.filter (fun m => negSet (B m) = {(false, i)})
  let SR (j : Fin w) : Finset (Fin d) := Finset.univ.filter (fun m => negSet (B m) = {(true, j)})
  have hSL_ge : ∀ i : Fin w,
      (E0_R.filter (fun m => (false, i) ∉ posSet (B m))).card + (SL i).card = r := by
    intro i
    have heq : Finset.univ.filter (fun m => fits (B m) {(false, i)}) =
        E0_R.filter (fun m => (false, i) ∉ posSet (B m)) ∪ SL i := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, E0_R, E0, SL,
        fits_iff_disjoint_subset, Finset.disjoint_singleton_left]
      constructor
      · rintro ⟨hnp, hsub⟩
        rcases Finset.subset_singleton_iff.mp hsub with h0 | h1
        · left
          have hE : m ∈ E0 := by simp [E0, h0]
          have hnotL : ¬ sideSet w false ⊆ posSet (B m) := fun hL => hnp (hL (mem_sideSet.mpr rfl))
          have hR : sideSet w true ⊆ posSet (B m) := (hE0_side m hE).resolve_left hnotL
          exact ⟨⟨h0, hR, hnotL⟩, hnp⟩
        · right; exact h1
      · rintro (⟨⟨h0, _, _⟩, hnp⟩ | h1)
        · exact ⟨hnp, by rw [h0]; exact Finset.empty_subset _⟩
        · refine ⟨?_, by rw [h1]⟩
          intro hp
          exact Finset.disjoint_left.mp (disjoint_pos_neg (B m)) hp (by rw [h1]; exact Finset.mem_singleton_self _)
    have hdisj : Disjoint (E0_R.filter (fun m => (false, i) ∉ posSet (B m))) (SL i) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      simp only [E0_R, E0, SL, Finset.mem_filter] at h1 h2
      exact Finset.singleton_ne_empty (false, i) (h2.2.symm.trans h1.1.1.2)
    rw [← Finset.card_union_of_disjoint hdisj, ← heq]
    exact hcnt_sing false i
  have hSR_ge : ∀ j : Fin w,
      (E0_L.filter (fun m => (true, j) ∉ posSet (B m))).card + (SR j).card = r := by
    intro j
    have heq : Finset.univ.filter (fun m => fits (B m) {(true, j)}) =
        E0_L.filter (fun m => (true, j) ∉ posSet (B m)) ∪ SR j := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, E0_L, E0, SR,
        fits_iff_disjoint_subset, Finset.disjoint_singleton_left]
      constructor
      · rintro ⟨hnp, hsub⟩
        rcases Finset.subset_singleton_iff.mp hsub with h0 | h1
        · left
          have hE : m ∈ E0 := by simp [E0, h0]
          have hnotR : ¬ sideSet w true ⊆ posSet (B m) := fun hR => hnp (hR (mem_sideSet.mpr rfl))
          have hL : sideSet w false ⊆ posSet (B m) := (hE0_side m hE).resolve_right hnotR
          exact ⟨⟨h0, hL, hnotR⟩, hnp⟩
        · right; exact h1
      · rintro (⟨⟨h0, _, _⟩, hnp⟩ | h1)
        · exact ⟨hnp, by rw [h0]; exact Finset.empty_subset _⟩
        · refine ⟨?_, by rw [h1]⟩
          intro hp
          exact Finset.disjoint_left.mp (disjoint_pos_neg (B m)) hp (by rw [h1]; exact Finset.mem_singleton_self _)
    have hdisj : Disjoint (E0_L.filter (fun m => (true, j) ∉ posSet (B m))) (SR j) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      simp only [E0_L, E0, SR, Finset.mem_filter] at h1 h2
      exact Finset.singleton_ne_empty (true, j) (h2.2.symm.trans h1.1.1.2)
    rw [← Finset.card_union_of_disjoint hdisj, ← heq]
    exact hcnt_sing true j
  let U_SL : Finset (Fin d) := Finset.univ.biUnion SL
  let U_SR : Finset (Fin d) := Finset.univ.biUnion SR
  have hU_SL_card : U_SL.card = ∑ i : Fin w, (SL i).card := by
    rw [Finset.card_biUnion]
    intro i _ j _ hij
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro m h1 h2
    simp only [SL, Finset.mem_filter] at h1 h2
    exact hij (Prod.mk.inj (Finset.singleton_injective (h1.2.symm.trans h2.2))).2
  have hU_SR_card : U_SR.card = ∑ j : Fin w, (SR j).card := by
    rw [Finset.card_biUnion]
    intro i _ j _ hij
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro m h1 h2
    simp only [SR, Finset.mem_filter] at h1 h2
    exact hij (Prod.mk.inj (Finset.singleton_injective (h1.2.symm.trans h2.2))).2
  have hdisj_SL_SR : Disjoint U_SL U_SR := by
    rw [Finset.disjoint_left]; intro m h1 h2
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h2
    simp only [SL, SR, Finset.mem_filter] at hi hj
    have := Finset.singleton_injective (hi.2.symm.trans hj.2)
    cases this
  have hdisj_E0_U : Disjoint E0 (U_SL ∪ U_SR) := by
    rw [Finset.disjoint_left]; intro m h1 h2
    simp only [E0, Finset.mem_filter] at h1
    rcases Finset.mem_union.mp h2 with hL | hR
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hL
      simp only [SL, Finset.mem_filter] at hi
      exact Finset.singleton_ne_empty (false, i) (hi.2.symm.trans h1.2)
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hR
      simp only [SR, Finset.mem_filter] at hj
      exact Finset.singleton_ne_empty (true, j) (hj.2.symm.trans h1.2)
  have htot_le : E0.card + U_SL.card + U_SR.card ≤ d := by
    have hle := Finset.card_le_card (Finset.subset_univ (E0 ∪ (U_SL ∪ U_SR)))
    rw [Finset.card_union_of_disjoint hdisj_E0_U, Finset.card_union_of_disjoint hdisj_SL_SR,
        Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hSL_lb : ∀ i : Fin w, r - E0_R.card ≤ (SL i).card := fun i => by
    have h1 := hSL_ge i
    have h2 : (E0_R.filter (fun m => (false, i) ∉ posSet (B m))).card ≤ E0_R.card := Finset.card_filter_le _ _
    omega
  have hSR_lb : ∀ j : Fin w, r - E0_L.card ≤ (SR j).card := fun j => by
    have h1 := hSR_ge j
    have h2 : (E0_L.filter (fun m => (true, j) ∉ posSet (B m))).card ≤ E0_L.card := Finset.card_filter_le _ _
    omega
  have hsumL : w * (r - E0_R.card) ≤ U_SL.card := by
    rw [hU_SL_card]
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hSL_lb i)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this
  have hsumR : w * (r - E0_L.card) ≤ U_SR.card := by
    rw [hU_SR_card]
    have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hSR_lb j)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this
  have hE0_both_zero : E0_both.card = 0 := by
    have h3 : (r - E0_R.card) + (r - E0_L.card) = r + E0_both.card := by omega
    have h4 : w * (r + E0_both.card) ≤ U_SL.card + U_SR.card := by
      have : w * (r - E0_R.card) + w * (r - E0_L.card) = w * ((r - E0_R.card) + (r - E0_L.card)) := by ring
      rw [← h3, ← this]; exact Nat.add_le_add hsumL hsumR
    nlinarith
  have hbc : E0_L.card + E0_R.card = r := by omega
  have hU_SL_eq : U_SL.card = w * E0_L.card := by
    rw [show r - E0_R.card = E0_L.card by omega] at hsumL
    rw [show r - E0_L.card = E0_R.card by omega] at hsumR
    nlinarith
  have hU_SR_eq : U_SR.card = w * E0_R.card := by
    rw [show r - E0_R.card = E0_L.card by omega] at hsumL
    rw [show r - E0_L.card = E0_R.card by omega] at hsumR
    nlinarith
  have hd_eq : d = E0.card + U_SL.card + U_SR.card := by nlinarith
  have hall_boxes : E0 ∪ (U_SL ∪ U_SR) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hdisj_E0_U, Finset.card_union_of_disjoint hdisj_SL_SR,
        Finset.card_univ, Fintype.card_fin]
    omega
  have hE0_R_clean : ∀ m ∈ E0_R, ∀ i : Fin w, (false, i) ∉ posSet (B m) := by
    intro m hm i
    have hcard_i : (SL i).card = E0_L.card := by
      by_contra hne
      have hgt : E0_L.card < (SL i).card := by have := hSL_lb i; omega
      have hsum_gt : w * E0_L.card < ∑ i' : Fin w, (SL i').card := by
        have hlt := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin w)))
          (f := fun _ => E0_L.card) (g := fun i' => (SL i').card)
          (fun i' _ => by have := hSL_lb i'; omega)
          ⟨i, Finset.mem_univ _, hgt⟩
        simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hlt
      omega
    have hfilt_card : (E0_R.filter (fun m => (false, i) ∉ posSet (B m))).card = E0_R.card := by
      have := hSL_ge i; omega
    have hfilt_eq : E0_R.filter (fun m => (false, i) ∉ posSet (B m)) = E0_R :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hfilt_card.symm)
    rw [← hfilt_eq] at hm
    exact (Finset.mem_filter.mp hm).2
  have hE0_L_clean : ∀ m ∈ E0_L, ∀ j : Fin w, (true, j) ∉ posSet (B m) := by
    intro m hm j
    have hcard_j : (SR j).card = E0_R.card := by
      by_contra hne
      have hgt : E0_R.card < (SR j).card := by have := hSR_lb j; omega
      have hsum_gt : w * E0_R.card < ∑ j' : Fin w, (SR j').card := by
        have hlt := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin w)))
          (f := fun _ => E0_R.card) (g := fun j' => (SR j').card)
          (fun j' _ => by have := hSR_lb j'; omega)
          ⟨j, Finset.mem_univ _, hgt⟩
        simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hlt
      omega
    have hfilt_card : (E0_L.filter (fun m => (true, j) ∉ posSet (B m))).card = E0_L.card := by
      have := hSR_ge j; omega
    have hfilt_eq : E0_L.filter (fun m => (true, j) ∉ posSet (B m)) = E0_L :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hfilt_card.symm)
    rw [← hfilt_eq] at hm
    exact (Finset.mem_filter.mp hm).2
  have hSL_posR : ∀ i m, m ∈ SL i → sideSet w true ⊆ posSet (B m) := by
    intro i m hm
    simp only [SL, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    intro u hu
    rw [mem_sideSet] at hu; rcases u with ⟨s, j⟩; dsimp only at hu; subst hu
    by_contra hnp
    have hni_p : (false, i) ∉ posSet (B m) := fun hp =>
      Finset.disjoint_left.mp (disjoint_pos_neg (B m)) hp (by rw [hm]; exact Finset.mem_singleton_self _)
    have hfit : fits (B m) {(false, i), (true, j)} := by
      rw [fits_iff_disjoint_subset]
      refine ⟨?_, by rw [hm]; exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩
      rw [Finset.disjoint_left]; intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hpos : 0 < cnt {(false, i), (true, j)} :=
      Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfit⟩⟩
    have hzero := hcnt_mixed i j
    omega
  have hSR_posL : ∀ j m, m ∈ SR j → sideSet w false ⊆ posSet (B m) := by
    intro j m hm
    simp only [SR, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    intro u hu
    rw [mem_sideSet] at hu; rcases u with ⟨s, i⟩; dsimp only at hu; subst hu
    by_contra hnp
    have hnj_p : (true, j) ∉ posSet (B m) := fun hp =>
      Finset.disjoint_left.mp (disjoint_pos_neg (B m)) hp (by rw [hm]; exact Finset.mem_singleton_self _)
    have hfit : fits (B m) {(false, i), (true, j)} := by
      rw [fits_iff_disjoint_subset]
      refine ⟨?_, by rw [hm]; exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
      rw [Finset.disjoint_left]; intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hpos : 0 < cnt {(false, i), (true, j)} :=
      Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfit⟩⟩
    have hzero := hcnt_mixed i j
    omega
  have hall_side : ∀ m : Fin d, sideSet w false ⊆ posSet (B m) ∨ sideSet w true ⊆ posSet (B m) := by
    intro m
    have hm : m ∈ E0 ∪ (U_SL ∪ U_SR) := by rw [hall_boxes]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp hm with h0 | hU
    · exact hE0_side m h0
    · rcases Finset.mem_union.mp hU with hL | hR
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hL
        exact Or.inr (hSL_posR i m hi)
      · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hR
        exact Or.inl (hSR_posL j m hj)
  have hside_all : ∀ (s : Bool) (base sideBoxes : Finset (Fin d)),
      base.card ≤ r →
      (∀ x : Finset (Idx w), (∀ u ∈ x, u.1 = s) → x.Nonempty →
        cnt x = base.card + (sideBoxes.filter (fun m => fits (B m) x)).card) →
      (∀ m ∈ sideBoxes, ∃ u : Idx w, u.1 = s ∧ negSet (B m) = {u}) →
      ∀ x : Finset (Idx w), (∀ u ∈ x, u.1 = s) → cnt x = r := by
    intro s base sideBoxes hbase_le hcnt_decomp hside_neg
    by_contra hbad
    push_neg at hbad
    let badSet : Finset (Finset (Idx w)) :=
      Finset.univ.filter (fun x => (∀ u ∈ x, u.1 = s) ∧ cnt x ≠ r)
    have hbad_ne : badSet.Nonempty := by
      obtain ⟨x, hx1, hx2⟩ := hbad
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, hx2⟩⟩
    obtain ⟨x, hx_mem, hx_min⟩ := Finset.exists_min_image badSet Finset.card hbad_ne
    simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx_mem
    rcases hx_mem with ⟨hx_side, hx_ne⟩
    have hx_card_ge3 : 3 ≤ x.card := by
      by_contra hlt
      have hle2 : x.card ≤ 2 := by omega
      have := hprobe_eq x (Or.inl hle2)
      rw [htgt_side s x hx_side] at this
      exact hx_ne this
    let b : Nat := r - base.card
    let f (U : Finset (Idx w)) : Nat := (sideBoxes.filter (fun m => fits (B m) U)).card
    have hf_sub : ∀ U ∈ x.powerset, U.Nonempty → U ≠ x → f U = b := by
      intro U hU hUne hUneq
      have hUx : U ⊆ x := Finset.mem_powerset.mp hU
      have hUside : ∀ u ∈ U, u.1 = s := fun u hu => hx_side u (hUx hu)
      have hlt : U.card < x.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hUx, hUneq⟩)
      have hUok : cnt U = r := by
        by_contra hne
        have hUm : U ∈ badSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUside, hne⟩
        have := hx_min U hUm
        omega
      have hdec := hcnt_decomp U hUside hUne
      dsimp only [b, f]; omega
    have hfx_ne : f x ≠ b := by
      have hdec := hcnt_decomp x hx_side (Finset.card_pos.mp (by omega))
      dsimp only [b, f]; omega
    let Δ : ℤ := (f x : ℤ) - (b : ℤ)
    have hΔ : Δ ≠ 0 := by intro h; exact hfx_ne (by omega)
    let hfun (U : Finset (Idx w)) : ℤ := if U = ∅ then 0 else (f U : ℤ)
    obtain ⟨s0, hs0_1, hs0_k, hs0_sign, hs0_ch⟩ := choose_parity_bound x.card (by omega) Δ hΔ
    let W : ℤ := ∑ T ∈ x.powerset.filter (fun T => s0 ≤ T.card),
      ∑ U ∈ x.powerset.filter (T ⊆ ·), (-1 : ℤ) ^ (U.card - T.card) * hfun U
    have hWayA : W = (b : ℤ) + Δ * ((-1 : ℤ) ^ (x.card - s0) * (Nat.choose (x.card - 1) (s0 - 1) : ℤ)) := by
      have hinner : ∀ T ∈ x.powerset.filter (fun T => s0 ≤ T.card),
          (∑ U ∈ x.powerset.filter (T ⊆ ·), (-1 : ℤ) ^ (U.card - T.card) * hfun U) =
          (if T = x then (b : ℤ) else 0) + Δ * (-1 : ℤ) ^ (x.card - T.card) := by
        intro T hT
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT
        rcases hT with ⟨hTx, hTcard⟩
        have hrew : ∀ U ∈ x.powerset.filter (T ⊆ ·),
            (-1 : ℤ) ^ (U.card - T.card) * hfun U =
            (-1 : ℤ) ^ (U.card - T.card) * (b : ℤ) +
            if U = x then (-1 : ℤ) ^ (x.card - T.card) * Δ else 0 := by
          intro U hU
          simp only [Finset.mem_filter, Finset.mem_powerset] at hU
          have hUne : U ≠ ∅ := by
            intro hemp; subst hemp
            have : T = ∅ := Finset.subset_empty.mp hU.2
            subst this; simp at hTcard; omega
          simp only [hfun, hUne, ↓reduceIte]
          by_cases hUx : U = x
          · subst hUx; simp only [↓reduceIte, Δ]; ring
          · simp only [hUx, ↓reduceIte, add_zero]
            rw [hf_sub U (Finset.mem_powerset.mpr hU.1) (Finset.nonempty_iff_ne_empty.mpr hUne) hUx]
        rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.sum_mul, sum_interval_alt hTx]
        have hx_in : x ∈ x.powerset.filter (T ⊆ ·) :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset_self x, hTx⟩
        rw [Finset.sum_ite_eq' _ x, if_pos hx_in]
        split_ifs <;> ring
      dsimp only [W]; rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
      have hx_in : x ∈ x.powerset.filter (fun T => s0 ≤ T.card) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset_self x, hs0_k⟩
      rw [Finset.sum_ite_eq' _ x, if_pos hx_in, ← Finset.mul_sum]
      have hgroup : (∑ T ∈ x.powerset.filter (fun T => s0 ≤ T.card), (-1 : ℤ) ^ (x.card - T.card)) =
          ∑ j ∈ (Finset.range (x.card + 1)).filter (s0 ≤ ·), (-1 : ℤ) ^ (x.card - j) * (Nat.choose x.card j : ℤ) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
          (t := (Finset.range (x.card + 1)).filter (s0 ≤ ·))]
        · refine Finset.sum_congr rfl (fun j hj => ?_)
          simp only [Finset.mem_filter, Finset.mem_range] at hj
          have hfilt_eq : (x.powerset.filter (fun T => s0 ≤ T.card)).filter (fun T => T.card = j) =
              x.powersetCard j := by
            ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
            exact ⟨fun ⟨⟨hTx, _⟩, hc⟩ => ⟨hTx, hc⟩, fun ⟨hTx, hc⟩ => ⟨⟨hTx, hc ▸ hj.2⟩, hc⟩⟩
          rw [hfilt_eq]
          have hconst : ∑ T ∈ x.powersetCard j, (-1 : ℤ) ^ (x.card - T.card) =
              ∑ _T ∈ x.powersetCard j, (-1 : ℤ) ^ (x.card - j) :=
            Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_powersetCard.mp hT).2])
          rw [hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
        · intro T hT
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_range] at hT ⊢
          exact ⟨Nat.lt_succ_of_le (Finset.card_le_card hT.1), hT.2⟩
      rw [hgroup, sum_alt_choose_tail x.card s0 hs0_1 hs0_k]
    have hWayB : 0 ≤ W := by
      have hhfun_eq : ∀ U ∈ x.powerset,
          hfun U = ∑ m ∈ sideBoxes, if fits (B m) U then (1 : ℤ) else 0 := by
        intro U _
        by_cases hUe : U = ∅
        · subst hUe; simp only [hfun, ↓reduceIte]
          symm; apply Finset.sum_eq_zero; intro m hm
          obtain ⟨u, _, hneg⟩ := hside_neg m hm
          have hnf : ¬ fits (B m) ∅ := by
            rw [fits_iff_disjoint_subset, hneg]
            rintro ⟨_, hsub⟩; exact Finset.singleton_ne_empty u (Finset.subset_empty.mp hsub)
          simp [hnf]
        · simp only [hfun, hUe, ↓reduceIte, f, Finset.sum_boole, Nat.cast_id]
      have hswap1 : W = ∑ m ∈ sideBoxes,
          ∑ T ∈ x.powerset.filter (fun T => s0 ≤ T.card),
            ∑ U ∈ x.powerset.filter (T ⊆ ·),
              (-1 : ℤ) ^ (U.card - T.card) * (if fits (B m) U then (1 : ℤ) else 0) := by
        dsimp only [W]
        calc _ = ∑ T ∈ x.powerset.filter (fun T => s0 ≤ T.card),
              ∑ U ∈ x.powerset.filter (T ⊆ ·),
                ∑ m ∈ sideBoxes, (-1 : ℤ) ^ (U.card - T.card) * (if fits (B m) U then (1 : ℤ) else 0) := by
              refine Finset.sum_congr rfl (fun T _ => Finset.sum_congr rfl (fun U hU => ?_))
              rw [hhfun_eq U (Finset.mem_filter.mp hU).1, Finset.mul_sum]
          _ = ∑ T ∈ x.powerset.filter (fun T => s0 ≤ T.card),
              ∑ m ∈ sideBoxes, ∑ U ∈ x.powerset.filter (T ⊆ ·),
                (-1 : ℤ) ^ (U.card - T.card) * (if fits (B m) U then (1 : ℤ) else 0) := by
              refine Finset.sum_congr rfl (fun T _ => Finset.sum_comm)
          _ = _ := Finset.sum_comm
      rw [hswap1]
      apply Finset.sum_nonneg
      intro m hm
      obtain ⟨u, _, hneg⟩ := hside_neg m hm
      let M : Finset (Idx w) := x \ posSet (B m)
      by_cases huM : u ∈ M
      · have hterm : ∀ T ∈ x.powerset.filter (fun T => s0 ≤ T.card),
            (∑ U ∈ x.powerset.filter (T ⊆ ·),
              (-1 : ℤ) ^ (U.card - T.card) * (if fits (B m) U then (1 : ℤ) else 0)) =
            (if T = M then (1 : ℤ) else 0) - (if T = M.erase u then (1 : ℤ) else 0) := by
          intro T hT
          have hind : ∀ U ∈ x.powerset.filter (T ⊆ ·),
              (if fits (B m) U then (1 : ℤ) else 0) =
              (if U ⊆ M then (1 : ℤ) else 0) - (if U ⊆ M.erase u then (1 : ℤ) else 0) := by
            intro U hU
            have hUx : U ⊆ x := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
            have hfit_iff : fits (B m) U ↔ U ⊆ M ∧ u ∈ U := by
              rw [fits_iff_disjoint_subset, hneg, Finset.singleton_subset_iff]
              exact ⟨fun ⟨hdisj, huU⟩ => ⟨fun z hz => Finset.mem_sdiff.mpr ⟨hUx hz, Finset.disjoint_left.mp hdisj hz⟩, huU⟩,
                     fun ⟨hUM, huU⟩ => ⟨Finset.disjoint_left.mpr (fun z hz => (Finset.mem_sdiff.mp (hUM hz)).2), huU⟩⟩
            by_cases hUM : U ⊆ M
            · by_cases huU : u ∈ U
              · have hnot : ¬ U ⊆ M.erase u := fun h => (Finset.notMem_erase u M) (h huU)
                rw [if_pos (hfit_iff.mpr ⟨hUM, huU⟩), if_pos hUM, if_neg hnot]; ring
              · have hsub : U ⊆ M.erase u := fun z hz =>
                  Finset.mem_erase.mpr ⟨fun h => huU (h ▸ hz), hUM hz⟩
                rw [if_neg (fun h => huU (hfit_iff.mp h).2), if_pos hUM, if_pos hsub]; ring
            · have hnot : ¬ U ⊆ M.erase u := fun h => hUM (h.trans (Finset.erase_subset u M))
              rw [if_neg (fun h => hUM (hfit_iff.mp h).1), if_neg hUM, if_neg hnot]; ring
          have hsplit : (∑ U ∈ x.powerset.filter (T ⊆ ·),
                (-1 : ℤ) ^ (U.card - T.card) * (if fits (B m) U then (1 : ℤ) else 0)) =
              (∑ U ∈ x.powerset.filter (T ⊆ ·), (-1 : ℤ) ^ (U.card - T.card) * (if U ⊆ M then (1 : ℤ) else 0)) -
              (∑ U ∈ x.powerset.filter (T ⊆ ·), (-1 : ℤ) ^ (U.card - T.card) * (if U ⊆ M.erase u then (1 : ℤ) else 0)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun U hU => ?_)
            rw [hind U hU]; ring
          rw [hsplit]
          have heval : ∀ A : Finset (Idx w), A ⊆ x →
              (∑ U ∈ x.powerset.filter (T ⊆ ·), (-1 : ℤ) ^ (U.card - T.card) * (if U ⊆ A then (1 : ℤ) else 0)) =
              if T = A then (1 : ℤ) else 0 := by
            intro A hAx
            by_cases hTA : T ⊆ A
            · have hfilt : (x.powerset.filter (T ⊆ ·)).filter (· ⊆ A) = A.powerset.filter (T ⊆ ·) := by
                ext U; simp only [Finset.mem_filter, Finset.mem_powerset]
                exact ⟨fun ⟨⟨_, hTU⟩, hUA⟩ => ⟨hUA, hTU⟩, fun ⟨hUA, hTU⟩ => ⟨⟨hUA.trans hAx, hTU⟩, hUA⟩⟩
              calc _ = ∑ U ∈ (x.powerset.filter (T ⊆ ·)).filter (· ⊆ A), (-1 : ℤ) ^ (U.card - T.card) := by
                    conv_rhs => rw [Finset.sum_filter]
                    refine Finset.sum_congr rfl (fun U _ => ?_)
                    by_cases h : U ⊆ A
                    · rw [if_pos h, if_pos h, mul_one]
                    · rw [if_neg h, if_neg h, mul_zero]
                _ = ∑ U ∈ A.powerset.filter (T ⊆ ·), (-1 : ℤ) ^ (U.card - T.card) := by rw [hfilt]
                _ = if T = A then 1 else 0 := sum_interval_alt hTA
            · rw [if_neg (fun h => hTA (by rw [h]))]
              apply Finset.sum_eq_zero; intro U hU
              have hnot : ¬ U ⊆ A := fun hUA => hTA ((Finset.mem_filter.mp hU).2.trans hUA)
              simp [hnot]
          rw [heval M Finset.sdiff_subset, heval (M.erase u) ((Finset.erase_subset u M).trans Finset.sdiff_subset)]
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        have hMp : M ∈ x.powerset := Finset.mem_powerset.mpr Finset.sdiff_subset
        have hMep : M.erase u ∈ x.powerset := Finset.mem_powerset.mpr ((Finset.erase_subset u M).trans Finset.sdiff_subset)
        simp only [Finset.mem_filter, hMp, hMep, true_and]
        have hcard_e : (M.erase u).card + 1 = M.card := Finset.card_erase_add_one huM
        by_cases h1 : s0 ≤ M.card <;> by_cases h2 : s0 ≤ (M.erase u).card <;> simp [h1, h2] <;> omega
      · apply le_of_eq; symm; apply Finset.sum_eq_zero; intro T _
        apply Finset.sum_eq_zero; intro U hU
        have hUx : U ⊆ x := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
        have hnf : ¬ fits (B m) U := by
          rw [fits_iff_disjoint_subset, hneg, Finset.singleton_subset_iff]
          rintro ⟨hdisj, huU⟩
          exact huM (Finset.mem_sdiff.mpr ⟨hUx huU, Finset.disjoint_left.mp hdisj huU⟩)
        simp [hnf]
    have hch_le : Nat.choose (x.card - 1) ((x.card - 2) / 2) ≤ r := by
      have h1 : (0 : ℤ) ≤ (b : ℤ) + Δ * ((-1 : ℤ) ^ (x.card - s0) * (Nat.choose (x.card - 1) (s0 - 1) : ℤ)) := by
        rw [← hWayA]; exact hWayB
      have h2 : Δ * ((-1 : ℤ) ^ (x.card - s0) * (Nat.choose (x.card - 1) (s0 - 1) : ℤ)) =
          ((-1 : ℤ) ^ (x.card - s0) * Δ) * (Nat.choose (x.card - 1) (s0 - 1) : ℤ) := by ring
      rw [h2] at h1
      have h3 : (Nat.choose (x.card - 1) (s0 - 1) : ℤ) ≤ (b : ℤ) := by
        have hmul : (Nat.choose (x.card - 1) (s0 - 1) : ℤ) * 1 ≤ (Nat.choose (x.card - 1) (s0 - 1) : ℤ) * (-((-1 : ℤ) ^ (x.card - s0) * Δ)) :=
          mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg _)
        linarith
      have h4 : Nat.choose (x.card - 1) (s0 - 1) ≤ b := Int.ofNat_le.mp h3
      omega
    have hx_eq := hprobe_eq x (Or.inr ⟨⟨s, hx_side⟩, hch_le⟩)
    rw [htgt_side s x hx_side] at hx_eq
    exact hx_ne hx_eq
  intro x
  by_cases hL_emp : ∀ i : Fin w, (false, i) ∉ x
  · have hxR : ∀ u ∈ x, u.1 = true := by
      rintro ⟨s, i⟩ hu; cases s with | false => exact absurd hu (hL_emp i) | true => rfl
    change cnt x = tgt x; rw [htgt_side true x hxR]
    apply hside_all true E0_L U_SR (by omega)
    · intro y hy hyne
      have heq : Finset.univ.filter (fun m => fits (B m) y) =
          E0_L ∪ U_SR.filter (fun m => fits (B m) y) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro hfit
          have hm : m ∈ E0 ∪ (U_SL ∪ U_SR) := by rw [hall_boxes]; exact Finset.mem_univ _
          rcases Finset.mem_union.mp hm with h0 | hU
          · by_cases hL : sideSet w false ⊆ posSet (B m)
            · by_cases hR : sideSet w true ⊆ posSet (B m)
              · exfalso; have : m ∈ E0_both := Finset.mem_filter.mpr ⟨h0, hL, hR⟩
                have := Finset.card_pos.mpr ⟨m, this⟩; omega
              · exact Or.inl (Finset.mem_filter.mpr ⟨h0, hL, hR⟩)
            · exfalso; have hR := (hE0_side m h0).resolve_left hL
              obtain ⟨u, hu⟩ := hyne
              exact Finset.disjoint_left.mp (fits_iff_disjoint_subset _ _ |>.mp hfit).1 hu (hR (mem_sideSet.mpr (hy u hu)))
          · rcases Finset.mem_union.mp hU with hSL | hSR
            · exfalso; obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hSL
              obtain ⟨u, hu⟩ := hyne
              exact Finset.disjoint_left.mp (fits_iff_disjoint_subset _ _ |>.mp hfit).1 hu (hSL_posR i m hi (mem_sideSet.mpr (hy u hu)))
            · exact Or.inr ⟨hSR, hfit⟩
        · rintro (hL | ⟨_, hfit⟩)
          · rw [fits_iff_disjoint_subset]
            have h0 : negSet (B m) = ∅ := (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2
            refine ⟨Finset.disjoint_left.mpr (fun u hu hp => ?_), by rw [h0]; exact Finset.empty_subset _⟩
            rcases u with ⟨s, j⟩; have hs : s = true := hy (s, j) hu; subst hs
            exact hE0_L_clean m hL j hp
          · exact hfit
      have hdisj : Disjoint E0_L (U_SR.filter (fun m => fits (B m) y)) :=
        (hdisj_E0_U.mono (Finset.filter_subset _ _) Finset.subset_union_right).mono_right (Finset.filter_subset _ _)
      change (Finset.univ.filter (fun m => fits (B m) y)).card = _
      rw [heq, Finset.card_union_of_disjoint hdisj]
    · intro m hm; obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hm
      exact ⟨(true, j), rfl, (Finset.mem_filter.mp hj).2⟩
    · exact hxR
  · by_cases hR_emp : ∀ j : Fin w, (true, j) ∉ x
    · have hxL : ∀ u ∈ x, u.1 = false := by
        rintro ⟨s, i⟩ hu; cases s with | false => rfl | true => exact absurd hu (hR_emp i)
      change cnt x = tgt x; rw [htgt_side false x hxL]
      apply hside_all false E0_R U_SL (by omega)
      · intro y hy hyne
        have heq : Finset.univ.filter (fun m => fits (B m) y) =
            E0_R ∪ U_SL.filter (fun m => fits (B m) y) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · intro hfit
            have hm : m ∈ E0 ∪ (U_SL ∪ U_SR) := by rw [hall_boxes]; exact Finset.mem_univ _
            rcases Finset.mem_union.mp hm with h0 | hU
            · by_cases hR : sideSet w true ⊆ posSet (B m)
              · by_cases hL : sideSet w false ⊆ posSet (B m)
                · exfalso; have : m ∈ E0_both := Finset.mem_filter.mpr ⟨h0, hL, hR⟩
                  have := Finset.card_pos.mpr ⟨m, this⟩; omega
                · exact Or.inl (Finset.mem_filter.mpr ⟨h0, hR, hL⟩)
              · exfalso; have hL := (hE0_side m h0).resolve_right hR
                obtain ⟨u, hu⟩ := hyne
                exact Finset.disjoint_left.mp (fits_iff_disjoint_subset _ _ |>.mp hfit).1 hu (hL (mem_sideSet.mpr (hy u hu)))
            · rcases Finset.mem_union.mp hU with hSL | hSR
              · exact Or.inr ⟨hSL, hfit⟩
              · exfalso; obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hSR
                obtain ⟨u, hu⟩ := hyne
                exact Finset.disjoint_left.mp (fits_iff_disjoint_subset _ _ |>.mp hfit).1 hu (hSR_posL j m hj (mem_sideSet.mpr (hy u hu)))
          · rintro (hR | ⟨_, hfit⟩)
            · rw [fits_iff_disjoint_subset]
              have h0 : negSet (B m) = ∅ := (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).2
              refine ⟨Finset.disjoint_left.mpr (fun u hu hp => ?_), by rw [h0]; exact Finset.empty_subset _⟩
              rcases u with ⟨s, i⟩; have hs : s = false := hy (s, i) hu; subst hs
              exact hE0_R_clean m hR i hp
            · exact hfit
        have hdisj : Disjoint E0_R (U_SL.filter (fun m => fits (B m) y)) :=
          (hdisj_E0_U.mono (Finset.filter_subset _ _) Finset.subset_union_left).mono_right (Finset.filter_subset _ _)
        change (Finset.univ.filter (fun m => fits (B m) y)).card = _
        rw [heq, Finset.card_union_of_disjoint hdisj]
      · intro m hm; obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hm
        exact ⟨(false, i), rfl, (Finset.mem_filter.mp hi).2⟩
      · exact hxL
    · push_neg at hL_emp hR_emp
      obtain ⟨i, hi⟩ := hL_emp; obtain ⟨j, hj⟩ := hR_emp
      have ht0 : (if ∃ s : Bool, ∀ k : Fin w, (s, k) ∉ x then r else 0) = 0 := by
        rw [if_neg]; rintro ⟨s, hs⟩; cases s with | false => exact hs i hi | true => exact hs j hj
      rw [ht0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m _ hfit
      have hdisj := (fits_iff_disjoint_subset (B m) x).mp hfit |>.1
      rcases hall_side m with hL | hR
      · exact Finset.disjoint_left.mp hdisj hi (hL (mem_sideSet.mpr rfl))
      · exact Finset.disjoint_left.mp hdisj hj (hR (mem_sideSet.mpr rfl))

private def liftSet {k : Nat} (A : Finset (Fin k)) : Finset (Fin (k + 1)) :=
  A.image Fin.castSucc

private lemma liftSet_card {k : Nat} (A : Finset (Fin k)) : (liftSet A).card = A.card :=
  Finset.card_image_of_injective A (Fin.castSucc_injective k)

private lemma last_notMem_liftSet {k : Nat} (A : Finset (Fin k)) : Fin.last k ∉ liftSet A := by
  simp only [liftSet, Finset.mem_image, not_exists, not_and]
  intro i _ hi
  exact (Fin.castSucc_lt_last i).ne hi

private lemma liftSet_injective {k : Nat} : Function.Injective (@liftSet k) := by
  intro A B h
  ext i
  have := Finset.ext_iff.mp h (Fin.castSucc i)
  simpa [liftSet, (Fin.castSucc_injective k).eq_iff] using this

private lemma insert_last_liftSet_injective {k : Nat} :
    Function.Injective (fun A : Finset (Fin k) => insert (Fin.last k) (liftSet A)) := by
  intro A B h
  apply liftSet_injective
  ext x
  by_cases hx : x = Fin.last k
  · subst hx; simp [last_notMem_liftSet]
  · have := Finset.ext_iff.mp h x
    simpa [Finset.mem_insert, hx] using this

private def scd : (k : Nat) → List (List (Finset (Fin k)))
  | 0 => [[∅]]
  | k + 1 =>
    (scd k).flatMap (fun ch =>
      let c1 := ch.map liftSet ++ [insert (Fin.last k) (liftSet (ch.getLastD ∅))]
      if ch.length ≥ 2 then
        let c2 := (ch.dropLast).map (fun S => insert (Fin.last k) (liftSet S))
        [c1, c2]
      else [c1])

private def isSymChain {k : Nat} (ch : List (Finset (Fin k))) : Prop :=
  ch ≠ [] ∧
  (∀ i : Nat, (h : i + 1 < ch.length) →
    ch[i] ⊆ ch[i + 1] ∧ (ch[i + 1]).card = (ch[i]).card + 1) ∧
  (ch.headD ∅).card + (ch.getLastD ∅).card = k ∧
  ch.length = (ch.getLastD ∅).card - (ch.headD ∅).card + 1 ∧
  2 * (ch.headD ∅).card ≤ k

private lemma headD_map_lift {k : Nat} (ch : List (Finset (Fin k))) (hne : ch ≠ []) :
    (ch.map liftSet).headD ∅ = liftSet (ch.headD ∅) := by
  cases ch with
  | nil => exact absurd rfl hne
  | cons a t => rfl

private lemma getLastD_append_singleton {α : Type*} (l : List α) (x d : α) :
    (l ++ [x]).getLastD d = x := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.cons_append, List.getLastD]
    cases t with
    | nil => rfl
    | cons b u => exact ih

private lemma headD_append_of_ne_nil {α : Type*} {l : List α} (hne : l ≠ []) (r : List α) (d : α) :
    (l ++ r).headD d = l.headD d := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t => rfl

private lemma getLastD_eq_getElem {α : Type*} (l : List α) (hne : l ≠ []) (d : α) :
    l.getLastD d = l[l.length - 1]'(by cases l with | nil => exact absurd rfl hne | cons _ _ => simp) := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b u =>
      simp only [List.getLastD]
      have := ih (List.cons_ne_nil b u)
      simpa [List.getLastD] using this

private lemma headD_eq_getElem {α : Type*} (l : List α) (hne : l ≠ []) (d : α) :
    l.headD d = l[0]'(by cases l with | nil => exact absurd rfl hne | cons _ _ => simp) := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t => rfl

private lemma dropLast_append_getLastD {α : Type*} (l : List α) (hne : l ≠ []) (d : α) :
    l.dropLast ++ [l.getLastD d] = l := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b u =>
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b u), List.cons_append, List.getLastD]
      exact congrArg (a :: ·) (ih (List.cons_ne_nil b u))

private lemma isSymChain_card_idx {k : Nat} {ch : List (Finset (Fin k))} (h : isSymChain ch) :
    ∀ i (hi : i < ch.length), (ch[i]).card = (ch.headD ∅).card + i := by
  intro i
  induction i with
  | zero => intro hi; rw [headD_eq_getElem ch h.1]; simp
  | succ j ihj =>
    intro hj
    rw [(h.2.1 j hj).2, ihj (by omega)]
    omega

private lemma scd_isSymChain (k : Nat) : ∀ ch ∈ scd k, isSymChain ch := by
  induction k with
  | zero =>
    intro ch hch
    simp only [scd, List.mem_singleton] at hch
    subst hch
    refine ⟨by decide, fun i h => by simp at h, by simp [List.headD, List.getLastD], by simp [List.headD, List.getLastD], by simp [List.headD]⟩
  | succ k ih =>
    intro ch hch
    simp only [scd, List.mem_flatMap] at hch
    obtain ⟨c, hc, hmem⟩ := hch
    have hsc := ih c hc
    have ⟨hc_ne, hc_step, hc_sum, hc_len, hc_2a⟩ := hsc
    have hcard_idx := isSymChain_card_idx hsc
    by_cases hlen2 : c.length ≥ 2
    · rw [if_pos hlen2] at hmem
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
      rcases hmem with rfl | rfl
      · have hmap_ne : c.map liftSet ≠ [] := by simp [hc_ne]
        refine ⟨by simp, ?_, ?_, ?_, ?_⟩
        · intro i hi
          simp only [List.length_append, List.length_map, List.length_singleton] at hi
          by_cases hlt : i + 1 < c.length
          · have h1 : (c.map liftSet ++ [insert (Fin.last k) (liftSet (c.getLastD ∅))])[i] =
                liftSet (c[i]'(by omega)) := by
              rw [List.getElem_append_left (by simp; omega), List.getElem_map]
            have h2 : (c.map liftSet ++ [insert (Fin.last k) (liftSet (c.getLastD ∅))])[i + 1] =
                liftSet (c[i + 1]'hlt) := by
              rw [List.getElem_append_left (by simp; omega), List.getElem_map]
            rw [h1, h2, liftSet_card, liftSet_card]
            exact ⟨Finset.image_subset_image (hc_step i hlt).1, (hc_step i hlt).2⟩
          · have hi_eq : i = c.length - 1 := by omega
            have h1 : (c.map liftSet ++ [insert (Fin.last k) (liftSet (c.getLastD ∅))])[i] =
                liftSet (c.getLastD ∅) := by
              rw [List.getElem_append_left (by simp; omega), List.getElem_map, getLastD_eq_getElem c hc_ne]
              congr 1; simp [hi_eq]
            have h2 : (c.map liftSet ++ [insert (Fin.last k) (liftSet (c.getLastD ∅))])[i + 1] =
                insert (Fin.last k) (liftSet (c.getLastD ∅)) := by
              rw [List.getElem_append_right (by simp; omega)]
              have : i + 1 - (c.map liftSet).length = 0 := by simp; omega
              simp [this]
            rw [h1, h2]
            exact ⟨Finset.subset_insert _ _, Finset.card_insert_of_notMem (last_notMem_liftSet _)⟩
        · rw [headD_append_of_ne_nil hmap_ne, headD_map_lift c hc_ne, getLastD_append_singleton,
              liftSet_card, Finset.card_insert_of_notMem (last_notMem_liftSet _), liftSet_card]; omega
        · rw [List.length_append, List.length_map, List.length_singleton,
              headD_append_of_ne_nil hmap_ne, headD_map_lift c hc_ne, getLastD_append_singleton,
              liftSet_card, Finset.card_insert_of_notMem (last_notMem_liftSet _), liftSet_card]; omega
        · rw [headD_append_of_ne_nil hmap_ne, headD_map_lift c hc_ne, liftSet_card]; omega
      · have hdl_len : c.dropLast.length = c.length - 1 := List.length_dropLast
        have hdl_ne : c.dropLast ≠ [] := by
          intro h; have := congrArg List.length h; simp [hdl_len] at this; omega
        have hdl_get : ∀ i (hi : i < c.dropLast.length), c.dropLast[i]'hi = c[i]'(by omega) :=
          fun i hi => List.getElem_dropLast hi
        have hdl_map_ne : c.dropLast.map (fun S => insert (Fin.last k) (liftSet S)) ≠ [] :=
          mt List.map_eq_nil_iff.mp hdl_ne
        have hhead : (c.dropLast.map (fun S => insert (Fin.last k) (liftSet S))).headD ∅ =
            insert (Fin.last k) (liftSet (c.headD ∅)) := by
          rw [headD_eq_getElem _ hdl_map_ne, List.getElem_map, hdl_get 0 (by omega), headD_eq_getElem c hc_ne]
        have hlast : (c.dropLast.map (fun S => insert (Fin.last k) (liftSet S))).getLastD ∅ =
            insert (Fin.last k) (liftSet (c[c.length - 2]'(by omega))) := by
          rw [getLastD_eq_getElem _ hdl_map_ne, List.getElem_map]
          have hidx : (c.dropLast.map (fun S => insert (Fin.last k) (liftSet S))).length - 1 = c.length - 2 := by
            rw [List.length_map, hdl_len]; omega
          have hlt_dl : (c.dropLast.map (fun S => insert (Fin.last k) (liftSet S))).length - 1 < c.dropLast.length := by
            rw [List.length_map]; omega
          rw [hdl_get _ hlt_dl]
          congr 2
          have hfe : (⟨(c.dropLast.map (fun S => insert (Fin.last k) (liftSet S))).length - 1, by rw [List.length_map, hdl_len]; omega⟩ : Fin c.length) = ⟨c.length - 2, by omega⟩ := Fin.ext hidx
          exact congrArg (fun idx : Fin c.length => c[idx.1]'idx.2) hfe
        have hlast_card : (c[c.length - 2]'(by omega)).card + 1 = (c.getLastD ∅).card := by
          rw [hcard_idx (c.length - 2) (by omega), getLastD_eq_getElem c hc_ne, hcard_idx (c.length - 1) (by omega)]; omega
        refine ⟨hdl_map_ne, ?_, ?_, ?_, ?_⟩
        · intro i hi
          simp only [List.length_map, hdl_len] at hi
          simp only [List.getElem_map, hdl_get i (by omega), hdl_get (i + 1) (by omega)]
          have hst := hc_step i (by omega)
          refine ⟨Finset.insert_subset_insert _ (Finset.image_subset_image hst.1), ?_⟩
          rw [Finset.card_insert_of_notMem (last_notMem_liftSet _),
              Finset.card_insert_of_notMem (last_notMem_liftSet _), liftSet_card, liftSet_card, hst.2]
        · rw [hhead, hlast, Finset.card_insert_of_notMem (last_notMem_liftSet _),
              Finset.card_insert_of_notMem (last_notMem_liftSet _), liftSet_card, liftSet_card]; omega
        · rw [List.length_map, hdl_len, hhead, hlast,
              Finset.card_insert_of_notMem (last_notMem_liftSet _),
              Finset.card_insert_of_notMem (last_notMem_liftSet _), liftSet_card, liftSet_card]; omega
        · rw [hhead, Finset.card_insert_of_notMem (last_notMem_liftSet _), liftSet_card]; omega
    · rw [if_neg hlen2] at hmem
      simp only [List.mem_singleton] at hmem
      subst hmem
      have hlen1 : c.length = 1 := by have : 0 < c.length := List.length_pos_iff.mpr hc_ne; omega
      have hmap_ne : c.map liftSet ≠ [] := by simp [hc_ne]
      refine ⟨by simp, ?_, ?_, ?_, ?_⟩
      · intro i hi
        simp only [List.length_append, List.length_map, List.length_singleton, hlen1] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        have h1 : (c.map liftSet ++ [insert (Fin.last k) (liftSet (c.getLastD ∅))])[0] =
            liftSet (c.getLastD ∅) := by
          rw [List.getElem_append_left (by simp [hlen1]), List.getElem_map, getLastD_eq_getElem c hc_ne]
          congr 1; simp [hlen1]
        have h2 : (c.map liftSet ++ [insert (Fin.last k) (liftSet (c.getLastD ∅))])[1] =
            insert (Fin.last k) (liftSet (c.getLastD ∅)) := by
          rw [List.getElem_append_right (by simp [hlen1])]; simp [hlen1]
        rw [h1, h2]
        exact ⟨Finset.subset_insert _ _, Finset.card_insert_of_notMem (last_notMem_liftSet _)⟩
      · rw [headD_append_of_ne_nil hmap_ne, headD_map_lift c hc_ne, getLastD_append_singleton,
            liftSet_card, Finset.card_insert_of_notMem (last_notMem_liftSet _), liftSet_card]; omega
      · rw [List.length_append, List.length_map, List.length_singleton,
            headD_append_of_ne_nil hmap_ne, headD_map_lift c hc_ne, getLastD_append_singleton,
            liftSet_card, Finset.card_insert_of_notMem (last_notMem_liftSet _), liftSet_card]; omega
      · rw [headD_append_of_ne_nil hmap_ne, headD_map_lift c hc_ne, liftSet_card]; omega

private lemma list_countP_flatten {α : Type*} (L : List (List α)) (p : α → Bool) :
    L.flatten.countP p = (L.map (fun l => l.countP p)).sum := by
  induction L with
  | nil => rfl
  | cons a t ih => simp [List.flatten, List.countP_append, ih]

private lemma list_countP_map {α β : Type*} (l : List α) (f : α → β) (p : β → Bool) :
    (l.map f).countP p = l.countP (fun x => p (f x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.countP_cons, ih]

private lemma scd_flatten_countP_eq (k : Nat) :
    ∀ T : Finset (Fin k), ((scd k).flatten).countP (fun S => decide (S = T)) = 1 := by
  induction k with
  | zero =>
    intro T
    have hT : T = ∅ := Finset.eq_empty_of_isEmpty T
    subst hT; simp [scd]
  | succ k ih =>
    intro T
    let f1 : Finset (Fin k) → Finset (Fin (k + 1)) := liftSet
    let f2 : Finset (Fin k) → Finset (Fin (k + 1)) := fun S => insert (Fin.last k) (liftSet S)
    let p : Finset (Fin (k + 1)) → Bool := fun S => decide (S = T)
    have hstep : ∀ ch ∈ scd k,
        ((let c1 := ch.map liftSet ++ [insert (Fin.last k) (liftSet (ch.getLastD ∅))]
          if ch.length ≥ 2 then
            let c2 := (ch.dropLast).map (fun S => insert (Fin.last k) (liftSet S))
            [c1, c2]
          else [c1]).flatten).countP p =
        ch.countP (fun S => p (f1 S)) + ch.countP (fun S => p (f2 S)) := by
      intro ch hch
      have hne : ch ≠ [] := (scd_isSymChain k ch hch).1
      have hdl := dropLast_append_getLastD ch hne ∅
      by_cases hlen2 : ch.length ≥ 2
      · rw [if_pos hlen2]
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.countP_append, list_countP_map]
        have h2 : ch.dropLast.countP (fun S => p (f2 S)) + [f2 (ch.getLastD ∅)].countP p =
            ch.countP (fun S => p (f2 S)) := by
          conv_rhs => rw [← hdl]
          rw [List.countP_append]
          simp only [List.countP_cons, List.countP_nil]
        change ch.countP (fun S => p (f1 S)) + [f2 (ch.getLastD ∅)].countP p + ch.dropLast.countP (fun S => p (f2 S)) = _
        omega
      · rw [if_neg hlen2]
        have hlen1 : ch.length = 1 := by have := List.length_pos_iff.mpr hne; omega
        cases ch with
        | nil => exact absurd rfl hne
        | cons a t =>
          cases t with
          | nil =>
            simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_cons, List.map_nil,
              List.cons_append, List.nil_append, List.getLastD, List.getLast_singleton, List.countP_cons, List.countP_nil, f1, f2]
            cases h1 : p (liftSet a) <;> cases h2 : p (insert (Fin.last k) (liftSet a)) <;> simp [h1, h2]
          | cons b u => simp at hlen1
    have hflat_eq : ((scd (k + 1)).flatten).countP p =
        ((scd k).flatten).countP (fun S => p (f1 S)) + ((scd k).flatten).countP (fun S => p (f2 S)) := by
      simp only [scd]
      have haux : ∀ L : List (List (Finset (Fin k))), (∀ ch ∈ L, ch ∈ scd k) →
          (L.flatMap (fun ch =>
            let c1 := ch.map liftSet ++ [insert (Fin.last k) (liftSet (ch.getLastD ∅))]
            if ch.length ≥ 2 then
              let c2 := (ch.dropLast).map (fun S => insert (Fin.last k) (liftSet S))
              [c1, c2]
            else [c1])).flatten.countP p =
          L.flatten.countP (fun S => p (f1 S)) + L.flatten.countP (fun S => p (f2 S)) := by
        intro L hL
        induction L with
        | nil => simp
        | cons ch rest ihr =>
          simp only [List.flatMap_cons, List.flatten_append, List.countP_append, List.flatten_cons]
          rw [hstep ch (hL ch (by simp)), ihr (fun c hc => hL c (by simp [hc]))]
          omega
      exact haux (scd k) (fun _ h => h)
    rw [hflat_eq]
    by_cases hlast : Fin.last k ∈ T
    · let S0 : Finset (Fin k) := Finset.univ.filter (fun i => Fin.castSucc i ∈ T)
      have hT_eq : f2 S0 = T := by
        ext x
        simp only [f2, liftSet, S0, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact hlast
          · exact hi
        · revert x
          refine Fin.lastCases (fun _ => Or.inl rfl) (fun i hx => Or.inr ⟨i, hx, rfl⟩)
      have h1 : ((scd k).flatten).countP (fun S => p (f1 S)) = 0 := by
        rw [List.countP_eq_zero]
        intro S _
        simp only [p, decide_eq_true_eq]
        intro heq; rw [← heq] at hlast
        exact last_notMem_liftSet S hlast
      have h2 : ((scd k).flatten).countP (fun S => p (f2 S)) =
          ((scd k).flatten).countP (fun S => decide (S = S0)) := by
        congr 1; funext S
        simp only [p]
        rw [← hT_eq]
        congr 1
        exact propext insert_last_liftSet_injective.eq_iff
      rw [h1, zero_add, h2, ih S0]
    · let S0 : Finset (Fin k) := Finset.univ.filter (fun i => Fin.castSucc i ∈ T)
      have hT_eq : f1 S0 = T := by
        ext x
        simp only [f1, liftSet, S0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · revert x
          refine Fin.lastCases (fun hx => absurd hx hlast) (fun i hx => ⟨i, hx, rfl⟩)
      have h2 : ((scd k).flatten).countP (fun S => p (f2 S)) = 0 := by
        rw [List.countP_eq_zero]
        intro S _
        simp only [p, decide_eq_true_eq]
        intro heq; apply hlast; rw [← heq]; exact Finset.mem_insert_self _ _
      have h1 : ((scd k).flatten).countP (fun S => p (f1 S)) =
          ((scd k).flatten).countP (fun S => decide (S = S0)) := by
        congr 1; funext S
        simp only [p]
        rw [← hT_eq]
        congr 1
        exact propext liftSet_injective.eq_iff
      rw [h2, add_zero, h1, ih S0]

private lemma list_countP_sum_univ {α : Type*} [Fintype α] [DecidableEq α]
    (l : List α) (h1 : ∀ x : α, l.countP (fun y => decide (y = x)) = 1) (p : α → Bool) :
    l.countP p = (Finset.univ.filter (fun x => p x = true)).card := by
  have hsum : ∀ (S : Finset α), l.countP (fun y => decide (y ∈ S)) = S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hadd : ∀ y : α,
          (if decide (y ∈ insert a s) then (1 : Nat) else 0) =
          (if decide (y = a) then 1 else 0) + (if decide (y ∈ s) then 1 else 0) := by
        intro y
        by_cases hya : y = a
        · subst hya; simp [ha]
        · by_cases hys : y ∈ s <;> simp [hya, hys]
      have hcp : ∀ (q : α → Bool), l.countP q = (l.map (fun y => if q y then 1 else 0)).sum := by
        intro q; clear h1 ih; induction l with
        | nil => rfl
        | cons x xs ihx =>
          simp only [List.countP_cons, List.map_cons, List.sum_cons]
          rw [ihx]
          cases hq : q x <;> simp [hq] <;> omega
      have hmap : (l.map (fun y => if decide (y ∈ insert a s) then 1 else 0)).sum =
          (l.map (fun y => if decide (y = a) then 1 else 0)).sum +
          (l.map (fun y => if decide (y ∈ s) then 1 else 0)).sum := by
        clear ih h1 hcp
        induction l with
        | nil => simp
        | cons x xs ihx => simp only [List.map_cons, List.sum_cons, hadd x]; omega
      rw [hcp (fun y => decide (y ∈ insert a s)), hmap, ← hcp (fun y => decide (y = a)),
          ← hcp (fun y => decide (y ∈ s)), h1 a, ih, Finset.card_insert_of_notMem ha]
      omega
  have heq : p = (fun y => decide (y ∈ Finset.univ.filter (fun x => p x = true))) := by
    funext y; cases h : p y <;> simp [h]
  conv_lhs => rw [heq]
  exact hsum _

private lemma chain_countP_card {k : Nat} {ch : List (Finset (Fin k))} (h : isSymChain ch)
    (s : Nat) (hs : 2 * s ≤ k) :
    ch.countP (fun T => decide (T.card = s)) = if (ch.headD ∅).card ≤ s then 1 else 0 := by
  have hcard := isSymChain_card_idx h
  have hlen := h.2.2.2.1
  have hsum := h.2.2.1
  have hcp_fin : ch.countP (fun T => decide (T.card = s)) =
      (Finset.univ.filter (fun i : Fin ch.length => (ch[i.1]'i.2).card = s)).card := by
    clear hcard hlen hsum h
    induction ch with
    | nil => simp
    | cons a t ih =>
      simp only [List.countP_cons]
      have hbi : (Finset.univ.filter (fun i : Fin (t.length + 1) => ((a :: t)[i.1]'i.2).card = s)).card =
          (if a.card = s then 1 else 0) +
          (Finset.univ.filter (fun i : Fin t.length => (t[i.1]'i.2).card = s)).card := by
        have hpart : Finset.univ.filter (fun i : Fin (t.length + 1) => ((a :: t)[i.1]'i.2).card = s) =
            (if a.card = s then {(0 : Fin (t.length + 1))} else ∅) ∪
            (Finset.univ.filter (fun i : Fin t.length => (t[i.1]'i.2).card = s)).image Fin.succ := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_image, Fin.succ_ne_zero, and_false, exists_false, or_false]
            split_ifs with ha <;> simp [ha]
          · intro j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_image, Fin.succ_inj, exists_eq_right]
            have h0 : j.succ ≠ 0 := Fin.succ_ne_zero j
            split_ifs <;> simp [h0]
        rw [hpart, Finset.card_union_of_disjoint]
        · rw [Finset.card_image_of_injective _ (Fin.succ_injective _)]
          split_ifs <;> simp
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx2
          split_ifs at hx1
          · simp only [Finset.mem_singleton] at hx1; exact Fin.succ_ne_zero j hx1
          · exact Finset.notMem_empty _ hx1
      change _ = (Finset.univ.filter (fun i : Fin (t.length + 1) => ((a :: t)[i.1]'i.2).card = s)).card
      rw [hbi, ← ih]; by_cases ha : a.card = s <;> simp [ha] <;> omega
  rw [hcp_fin]
  by_cases hle : (ch.headD ∅).card ≤ s
  · rw [if_pos hle]
    have hidx_lt : s - (ch.headD ∅).card < ch.length := by omega
    have heq : Finset.univ.filter (fun i : Fin ch.length => (ch[i.1]'i.2).card = s) =
        {⟨s - (ch.headD ∅).card, hidx_lt⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        hcard i.1 i.2]
      omega
    rw [heq, Finset.card_singleton]
  · rw [if_neg hle, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; rw [hcard i.1 i.2]; omega

private lemma scd_le_count (k s : Nat) (hs : 2 * s ≤ k) :
    ((scd k).filter (fun ch => decide ((ch.headD ∅).card ≤ s))).length = Nat.choose k s := by
  have h1 : ((scd k).flatten).countP (fun T => decide (T.card = s)) =
      ((scd k).filter (fun ch => decide ((ch.headD ∅).card ≤ s))).length := by
    rw [list_countP_flatten]
    have hmap : ∀ L : List (List (Finset (Fin k))), (∀ ch ∈ L, isSymChain ch) →
        (L.map (fun l => l.countP (fun T => decide (T.card = s)))).sum =
        (L.filter (fun ch => decide ((ch.headD ∅).card ≤ s))).length := by
      intro L hL
      induction L with
      | nil => simp
      | cons ch t iht =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons,
          chain_countP_card (hL ch (by simp)) s hs, iht (fun c hc => hL c (by simp [hc]))]
        by_cases h : (ch.headD ∅).card ≤ s
        · simp only [h, decide_true, ↓reduceIte, List.length_cons]; omega
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    exact hmap (scd k) (scd_isSymChain k)
  rw [← h1, list_countP_sum_univ _ (scd_flatten_countP_eq k)]
  have hfilt : (Finset.univ : Finset (Finset (Fin k))).filter (fun T => decide (T.card = s) = true) =
      (Finset.univ : Finset (Fin k)).powersetCard s := by
    ext T; simp [Finset.mem_powersetCard]
  rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma scd_eq_count_zero (k : Nat) :
    ((scd k).filter (fun ch => decide ((ch.headD ∅).card = 0))).length = 1 := by
  have h := scd_le_count k 0 (by omega)
  simpa using h

private lemma scd_eq_count_rel (k a : Nat) (ha1 : 1 ≤ a) (ha : 2 * a ≤ k) :
    ((scd k).filter (fun ch => decide ((ch.headD ∅).card = a))).length + Nat.choose k (a - 1) =
    Nat.choose k a := by
  rw [← scd_le_count k a ha, ← scd_le_count k (a - 1) (by omega)]
  have hsplit : ∀ L : List (List (Finset (Fin k))),
      (L.filter (fun ch => decide ((ch.headD ∅).card = a))).length +
      (L.filter (fun ch => decide ((ch.headD ∅).card ≤ a - 1))).length =
      (L.filter (fun ch => decide ((ch.headD ∅).card ≤ a))).length := by
    intro L
    induction L with
    | nil => simp
    | cons ch t iht =>
      simp only [List.filter_cons]
      by_cases h1 : (ch.headD ∅).card = a
      · have h2 : ¬ (ch.headD ∅).card ≤ a - 1 := by omega
        have h3 : (ch.headD ∅).card ≤ a := by omega
        rw [if_pos (decide_eq_true h1), if_neg (by simp only [decide_eq_true_eq]; exact h2), if_pos (decide_eq_true h3), List.length_cons, List.length_cons]; have := iht; omega
      · by_cases h2 : (ch.headD ∅).card ≤ a - 1
        · have h3 : (ch.headD ∅).card ≤ a := by omega
          simp only [h1, h2, h3, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]; have := iht; omega
        · have h3 : ¬ (ch.headD ∅).card ≤ a := by omega
          simp only [h1, h2, h3, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]; have := iht; omega
  exact hsplit (scd k)

private lemma scd_parity_min (k : Nat) (hk : 2 ≤ k) :
    let E := ((scd k).filter (fun ch => decide ((ch.headD ∅).card % 2 = 0))).length
    let O := ((scd k).filter (fun ch => decide ((ch.headD ∅).card % 2 = 1))).length
    min E O = Nat.choose (k - 1) ((k - 2) / 2) := by
  let eqC (a : Nat) : Nat := ((scd k).filter (fun ch => decide ((ch.headD ∅).card = a))).length
  have hrel2 : ∀ a, 2 ≤ a → 2 * a ≤ k → eqC a + Nat.choose (k - 1) (a - 2) = Nat.choose (k - 1) a := by
    intro a ha2 hak
    have h1 := scd_eq_count_rel k a (by omega) hak
    have hk_eq : k = (k - 1) + 1 := by omega
    have ha_eq : a = (a - 1) + 1 := by omega
    have ha1_eq : a - 1 = (a - 2) + 1 := by omega
    have hp1 : Nat.choose k a = Nat.choose (k - 1) (a - 1) + Nat.choose (k - 1) a := by
      conv_lhs => rw [hk_eq, ha_eq]; rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, show a - 1 + 1 = a by omega]
    have hp2 : Nat.choose k (a - 1) = Nat.choose (k - 1) (a - 2) + Nat.choose (k - 1) (a - 1) := by
      conv_lhs => rw [hk_eq, ha1_eq]; rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, show a - 2 + 1 = a - 1 by omega]
    dsimp only [eqC]; omega
  have heq0 : eqC 0 = Nat.choose (k - 1) 0 := by dsimp only [eqC]; rw [scd_eq_count_zero, Nat.choose_zero_right]
  have heq1 : eqC 1 = Nat.choose (k - 1) 1 := by
    have h1 := scd_eq_count_rel k 1 (by omega) (by omega)
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.choose_one_right] at h1 ⊢
    dsimp only [eqC]; omega
  have hsum_even : ∀ t, 2 * (2 * t) ≤ k → ∑ j ∈ Finset.range (t + 1), eqC (2 * j) = Nat.choose (k - 1) (2 * t) := by
    intro t
    induction t with
    | zero => intro _; simp [heq0]
    | succ t iht =>
      intro ht
      rw [Finset.sum_range_succ, iht (by omega)]
      have := hrel2 (2 * (t + 1)) (by omega) ht
      rw [show 2 * (t + 1) - 2 = 2 * t by omega] at this
      omega
  have hsum_odd : ∀ t, 2 * (2 * t + 1) ≤ k → ∑ j ∈ Finset.range (t + 1), eqC (2 * j + 1) = Nat.choose (k - 1) (2 * t + 1) := by
    intro t
    induction t with
    | zero => intro _; simp [heq1]
    | succ t iht =>
      intro ht
      rw [Finset.sum_range_succ, iht (by omega)]
      have := hrel2 (2 * (t + 1) + 1) (by omega) ht
      rw [show 2 * (t + 1) + 1 - 2 = 2 * t + 1 by omega] at this
      omega
  have hbound : ∀ ch ∈ scd k, (ch.headD ∅).card ≤ k / 2 := fun ch hch => by
    have := (scd_isSymChain k ch hch).2.2.2.2; omega
  have hfilter_sum : ∀ (p : Nat) (hp2 : p < 2) (N : Nat),
      (∀ ch ∈ scd k, (ch.headD ∅).card % 2 = p → (ch.headD ∅).card / 2 < N) →
      ((scd k).filter (fun ch => decide ((ch.headD ∅).card % 2 = p))).length =
      ∑ j ∈ Finset.range N, eqC (2 * j + p) := by
    intro p hp2 N hN
    have hgen : ∀ L : List (List (Finset (Fin k))),
        (∀ ch ∈ L, (ch.headD ∅).card % 2 = p → (ch.headD ∅).card / 2 < N) →
        (L.filter (fun ch => decide ((ch.headD ∅).card % 2 = p))).length =
        ∑ j ∈ Finset.range N, (L.filter (fun ch => decide ((ch.headD ∅).card = 2 * j + p))).length := by
      intro L hL
      induction L with
      | nil => simp
      | cons ch t iht =>
        have hih := iht (fun c hc => hL c (by simp [hc]))
        simp only [List.filter_cons]
        by_cases hp : (ch.headD ∅).card % 2 = p
        · have hlt : (ch.headD ∅).card / 2 < N := hL ch (by simp) hp
          have hrew : ∀ j ∈ Finset.range N,
              (if decide ((ch.headD ∅).card = 2 * j + p) then ch :: t.filter (fun c => decide ((c.headD ∅).card = 2 * j + p))
               else t.filter (fun c => decide ((c.headD ∅).card = 2 * j + p))).length =
              (if j = (ch.headD ∅).card / 2 then 1 else 0) +
              (t.filter (fun c => decide ((c.headD ∅).card = 2 * j + p))).length := by
            intro j _
            by_cases hj : j = (ch.headD ∅).card / 2
            · subst hj
              have heq : (ch.headD ∅).card = 2 * ((ch.headD ∅).card / 2) + p := by omega
              rw [if_pos (decide_eq_true heq), if_pos rfl, List.length_cons]; omega
            · have hne : (ch.headD ∅).card ≠ 2 * j + p := by omega
              simp only [hj, hne, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
          simp only [hp, decide_true, ↓reduceIte, List.length_cons, hih]
          rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_ite_eq' _ ((ch.headD ∅).card / 2),
              if_pos (Finset.mem_range.mpr hlt)]
          omega
        · have hrew : ∀ j ∈ Finset.range N,
              (if decide ((ch.headD ∅).card = 2 * j + p) then ch :: t.filter (fun c => decide ((c.headD ∅).card = 2 * j + p))
               else t.filter (fun c => decide ((c.headD ∅).card = 2 * j + p))).length =
              (t.filter (fun c => decide ((c.headD ∅).card = 2 * j + p))).length := by
            intro j _
            have hne : (ch.headD ∅).card ≠ 2 * j + p := by omega
            simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
          simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte, hih]
          exact (Finset.sum_congr rfl hrew).symm
    exact hgen (scd k) hN
  dsimp only
  let m := k / 2
  have hm1 : 1 ≤ m := by omega
  have hcm_eq : (k - 2) / 2 = m - 1 := by omega
  have hcm_le : Nat.choose (k - 1) (m - 1) ≤ Nat.choose (k - 1) m := choose_mid_le k hk
  by_cases hm_ev : m % 2 = 0
  · let t := m / 2
    have hE : ((scd k).filter (fun ch => decide ((ch.headD ∅).card % 2 = 0))).length = Nat.choose (k - 1) m := by
      have := hfilter_sum 0 (by omega) (t + 1) (fun ch hch hmod => by have := hbound ch hch; omega)
      simp only [add_zero] at this
      rw [this, hsum_even t (by omega), show 2 * t = m by omega]
    have hO : ((scd k).filter (fun ch => decide ((ch.headD ∅).card % 2 = 1))).length = Nat.choose (k - 1) (m - 1) := by
      have := hfilter_sum 1 (by omega) t (fun ch hch hmod => by have := hbound ch hch; omega)
      rw [this, show t = (t - 1) + 1 by omega, hsum_odd (t - 1) (by omega), show 2 * (t - 1) + 1 = m - 1 by omega]
    rw [hE, hO, hcm_eq, min_eq_right hcm_le]
  · let t := m / 2
    have hE : ((scd k).filter (fun ch => decide ((ch.headD ∅).card % 2 = 0))).length = Nat.choose (k - 1) (m - 1) := by
      have := hfilter_sum 0 (by omega) (t + 1) (fun ch hch hmod => by have := hbound ch hch; omega)
      simp only [add_zero] at this
      rw [this, hsum_even t (by omega), show 2 * t = m - 1 by omega]
    have hO : ((scd k).filter (fun ch => decide ((ch.headD ∅).card % 2 = 1))).length = Nat.choose (k - 1) m := by
      have := hfilter_sum 1 (by omega) (t + 1) (fun ch hch hmod => by have := hbound ch hch; omega)
      rw [this, hsum_odd t (by omega), show 2 * t + 1 = m by omega]
    rw [hE, hO, hcm_eq, min_eq_left hcm_le]

private def netOut {k : Nat} (B : List (Fin k × Finset (Fin k))) (T : Finset (Fin k)) : ℤ :=
  (B.countP (fun b => decide (b.2 = T)) : ℤ) - (B.countP (fun b => decide (b.2.erase b.1 = T)) : ℤ)

private lemma netOut_nil {k : Nat} (T : Finset (Fin k)) : netOut ([] : List (Fin k × Finset (Fin k))) T = 0 := by
  simp [netOut]

private lemma netOut_cons {k : Nat} (b : Fin k × Finset (Fin k)) (B : List (Fin k × Finset (Fin k))) (T : Finset (Fin k)) :
    netOut (b :: B) T = (if b.2 = T then (1 : ℤ) else 0) - (if b.2.erase b.1 = T then (1 : ℤ) else 0) + netOut B T := by
  simp only [netOut, List.countP_cons]
  by_cases h1 : b.2 = T <;> by_cases h2 : b.2.erase b.1 = T <;> simp [h1, h2] <;> ring

private lemma netOut_append {k : Nat} (B1 B2 : List (Fin k × Finset (Fin k))) (T : Finset (Fin k)) :
    netOut (B1 ++ B2) T = netOut B1 T + netOut B2 T := by
  simp only [netOut, List.countP_append, Nat.cast_add]; ring

private lemma netOut_replicate {k : Nat} (n : Nat) (b : Fin k × Finset (Fin k)) (T : Finset (Fin k)) :
    netOut (List.replicate n b) T = (n : ℤ) * ((if b.2 = T then (1 : ℤ) else 0) - (if b.2.erase b.1 = T then (1 : ℤ) else 0)) := by
  induction n with
  | zero => simp [netOut]
  | succ n ih =>
    rw [List.replicate_succ, netOut_cons, ih, Nat.cast_succ]; ring

private lemma netOut_count_fit {k : Nat} (B : List (Fin k × Finset (Fin k)))
    (hvalid : ∀ b ∈ B, b.1 ∈ b.2) (S : Finset (Fin k)) :
    (B.countP (fun b => decide (b.1 ∈ S ∧ S ⊆ b.2)) : ℤ) =
    ∑ T ∈ (Finset.univ : Finset (Finset (Fin k))).filter (S ⊆ ·), netOut B T := by
  induction B with
  | nil => simp [netOut_nil]
  | cons b rest ih =>
    rw [List.countP_cons, Nat.cast_add, ih (fun x hx => hvalid x (by simp [hx]))]
    have hstep : ∑ T ∈ (Finset.univ : Finset (Finset (Fin k))).filter (S ⊆ ·), netOut (b :: rest) T =
        (∑ T ∈ (Finset.univ : Finset (Finset (Fin k))).filter (S ⊆ ·),
          ((if b.2 = T then (1 : ℤ) else 0) - (if b.2.erase b.1 = T then (1 : ℤ) else 0))) +
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin k))).filter (S ⊆ ·), netOut rest T := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun T _ => netOut_cons b rest T)
    rw [hstep, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hb : b.1 ∈ b.2 := hvalid b (by simp)
    by_cases hSb : S ⊆ b.2
    · by_cases h1 : b.1 ∈ S
      · have hne : ¬ S ⊆ b.2.erase b.1 := fun h => (Finset.notMem_erase b.1 b.2) (h h1)
        simp [hSb, h1, hne]; ring
      · have hsub : S ⊆ b.2.erase b.1 := fun z hz => Finset.mem_erase.mpr ⟨fun h => h1 (h ▸ hz), hSb hz⟩
        simp [hSb, h1, hsub]
    · have hne : ¬ S ⊆ b.2.erase b.1 := fun h => hSb (h.trans (Finset.erase_subset _ _))
      simp [hSb, hne]

private lemma netOut_length {k : Nat} (B : List (Fin k × Finset (Fin k)))
    (hvalid : ∀ b ∈ B, b.1 ∈ b.2) :
    (B.length : ℤ) = ∑ T : Finset (Fin k), (T.card : ℤ) * netOut B T := by
  induction B with
  | nil => simp [netOut_nil]
  | cons b rest ih =>
    rw [List.length_cons, Nat.cast_succ, ih (fun x hx => hvalid x (by simp [hx]))]
    have hstep : ∑ T : Finset (Fin k), (T.card : ℤ) * netOut (b :: rest) T =
        (∑ T : Finset (Fin k), (T.card : ℤ) * ((if b.2 = T then (1 : ℤ) else 0) - (if b.2.erase b.1 = T then (1 : ℤ) else 0))) +
        ∑ T : Finset (Fin k), (T.card : ℤ) * netOut rest T := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun T _ => by rw [netOut_cons]; ring)
    rw [hstep]
    have hsingle : (∑ T : Finset (Fin k), (T.card : ℤ) *
        ((if b.2 = T then (1 : ℤ) else 0) - (if b.2.erase b.1 = T then (1 : ℤ) else 0))) = 1 := by
      have hrew : ∀ T : Finset (Fin k),
          (T.card : ℤ) * ((if b.2 = T then (1 : ℤ) else 0) - (if b.2.erase b.1 = T then (1 : ℤ) else 0)) =
          (if b.2 = T then (T.card : ℤ) else 0) - (if b.2.erase b.1 = T then (T.card : ℤ) else 0) := by
        intro T; split_ifs <;> ring
      rw [Finset.sum_congr rfl (fun T _ => hrew T), Finset.sum_sub_distrib,
          Finset.sum_ite_eq, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
      have hc := Finset.card_erase_add_one (hvalid b (by simp))
      omega
    rw [hsingle]; ring

private def pathAlong {k : Nat} (A : Finset (Fin k)) : List (Fin k) → List (Fin k × Finset (Fin k))
  | [] => []
  | x :: xs => (x, A) :: pathAlong (A.erase x) xs

private lemma pathAlong_valid {k : Nat} (A : Finset (Fin k)) (l : List (Fin k))
    (hnd : l.Nodup) (hsub : ∀ x ∈ l, x ∈ A) :
    ∀ b ∈ pathAlong A l, b.1 ∈ b.2 := by
  induction l generalizing A with
  | nil => intro b hb; simp [pathAlong] at hb
  | cons x xs ih =>
    intro b hb
    simp only [pathAlong, List.mem_cons] at hb
    rcases hb with rfl | hrest
    · exact hsub x (by simp)
    · rw [List.nodup_cons] at hnd
      exact ih (A.erase x) hnd.2 (fun y hy => Finset.mem_erase.mpr ⟨fun h => hnd.1 (h ▸ hy), hsub y (by simp [hy])⟩) b hrest

private lemma pathAlong_netOut {k : Nat} (A : Finset (Fin k)) (l : List (Fin k)) (T : Finset (Fin k)) :
    netOut (pathAlong A l) T =
    (if T = A then (1 : ℤ) else 0) - (if T = l.foldl Finset.erase A then (1 : ℤ) else 0) := by
  induction l generalizing A with
  | nil => simp only [pathAlong, netOut_nil, List.foldl_nil]; by_cases h : T = A <;> simp [h]
  | cons x xs ih =>
    simp only [pathAlong, List.foldl_cons]
    rw [netOut_cons, ih (A.erase x)]
    by_cases h1 : T = A <;> by_cases h2 : T = A.erase x <;>
      by_cases h3 : T = xs.foldl Finset.erase (A.erase x) <;>
      simp [h1, h2, h3, eq_comm]

private lemma foldl_erase_eq_sdiff {k : Nat} (A : Finset (Fin k)) (l : List (Fin k)) :
    l.foldl Finset.erase A = A \ l.toFinset := by
  induction l generalizing A with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.toFinset_cons]
    rw [ih (A.erase x)]
    ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
    tauto

private noncomputable def pathDown {k : Nat} (A B : Finset (Fin k)) : List (Fin k × Finset (Fin k)) :=
  pathAlong A (A \ B).toList

private lemma pathDown_valid {k : Nat} {A B : Finset (Fin k)} :
    ∀ b ∈ pathDown A B, b.1 ∈ b.2 := fun b hb =>
  pathAlong_valid A (A \ B).toList (Finset.nodup_toList _) (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).1) b hb

private lemma pathDown_netOut {k : Nat} {A B : Finset (Fin k)} (hBA : B ⊆ A) (T : Finset (Fin k)) :
    netOut (pathDown A B) T = (if T = A then (1 : ℤ) else 0) - (if T = B then (1 : ℤ) else 0) := by
  simp only [pathDown, pathAlong_netOut, foldl_erase_eq_sdiff, Finset.toList_toFinset]
  rw [Finset.sdiff_sdiff_eq_self hBA]

private noncomputable def stepEdge {k : Nat} (hk : 0 < k) (A B : Finset (Fin k)) : Fin k × Finset (Fin k) :=
  if h : (A \ B).Nonempty then (h.choose, A) else (⟨0, hk⟩, A)

private lemma stepEdge_spec {k : Nat} (hk : 0 < k) {A B : Finset (Fin k)} (hBA : B ⊆ A) (hcard : A.card = B.card + 1) :
    let e := stepEdge hk A B
    e.1 ∈ e.2 ∧ e.2 = A ∧ e.2.erase e.1 = B := by
  have hsd_card : (A \ B).card = 1 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hBA]; omega
  have hne : (A \ B).Nonempty := Finset.card_pos.mp (by omega)
  have hmem : hne.choose ∈ A \ B := hne.choose_spec
  have he : stepEdge hk A B = (hne.choose, A) := dif_pos hne
  rw [he]
  refine ⟨(Finset.mem_sdiff.mp hmem).1, rfl, ?_⟩
  have hsd_eq : A \ B = {hne.choose} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun y hy => by
    by_contra hne_y
    have h2 : ({hne.choose, y} : Finset (Fin k)) ⊆ A \ B := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl; exact hmem; exact hy
    have hc := Finset.card_le_card h2
    rw [Finset.card_pair (Ne.symm hne_y), hsd_card] at hc; omega⟩
  ext z
  simp only [Finset.mem_erase]
  constructor
  · rintro ⟨hzne, hzA⟩
    by_contra hzB
    have : z ∈ A \ B := Finset.mem_sdiff.mpr ⟨hzA, hzB⟩
    rw [hsd_eq, Finset.mem_singleton] at this
    exact hzne this
  · intro hzB
    exact ⟨fun hz => (Finset.mem_sdiff.mp hmem).2 (hz ▸ hzB), hBA hzB⟩

private noncomputable def walkDown {k : Nat} (hk : 0 < k) (Δ : ℤ) : List (Finset (Fin k)) → Nat → List (Fin k × Finset (Fin k))
  | [], _ => []
  | [A], flow => (List.replicate flow (pathDown A ∅)).flatten
  | A :: B :: rest, flow =>
      let nextFlow : Nat := Int.toNat ((flow : ℤ) + (-1 : ℤ) ^ (k - B.card) * Δ)
      List.replicate flow (stepEdge hk A B) ++ walkDown hk Δ (B :: rest) nextFlow

private lemma walkDown_spec {k : Nat} (hk : 0 < k) (Δ : ℤ) :
    ∀ (L : List (Finset (Fin k))) (flow : Nat),
      L ≠ [] →
      (∀ i (hi : i + 1 < L.length), L[i + 1] ⊆ L[i] ∧ (L[i]).card = (L[i + 1]).card + 1) →
      (∀ (h2 : L.length ≥ 2), 0 ≤ (flow : ℤ) + (-1 : ℤ) ^ (k - (L[1]'(by omega)).card) * Δ) →
      (∀ b ∈ walkDown hk Δ L flow, b.1 ∈ b.2) ∧
      ∀ T : Finset (Fin k), T ≠ ∅ →
        netOut (walkDown hk Δ L flow) T =
        (if T = L.headD ∅ then (flow : ℤ) else 0) +
        if T ∈ L.tail then (-1 : ℤ) ^ (k - T.card) * Δ else 0 := by
  intro L
  induction L with
  | nil => intro _ hne; exact absurd rfl hne
  | cons A rest ih =>
    cases rest with
    | nil =>
      intro flow _ _ _
      constructor
      · intro b hb
        simp only [walkDown, List.mem_flatten] at hb
        obtain ⟨l, hl, hbl⟩ := hb
        rw [List.mem_replicate] at hl
        rw [hl.2] at hbl
        exact pathDown_valid b hbl
      · intro T hTne
        simp only [walkDown, List.headD, List.tail_cons, List.not_mem_nil, ↓reduceIte, add_zero]
        have hrep : ∀ n : Nat, netOut (List.replicate n (pathDown A ∅)).flatten T =
            (n : ℤ) * netOut (pathDown A ∅) T := by
          intro n; induction n with
          | zero => simp [netOut_nil]
          | succ n ihn =>
            rw [List.replicate_succ, List.flatten_cons, netOut_append, ihn, Nat.cast_succ]; ring
        rw [hrep, pathDown_netOut (Finset.empty_subset A), if_neg hTne]
        by_cases hTA : T = A <;> simp [hTA]
    | cons B tail =>
      intro flow _ hstep hinv
      have hBA : B ⊆ A := (hstep 0 (by simp)).1
      have hcardAB : A.card = B.card + 1 := (hstep 0 (by simp)).2
      have hB_lt : B.card < k := by
        have hA_le : A.card ≤ k := by have := Finset.card_le_univ A; simpa using this
        omega
      have hstep_tail : ∀ i (hi : i + 1 < (B :: tail).length),
          (B :: tail)[i + 1] ⊆ (B :: tail)[i] ∧ ((B :: tail)[i]).card = ((B :: tail)[i + 1]).card + 1 :=
        fun i hi => hstep (i + 1) (by simp at hi ⊢; omega)
      have hflow'_nonneg : 0 ≤ (flow : ℤ) + (-1 : ℤ) ^ (k - B.card) * Δ := hinv (by simp)
      let flow' : Nat := Int.toNat ((flow : ℤ) + (-1 : ℤ) ^ (k - B.card) * Δ)
      have hflow'_cast : (flow' : ℤ) = (flow : ℤ) + (-1 : ℤ) ^ (k - B.card) * Δ :=
        Int.toNat_of_nonneg hflow'_nonneg
      have hinv_tail : ∀ (h2 : (B :: tail).length ≥ 2),
          0 ≤ (flow' : ℤ) + (-1 : ℤ) ^ (k - ((B :: tail)[1]'(by omega)).card) * Δ := by
        intro hlen2
        have hcardBC : B.card = ((B :: tail)[1]'(by omega)).card + 1 := (hstep_tail 0 hlen2).2
        have hsign : (-1 : ℤ) ^ (k - ((B :: tail)[1]'(by omega)).card) = -((-1 : ℤ) ^ (k - B.card)) := by
          rw [show k - ((B :: tail)[1]'(by omega)).card = (k - B.card) + 1 by omega, pow_succ]; ring
        have hmul_sign : (-1 : ℤ) ^ (k - ((B :: tail)[1]'(by omega)).card) * Δ = -((-1 : ℤ) ^ (k - B.card) * Δ) := by rw [hsign]; ring
        have hfl0 : (0 : ℤ) ≤ (flow : ℤ) := Nat.cast_nonneg flow
        have hcancel : (flow : ℤ) + (-1 : ℤ) ^ (k - B.card) * Δ + -((-1 : ℤ) ^ (k - B.card) * Δ) = (flow : ℤ) := by ring
        rw [hflow'_cast, hmul_sign, hcancel]; exact hfl0
      have ⟨hih_val, hih_net⟩ := ih flow' (List.cons_ne_nil B tail) hstep_tail hinv_tail
      have hse := stepEdge_spec hk hBA hcardAB
      have hcard_dec : ∀ (M : List (Finset (Fin k))),
          (∀ i (hi : i + 1 < M.length), M[i + 1] ⊆ M[i] ∧ (M[i]).card = (M[i + 1]).card + 1) →
          ∀ y ∈ M.tail, y.card < (M.headD ∅).card := by
        intro M hM
        cases M with
        | nil => intro y hy; simp at hy
        | cons h t =>
          intro y hy
          simp only [List.tail_cons] at hy
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
          have hdec : ∀ j (hj : j < (h :: t).length), ((h :: t)[j]).card + j = h.card := by
            intro j; induction j with
            | zero => intro _; simp
            | succ m ihm =>
              intro hm
              have h1 := (hM m hm).2
              have h2 := ihm (by omega)
              omega
          have h1 := hdec (i + 1) (by simp at hi ⊢; omega)
          have h2 : (h :: t)[i + 1]'(by simp at hi ⊢; omega) = t[i]'hi := rfl
          rw [h2] at h1; simp only [List.headD]; omega
      have hA_notin : A ∉ B :: tail := fun h => by
        have := hcard_dec (A :: B :: tail) hstep A h
        simp [List.headD] at this
      have hB_notin : B ∉ tail := fun h => by
        have := hcard_dec (B :: tail) hstep_tail B h
        simp [List.headD] at this
      constructor
      · intro b hb
        simp only [walkDown, List.mem_append] at hb
        rcases hb with h1 | h2
        · rw [List.mem_replicate] at h1; rw [h1.2]; exact hse.1
        · exact hih_val b h2
      · intro T hTne
        simp only [walkDown, List.headD, List.tail_cons]
        rw [netOut_append, netOut_replicate, hse.2.2, hse.2.1]
        change _ + netOut (walkDown hk Δ (B :: tail) flow') T = _
        rw [hih_net T hTne]
        simp only [List.headD, List.tail_cons, List.mem_cons]
        by_cases hTA : T = A
        · subst T
          have hAB : A ≠ B := fun h => hA_notin (by simp [h])
          have hAtail : A ∉ tail := fun h => hA_notin (by simp [h])
          simp only [↓reduceIte, hAB, hAB.symm, hAtail, or_self]
          ring
        · by_cases hTB : T = B
          · subst T
            have hAB : A ≠ B := fun h => hTA h.symm
            simp only [hTA, hAB, ↓reduceIte, hB_notin, or_false]
            rw [hflow'_cast]; ring
          · have hAT : A ≠ T := fun h => hTA h.symm
            have hBT : B ≠ T := fun h => hTB h.symm
            simp only [hTA, hTB, hAT, hBT, ↓reduceIte, false_or]
            ring

private lemma build_p_boxes (k r : Nat) (hk : 2 ≤ k) (hr : Nat.choose (k - 1) ((k - 2) / 2) ≤ r) :
    ∃ (boxes : List (Fin k × Finset (Fin k))) (Δ : ℤ),
      (Δ = 1 ∨ Δ = -1) ∧
      (∀ b ∈ boxes, b.1 ∈ b.2) ∧
      boxes.length = k * r ∧
      ∀ S : Finset (Fin k), S.Nonempty →
        (boxes.countP (fun b => decide (b.1 ∈ S ∧ S ⊆ b.2)) : ℤ) =
        if S = Finset.univ then (r : ℤ) + Δ else (r : ℤ) := by
  have hkpos : 0 < k := by omega
  let E := ((scd k).filter (fun ch => decide ((ch.headD ∅).card % 2 = 0))).length
  let O := ((scd k).filter (fun ch => decide ((ch.headD ∅).card % 2 = 1))).length
  have hmin : min E O = Nat.choose (k - 1) ((k - 2) / 2) := scd_parity_min k hk
  let r_min := min E O
  have hr_ge : r_min ≤ r := by omega
  let Δ : ℤ := if O ≤ E then 1 else -1
  have hΔ : Δ = 1 ∨ Δ = -1 := by dsimp only [Δ]; split_ifs <;> simp
  let mkChainBoxes (ch : List (Finset (Fin k))) : List (Fin k × Finset (Fin k)) :=
    let a := (ch.headD ∅).card
    if a = 0 then
      let flow0 := (if Δ = 1 then 1 else 0) + (r - r_min)
      walkDown hkpos Δ ch.reverse flow0
    else
      let topSign : ℤ := (-1 : ℤ) ^ a * Δ
      let xtop : Nat := if topSign = -1 then 1 else 0
      let flow0 : Nat := Int.toNat ((xtop : ℤ) + topSign)
      (List.replicate xtop (pathDown Finset.univ (ch.getLastD ∅))).flatten ++ walkDown hkpos Δ ch.reverse flow0
  let boxes : List (Fin k × Finset (Fin k)) := (scd k).flatMap mkChainBoxes
  have hchain_spec : ∀ ch ∈ scd k,
      (∀ b ∈ mkChainBoxes ch, b.1 ∈ b.2) ∧
      ∀ T : Finset (Fin k), T ≠ ∅ →
        netOut (mkChainBoxes ch) T =
        (if T = Finset.univ then
          if (ch.headD ∅).card = 0 then ((if Δ = 1 then (1 : ℤ) else 0) + ((r - r_min : Nat) : ℤ))
          else if (-1 : ℤ) ^ (ch.headD ∅).card * Δ = -1 then (1 : ℤ) else 0
        else 0) +
        (if T ∈ ch ∧ T ≠ Finset.univ then (-1 : ℤ) ^ (k - T.card) * Δ else 0) := by
    intro ch hch
    have hsc := scd_isSymChain k ch hch
    have ⟨hc_ne, hc_step, hc_sum, hc_len, hc_2a⟩ := hsc
    have hrev_ne : ch.reverse ≠ [] := by simp [hc_ne]
    have hrev_len : ch.reverse.length = ch.length := List.length_reverse
    have hrev_step : ∀ i (hi : i + 1 < ch.reverse.length),
        ch.reverse[i + 1] ⊆ ch.reverse[i] ∧ (ch.reverse[i]).card = (ch.reverse[i + 1]).card + 1 := by
      intro i hi
      rw [List.getElem_reverse, List.getElem_reverse]
      have hidx : ch.length - 1 - (i + 1) + 1 = ch.length - 1 - i := by omega
      have hst := hc_step (ch.length - 1 - (i + 1)) (by omega)
      simpa [hidx] using hst
    have hrev_head : ch.reverse.headD ∅ = ch.getLastD ∅ := by
      rw [headD_eq_getElem _ hrev_ne, getLastD_eq_getElem _ hc_ne, List.getElem_reverse]
      congr 1
    have hrev_tail_mem : ∀ T : Finset (Fin k), T ∈ ch.reverse.tail ↔ T ∈ ch ∧ T ≠ ch.getLastD ∅ := by
      intro T
      have hcard_idx := isSymChain_card_idx hsc
      have hnodup : ch.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        have hc : (ch[i]'hi).card = (ch[j]'hj).card := congrArg Finset.card heq
        rw [hcard_idx i hi, hcard_idx j hj] at hc
        exact Fin.ext (by dsimp only; omega)
      have hrev_nd : ch.reverse.Nodup := List.nodup_reverse.mpr hnodup
      cases hrv : ch.reverse with
      | nil => exact absurd hrv hrev_ne
      | cons hd tl =>
        rw [hrv] at hrev_head hrev_nd
        simp only [List.headD] at hrev_head
        rw [List.nodup_cons] at hrev_nd
        simp only [List.tail_cons]
        have hmem_rev : T ∈ ch ↔ T = hd ∨ T ∈ tl := by
          rw [← List.mem_reverse, hrv, List.mem_cons]
        rw [hmem_rev, ← hrev_head]
        constructor
        · intro htl; exact ⟨Or.inr htl, fun h => hrev_nd.1 (h ▸ htl)⟩
        · rintro ⟨rfl | htl, hne⟩; exact absurd rfl hne; exact htl
    by_cases ha0 : (ch.headD ∅).card = 0
    · have hlast_univ : ch.getLastD ∅ = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [show (ch.getLastD ∅).card = k by omega, Fintype.card_fin]
      have hinv : ∀ (h2 : ch.reverse.length ≥ 2),
          0 ≤ (((if Δ = 1 then 1 else 0) + (r - r_min) : Nat) : ℤ) +
              (-1 : ℤ) ^ (k - (ch.reverse[1]'(by omega)).card) * Δ := by
        intro hlen2
        have hc1 : (ch.reverse[1]'(by omega)).card = k - 1 := by
          have := (hrev_step 0 hlen2).2
          have h0 : (ch.reverse[0]'(by omega)).card = k := by
            rw [← headD_eq_getElem _ hrev_ne ∅, hrev_head, hlast_univ]; simp
          have hst0 : (ch.reverse[0]'(by omega)).card = (ch.reverse[1]'(by omega)).card + 1 := (hrev_step 0 hlen2).2
          omega
        rw [hc1, show k - (k - 1) = 1 by omega, pow_one]
        rcases hΔ with h1 | h1 <;> simp [h1] <;> omega
      have ⟨hval, hnet⟩ := walkDown_spec hkpos Δ ch.reverse ((if Δ = 1 then 1 else 0) + (r - r_min)) hrev_ne hrev_step hinv
      simp only [mkChainBoxes, ha0, ↓reduceIte]
      refine ⟨hval, fun T hTne => ?_⟩
      rw [hnet T hTne, hrev_head, hlast_univ]
      have htail := hrev_tail_mem T
      rw [hlast_univ] at htail
      simp only [htail]
      split_ifs <;> push_cast <;> ring
    · have ha_pos : 1 ≤ (ch.headD ∅).card := by omega
      have hlast_ne_univ : ch.getLastD ∅ ≠ Finset.univ := by
        intro h; have hc := congrArg Finset.card h; simp only [Finset.card_univ, Fintype.card_fin] at hc; omega
      have huniv_notin : Finset.univ ∉ ch := by
        intro hu
        obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hu
        have hc := isSymChain_card_idx hsc i hi
        rw [heq] at hc; simp only [Finset.card_univ, Fintype.card_fin] at hc; omega
      let topSign : ℤ := (-1 : ℤ) ^ (ch.headD ∅).card * Δ
      have hts : topSign = 1 ∨ topSign = -1 := by
        have hp : (-1 : ℤ) ^ (ch.headD ∅).card = 1 ∨ (-1 : ℤ) ^ (ch.headD ∅).card = -1 :=
          neg_one_pow_eq_or (R := ℤ) (ch.headD ∅).card
        rcases hp with h1 | h1 <;> rcases hΔ with h2 | h2 <;> simp only [topSign, h1, h2] <;> norm_num
      let xtop : Nat := if topSign = -1 then 1 else 0
      have hxtop_add : (xtop : ℤ) + topSign = if topSign = -1 then 0 else 1 := by
        rcases hts with h1 | h1 <;> simp [xtop, h1]
      let flow0 : Nat := Int.toNat ((xtop : ℤ) + topSign)
      have hflow0_cast : (flow0 : ℤ) = (xtop : ℤ) + topSign := by
        dsimp only [flow0]; rw [hxtop_add]; split_ifs <;> rfl
      have hinv : ∀ (h2 : ch.reverse.length ≥ 2),
          0 ≤ (flow0 : ℤ) + (-1 : ℤ) ^ (k - (ch.reverse[1]'(by omega)).card) * Δ := by
        intro hlen2
        have hc0 : (ch.reverse[0]'(by omega)).card = k - (ch.headD ∅).card := by
          rw [← headD_eq_getElem _ hrev_ne ∅, hrev_head]; omega
        have hc1 : (ch.reverse[1]'(by omega)).card = k - (ch.headD ∅).card - 1 := by
          have hst0 : (ch.reverse[0]'(by omega)).card = (ch.reverse[1]'(by omega)).card + 1 := (hrev_step 0 hlen2).2; omega
        have hsign : (-1 : ℤ) ^ (k - (ch.reverse[1]'(by omega)).card) * Δ = -topSign := by
          have hexp : k - (ch.reverse[1]'(by omega)).card = (ch.headD ∅).card + 1 := by omega
          rw [hexp, pow_succ]; dsimp only [topSign]; ring
        rw [hflow0_cast, hsign]; omega
      have ⟨hval, hnet⟩ := walkDown_spec hkpos Δ ch.reverse flow0 hrev_ne hrev_step hinv
      simp only [mkChainBoxes, ha0, ↓reduceIte]
      constructor
      · intro b hb
        rw [List.mem_append] at hb
        rcases hb with h1 | h2
        · rw [List.mem_flatten] at h1
          obtain ⟨l, hl, hbl⟩ := h1
          rw [List.mem_replicate] at hl; rw [hl.2] at hbl
          exact pathDown_valid b hbl
        · exact hval b h2
      · intro T hTne
        rw [netOut_append, hnet T hTne, hrev_head]
        have hrep : ∀ n : Nat, netOut (List.replicate n (pathDown Finset.univ (ch.getLastD ∅))).flatten T =
            (n : ℤ) * netOut (pathDown Finset.univ (ch.getLastD ∅)) T := by
          intro n; induction n with
          | zero => simp [netOut_nil]
          | succ n ihn =>
            rw [List.replicate_succ, List.flatten_cons, netOut_append, ihn, Nat.cast_succ]; ring
        rw [hrep, pathDown_netOut (Finset.subset_univ _)]
        have htail := hrev_tail_mem T
        simp only [htail]
        have hlast_mem : ch.getLastD ∅ ∈ ch := by
          rw [getLastD_eq_getElem _ hc_ne]; exact List.getElem_mem _
        have hlast_sign : (-1 : ℤ) ^ (k - (ch.getLastD ∅).card) * Δ = topSign := by
          have : k - (ch.getLastD ∅).card = (ch.headD ∅).card := by omega
          rw [this]
        by_cases hTu : T = Finset.univ
        · subst hTu
          simp only [↓reduceIte, hlast_ne_univ.symm, huniv_notin, false_and, not_true_eq_false, and_false]
          change (xtop : ℤ) * (1 - 0) + (0 + 0) = _
          dsimp only [xtop, topSign]; split_ifs <;> ring
        · by_cases hTl : T = ch.getLastD ∅
          · subst hTl
            simp only [hTu, ↓reduceIte, ne_eq, not_true_eq_false, and_false, hlast_mem, not_false_eq_true, and_self, zero_add]
            rw [hlast_sign]
            change (xtop : ℤ) * (0 - 1) + ((flow0 : ℤ) + 0) = topSign
            rw [hflow0_cast]; ring
          · have hmem_iff : (T ∈ ch ∧ T ≠ ch.getLastD ∅) ↔ (T ∈ ch ∧ T ≠ Finset.univ) :=
              ⟨fun ⟨hm, _⟩ => ⟨hm, hTu⟩, fun ⟨hm, _⟩ => ⟨hm, hTl⟩⟩
            simp only [hTu, hTl, ↓reduceIte, hmem_iff]
            ring
  have hnet_flatMap : ∀ (L : List (List (Finset (Fin k)))) (T : Finset (Fin k)),
      netOut (L.flatMap mkChainBoxes) T = (L.map (fun ch => netOut (mkChainBoxes ch) T)).sum := by
    intro L T
    induction L with
    | nil => simp [netOut_nil]
    | cons ch rest ih => simp [List.flatMap_cons, netOut_append, ih]
  have hnet_total : ∀ T : Finset (Fin k), T ≠ ∅ →
      netOut boxes T = (if T = Finset.univ then (r : ℤ) + Δ else (-1 : ℤ) ^ (k - T.card) * Δ) := by
    intro T hTne
    dsimp only [boxes]
    rw [hnet_flatMap]
    have hmap_eq : ((scd k).map (fun ch => netOut (mkChainBoxes ch) T)).sum =
        ((scd k).map (fun ch =>
          if T = Finset.univ then
            if (ch.headD ∅).card = 0 then ((if Δ = 1 then (1 : ℤ) else 0) + ((r - r_min : Nat) : ℤ))
            else if (-1 : ℤ) ^ (ch.headD ∅).card * Δ = -1 then (1 : ℤ) else 0
          else 0)).sum +
        ((scd k).map (fun ch =>
          if T ∈ ch ∧ T ≠ Finset.univ then (-1 : ℤ) ^ (k - T.card) * Δ else 0)).sum := by
      have haux : ∀ L : List (List (Finset (Fin k))), (∀ ch ∈ L, ch ∈ scd k) →
          (L.map (fun ch => netOut (mkChainBoxes ch) T)).sum =
          (L.map (fun ch =>
            if T = Finset.univ then
              if (ch.headD ∅).card = 0 then ((if Δ = 1 then (1 : ℤ) else 0) + ((r - r_min : Nat) : ℤ))
              else if (-1 : ℤ) ^ (ch.headD ∅).card * Δ = -1 then (1 : ℤ) else 0
            else 0)).sum +
          (L.map (fun ch =>
            if T ∈ ch ∧ T ≠ Finset.univ then (-1 : ℤ) ^ (k - T.card) * Δ else 0)).sum := by
        intro L hL
        induction L with
        | nil => simp
        | cons ch rest ihr =>
          simp only [List.map_cons, List.sum_cons, (hchain_spec ch (hL ch (by simp))).2 T hTne,
            ihr (fun c hc => hL c (by simp [hc]))]
          ring
      exact haux (scd k) (fun _ h => h)
    rw [hmap_eq]
    by_cases hTu : T = Finset.univ
    · subst hTu
      have h2 : ((scd k).map (fun ch => if (Finset.univ : Finset (Fin k)) ∈ ch ∧ (Finset.univ : Finset (Fin k)) ≠ Finset.univ then (-1 : ℤ) ^ (k - (Finset.univ : Finset (Fin k)).card) * Δ else 0)).sum = 0 := by
        simp
      rw [h2, add_zero]
      have hsum_const : ∀ (p : List (Finset (Fin k)) → Bool) (c : ℤ),
          ((scd k).map (fun ch => if p ch then c else 0)).sum =
          (((scd k).filter p).length : ℤ) * c := by
        intro p c
        induction scd k with
        | nil => simp
        | cons ch rest ihr =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons, ihr]
          cases p ch <;> simp <;> ring
      have h0_eq : ((scd k).filter (fun ch => decide ((ch.headD ∅).card = 0))).length = 1 := scd_eq_count_zero k
      by_cases hOE : O ≤ E
      · have hΔ1 : Δ = 1 := if_pos hOE
        have hrmin_eq : r_min = O := min_eq_right hOE
        have hrew : ∀ ch ∈ scd k,
            (if (ch.headD ∅).card = 0 then ((if Δ = 1 then (1 : ℤ) else 0) + ((r - r_min : Nat) : ℤ))
             else if (-1 : ℤ) ^ (ch.headD ∅).card * Δ = -1 then (1 : ℤ) else 0) =
            (if decide ((ch.headD ∅).card = 0) then (1 + ((r - r_min : Nat) : ℤ)) else 0) +
            (if decide ((ch.headD ∅).card % 2 = 1) then (1 : ℤ) else 0) := by
          intro ch _
          rw [hΔ1, if_pos rfl, mul_one]
          by_cases ha0 : (ch.headD ∅).card = 0
          · rw [if_pos ha0, if_pos (decide_eq_true ha0), if_neg (by simp only [decide_eq_true_eq, ha0]; decide)]; ring
          · by_cases hodd : (ch.headD ∅).card % 2 = 1
            · have hp : (-1 : ℤ) ^ (ch.headD ∅).card = -1 := by
                rw [show (ch.headD ∅).card = 2 * ((ch.headD ∅).card / 2) + 1 by omega, pow_succ, pow_mul]; simp
              rw [if_neg ha0, hp, if_pos rfl, if_neg (by simp only [decide_eq_true_eq]; exact ha0), if_pos (decide_eq_true hodd)]; ring
            · have hp : (-1 : ℤ) ^ (ch.headD ∅).card = 1 := by
                rw [show (ch.headD ∅).card = 2 * ((ch.headD ∅).card / 2) by omega, pow_mul]; simp
              rw [if_neg ha0, hp, if_neg (by norm_num), if_neg (by simp only [decide_eq_true_eq]; exact ha0), if_neg (by simp only [decide_eq_true_eq]; exact hodd)]; ring
        have hsplit : ((scd k).map (fun ch =>
            if Finset.univ = (Finset.univ : Finset (Fin k)) then
              if (ch.headD ∅).card = 0 then ((if Δ = 1 then (1 : ℤ) else 0) + ((r - r_min : Nat) : ℤ))
              else if (-1 : ℤ) ^ (ch.headD ∅).card * Δ = -1 then (1 : ℤ) else 0
            else 0)).sum =
            ((scd k).map (fun ch => if decide ((ch.headD ∅).card = 0) then (1 + ((r - r_min : Nat) : ℤ)) else 0)).sum +
            ((scd k).map (fun ch => if decide ((ch.headD ∅).card % 2 = 1) then (1 : ℤ) else 0)).sum := by
          have haux : ∀ L : List (List (Finset (Fin k))), (∀ ch ∈ L, ch ∈ scd k) →
              (L.map (fun ch =>
                if (ch.headD ∅).card = 0 then ((if Δ = 1 then (1 : ℤ) else 0) + ((r - r_min : Nat) : ℤ))
                else if (-1 : ℤ) ^ (ch.headD ∅).card * Δ = -1 then (1 : ℤ) else 0)).sum =
              (L.map (fun ch => if decide ((ch.headD ∅).card = 0) then (1 + ((r - r_min : Nat) : ℤ)) else 0)).sum +
              (L.map (fun ch => if decide ((ch.headD ∅).card % 2 = 1) then (1 : ℤ) else 0)).sum := by
            intro L hL; induction L with
            | nil => simp
            | cons ch rest ihr =>
              simp only [List.map_cons, List.sum_cons, hrew ch (hL ch (by simp)), ihr (fun c hc => hL c (by simp [hc]))]
              ring
          simpa using haux (scd k) (fun _ h => h)
        rw [hsplit, hsum_const, hsum_const, h0_eq, if_pos rfl]
        change ((1 : Nat) : ℤ) * (1 + ((r - r_min : Nat) : ℤ)) + (O : ℤ) * 1 = (r : ℤ) + Δ
        rw [hΔ1]; omega
      · have hΔm1 : Δ = -1 := if_neg hOE
        have hrmin_eq : r_min = E := min_eq_left (by omega)
        have hrew : ∀ ch ∈ scd k,
            (if (ch.headD ∅).card = 0 then ((if Δ = 1 then (1 : ℤ) else 0) + ((r - r_min : Nat) : ℤ))
             else if (-1 : ℤ) ^ (ch.headD ∅).card * Δ = -1 then (1 : ℤ) else 0) =
            (if decide ((ch.headD ∅).card = 0) then (((r - r_min : Nat) : ℤ) - 1) else 0) +
            (if decide ((ch.headD ∅).card % 2 = 0) then (1 : ℤ) else 0) := by
          intro ch _
          rw [hΔm1]
          by_cases ha0 : (ch.headD ∅).card = 0
          · rw [if_pos ha0, if_neg (by norm_num), if_pos (decide_eq_true ha0), if_pos (by simp only [decide_eq_true_eq, ha0])]; ring
          · by_cases hev : (ch.headD ∅).card % 2 = 0
            · have hp : (-1 : ℤ) ^ (ch.headD ∅).card = 1 := by
                rw [show (ch.headD ∅).card = 2 * ((ch.headD ∅).card / 2) by omega, pow_mul]; simp
              rw [if_neg ha0, hp, one_mul, if_pos rfl, if_neg (by simp only [decide_eq_true_eq]; exact ha0), if_pos (decide_eq_true hev)]; ring
            · have hp : (-1 : ℤ) ^ (ch.headD ∅).card = -1 := by
                rw [show (ch.headD ∅).card = 2 * ((ch.headD ∅).card / 2) + 1 by omega, pow_succ, pow_mul]; simp
              rw [if_neg ha0, hp, if_neg (by norm_num), if_neg (by simp only [decide_eq_true_eq]; exact ha0), if_neg (by simp only [decide_eq_true_eq]; exact hev)]; ring
        have hsplit : ((scd k).map (fun ch =>
            if Finset.univ = (Finset.univ : Finset (Fin k)) then
              if (ch.headD ∅).card = 0 then ((if Δ = 1 then (1 : ℤ) else 0) + ((r - r_min : Nat) : ℤ))
              else if (-1 : ℤ) ^ (ch.headD ∅).card * Δ = -1 then (1 : ℤ) else 0
            else 0)).sum =
            ((scd k).map (fun ch => if decide ((ch.headD ∅).card = 0) then (((r - r_min : Nat) : ℤ) - 1) else 0)).sum +
            ((scd k).map (fun ch => if decide ((ch.headD ∅).card % 2 = 0) then (1 : ℤ) else 0)).sum := by
          have haux : ∀ L : List (List (Finset (Fin k))), (∀ ch ∈ L, ch ∈ scd k) →
              (L.map (fun ch =>
                if (ch.headD ∅).card = 0 then ((if Δ = 1 then (1 : ℤ) else 0) + ((r - r_min : Nat) : ℤ))
                else if (-1 : ℤ) ^ (ch.headD ∅).card * Δ = -1 then (1 : ℤ) else 0)).sum =
              (L.map (fun ch => if decide ((ch.headD ∅).card = 0) then (((r - r_min : Nat) : ℤ) - 1) else 0)).sum +
              (L.map (fun ch => if decide ((ch.headD ∅).card % 2 = 0) then (1 : ℤ) else 0)).sum := by
            intro L hL; induction L with
            | nil => simp
            | cons ch rest ihr =>
              simp only [List.map_cons, List.sum_cons, hrew ch (hL ch (by simp)), ihr (fun c hc => hL c (by simp [hc]))]
              ring
          simpa using haux (scd k) (fun _ h => h)
        rw [hsplit, hsum_const, hsum_const, h0_eq, if_pos rfl]
        change ((1 : Nat) : ℤ) * (((r - r_min : Nat) : ℤ) - 1) + (E : ℤ) * 1 = (r : ℤ) + Δ
        rw [hΔm1]; omega
    · simp only [hTu, ↓reduceIte, not_false_eq_true, and_true, List.map_const', List.sum_replicate,
        nsmul_zero, zero_add]
      have hcnt1 : ((scd k).filter (fun ch => decide (T ∈ ch))).length = 1 := by
        have hfl := scd_flatten_countP_eq k T
        rw [list_countP_flatten] at hfl
        have hch1 : ∀ ch ∈ scd k, ch.countP (fun S => decide (S = T)) = if T ∈ ch then 1 else 0 := by
          intro ch hch
          have hcard_idx := isSymChain_card_idx (scd_isSymChain k ch hch)
          have hnd : ch.Nodup := by
            rw [List.nodup_iff_injective_getElem]
            intro ⟨i, hi⟩ ⟨j, hj⟩ heq
            have hc : (ch[i]'hi).card = (ch[j]'hj).card := congrArg Finset.card heq
            rw [hcard_idx i hi, hcard_idx j hj] at hc
            exact Fin.ext (by dsimp only; omega)
          clear hcard_idx hch
          induction ch with
          | nil => simp
          | cons a t iht =>
            rw [List.nodup_cons] at hnd
            simp only [List.countP_cons, List.mem_cons]
            by_cases ha : a = T
            · subst ha
              rw [iht hnd.2, if_neg hnd.1]; simp
            · rw [iht hnd.2]
              have : ¬ (T = a) := fun h => ha h.symm
              simp [ha, this]
        have haux : ∀ L : List (List (Finset (Fin k))), (∀ ch ∈ L, ch ∈ scd k) →
            (L.map (fun ch => ch.countP (fun S => decide (S = T)))).sum =
            (L.filter (fun ch => decide (T ∈ ch))).length := by
          intro L hL; induction L with
          | nil => simp
          | cons ch rest ihr =>
            simp only [List.map_cons, List.sum_cons, List.filter_cons, hch1 ch (hL ch (by simp)),
              ihr (fun c hc => hL c (by simp [hc]))]
            by_cases h : T ∈ ch
            · simp only [h, decide_true, ↓reduceIte, List.length_cons]; omega
            · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
        rw [← haux (scd k) (fun _ h => h), hfl]
      have hsum_c : ((scd k).map (fun ch => if T ∈ ch then (-1 : ℤ) ^ (k - T.card) * Δ else 0)).sum =
          (((scd k).filter (fun ch => decide (T ∈ ch))).length : ℤ) * ((-1 : ℤ) ^ (k - T.card) * Δ) := by
        induction scd k with
        | nil => simp
        | cons ch rest ihr =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons, ihr]
          by_cases h : T ∈ ch <;> simp [h] <;> ring
      have hmap_rew : (scd k).map (fun ch => if T ∈ ch ∧ T ≠ Finset.univ then (-1 : ℤ) ^ (k - T.card) * Δ else 0) =
          (scd k).map (fun ch => if T ∈ ch then (-1 : ℤ) ^ (k - T.card) * Δ else 0) :=
        List.map_congr_left (fun ch _ => by simp only [hTu, ne_eq, not_false_eq_true, and_true])
      rw [hmap_rew, hsum_c, hcnt1]; ring
  have hboxes_valid : ∀ b ∈ boxes, b.1 ∈ b.2 := by
    intro b hb
    simp only [boxes, List.mem_flatMap] at hb
    obtain ⟨ch, hch, hbm⟩ := hb
    exact (hchain_spec ch hch).1 b hbm
  refine ⟨boxes, Δ, hΔ, hboxes_valid, ?_, ?_⟩
  · have hlen_z : (boxes.length : ℤ) = (k * r : ℤ) := by
      rw [netOut_length boxes hboxes_valid]
      have hrew : ∀ T : Finset (Fin k),
          (T.card : ℤ) * netOut boxes T =
          (if T = Finset.univ then (k : ℤ) * (r : ℤ) else 0) +
          (T.card : ℤ) * ((-1 : ℤ) ^ (k - T.card) * Δ) := by
        intro T
        by_cases hTe : T = ∅
        · subst hTe; have hne : (∅ : Finset (Fin k)) ≠ Finset.univ := by
            intro h; have := congrArg Finset.card h; simp at this; omega
          simp [hne]
        · rw [hnet_total T hTe]
          by_cases hTu : T = Finset.univ
          · subst hTu; simp; ring
          · simp [hTu]
      rw [Finset.sum_congr rfl (fun T _ => hrew T), Finset.sum_add_distrib,
          Finset.sum_ite_eq' _ Finset.univ, if_pos (Finset.mem_univ _)]
      have hmul : ∑ T : Finset (Fin k), (T.card : ℤ) * ((-1 : ℤ) ^ (k - T.card) * Δ) =
          (∑ T : Finset (Fin k), (T.card : ℤ) * (-1 : ℤ) ^ (k - T.card)) * Δ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun T _ => by ring)
      rw [hmul, sum_card_alt_powerset hk, zero_mul, add_zero]
    exact Int.ofNat.inj (by simpa using hlen_z)
  · intro S hSne
    rw [netOut_count_fit boxes hboxes_valid S]
    have hrew : ∀ T ∈ (Finset.univ : Finset (Finset (Fin k))).filter (S ⊆ ·),
        netOut boxes T = (if T = Finset.univ then (r : ℤ) else 0) + (-1 : ℤ) ^ (k - T.card) * Δ := by
      intro T hT
      have hST : S ⊆ T := (Finset.mem_filter.mp hT).2
      have hTne : T ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (hSne.mono hST)
      rw [hnet_total T hTne]
      by_cases hTu : T = Finset.univ
      · subst hTu; simp
      · simp [hTu]
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib,
        Finset.sum_ite_eq' _ Finset.univ,
        if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_univ _⟩)]
    have hfilt : (Finset.univ : Finset (Finset (Fin k))).filter (S ⊆ ·) =
        (Finset.univ : Finset (Fin k)).powerset.filter (S ⊆ ·) := by ext T; simp
    rw [hfilt, ← Finset.sum_mul]
    have hsum_eq : (∑ T ∈ (Finset.univ : Finset (Fin k)).powerset.filter (S ⊆ ·), (-1 : ℤ) ^ (k - T.card)) =
        if S = Finset.univ then 1 else 0 := by
      have hrew_k : ∑ T ∈ (Finset.univ : Finset (Fin k)).powerset.filter (S ⊆ ·), (-1 : ℤ) ^ (k - T.card) =
          ∑ T ∈ (Finset.univ : Finset (Fin k)).powerset.filter (S ⊆ ·), (-1 : ℤ) ^ ((Finset.univ : Finset (Fin k)).card - T.card) :=
        Finset.sum_congr rfl (fun T _ => by simp)
      rw [hrew_k]; exact sum_interval_alt_top (Finset.subset_univ S)
    rw [hsum_eq]
    split_ifs <;> ring

private lemma list_to_fin_boxes {w : Nat} (L : List (Box w)) (x : Finset (Idx w)) :
    ((Finset.univ : Finset (Fin L.length)).filter (fun i => fits (L[i.1]'i.2) x)).card =
    L.countP (fun B => decide (fits B x)) := by
  induction L with
  | nil => simp
  | cons B rest ih =>
    simp only [List.countP_cons]
    have hbi : (Finset.univ.filter (fun i : Fin (rest.length + 1) => fits ((B :: rest)[i.1]'i.2) x)).card =
        (if fits B x then 1 else 0) +
        (Finset.univ.filter (fun i : Fin rest.length => fits (rest[i.1]'i.2) x)).card := by
      have hpart : Finset.univ.filter (fun i : Fin (rest.length + 1) => fits ((B :: rest)[i.1]'i.2) x) =
          (if fits B x then {(0 : Fin (rest.length + 1))} else ∅) ∪
          (Finset.univ.filter (fun i : Fin rest.length => fits (rest[i.1]'i.2) x)).image Fin.succ := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, Fin.succ_ne_zero, and_false, exists_false, or_false]
          split_ifs with h <;> simp [h]
        · intro j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, Fin.succ_inj, exists_eq_right]
          have h0 : j.succ ≠ 0 := Fin.succ_ne_zero j
          split_ifs <;> simp [h0]
      rw [hpart, Finset.card_union_of_disjoint]
      · rw [Finset.card_image_of_injective _ (Fin.succ_injective _)]
        split_ifs <;> simp
      · rw [Finset.disjoint_left]; intro y hy1 hy2
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy2
        split_ifs at hy1
        · simp only [Finset.mem_singleton] at hy1; exact Fin.succ_ne_zero j hy1
        · exact Finset.notMem_empty _ hy1
    change (Finset.univ.filter (fun i : Fin (rest.length + 1) => fits ((B :: rest)[i.1]'i.2) x)).card = _
    rw [hbi, ih]; by_cases h : fits B x <;> simp [h] <;> omega

private noncomputable def orderedSideBoxes {w : Nat} (s : Bool) (U : Finset (Fin w)) : List (Box w) :=
  (Finset.univ.filter (· ∈ U)).toList.map (fun i =>
    mkBox (sideSet w (!s) ∪ (U.filter (· < i)).image (fun j => (s, j))) {(s, i)})

private lemma orderedSideBoxes_len {w : Nat} (s : Bool) (U : Finset (Fin w)) :
    (orderedSideBoxes s U).length = U.card := by
  simp [orderedSideBoxes]

private lemma orderedSideBoxes_count {w : Nat} (s : Bool) (U : Finset (Fin w)) (x : Finset (Idx w)) :
    (orderedSideBoxes s U).countP (fun B => decide (fits B x)) =
    if (∀ u ∈ x, u.1 = s) ∧ ∃ i ∈ U, (s, i) ∈ x then 1 else 0 := by
  let S : Finset (Fin w) := Finset.univ.filter (· ∈ U)
  have hS_eq : S = U := by ext i; simp [S]
  have h1 : (orderedSideBoxes s U).countP (fun B => decide (fits B x)) =
      (U.filter (fun i => fits (mkBox (sideSet w (!s) ∪ (U.filter (· < i)).image (fun j => (s, j))) {(s, i)}) x)).card := by
    dsimp only [orderedSideBoxes]
    rw [list_countP_map]
    have hnd : S.toList.Nodup := Finset.nodup_toList S
    have hcp : ∀ (l : List (Fin w)) (q : Fin w → Bool), l.Nodup → l.countP q = (l.toFinset.filter (fun i => q i = true)).card := by
      intro l q hnd'
      induction l with
      | nil => simp
      | cons a t iht =>
        rw [List.nodup_cons] at hnd'
        simp only [List.countP_cons, List.toFinset_cons, Finset.filter_insert]
        rw [iht hnd'.2]
        have ha : a ∉ t.toFinset.filter (fun i => q i = true) := fun h => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
        cases hq : q a <;> simp [hq, Finset.card_insert_of_notMem ha] <;> omega
    rw [hcp _ _ hnd, Finset.toList_toFinset, hS_eq]
    congr 1
  rw [h1]
  have hfit_i : ∀ i ∈ U,
      fits (mkBox (sideSet w (!s) ∪ (U.filter (· < i)).image (fun j => (s, j))) {(s, i)}) x ↔
      (∀ u ∈ x, u.1 = s) ∧ (s, i) ∈ x ∧ ∀ j ∈ U, j < i → (s, j) ∉ x := by
    intro i hi
    have hdisj : Disjoint (sideSet w (!s) ∪ (U.filter (· < i)).image (fun j => (s, j))) {(s, i)} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_union, mem_sideSet, Finset.mem_image]
      rintro (h1 | ⟨j, hj, h2⟩)
      · cases s <;> cases h1
      · have hjlt : j < i := (Finset.mem_filter.mp hj).2
        have hji : j = i := (Prod.mk.inj h2).2
        exact (ne_of_lt hjlt) hji
    rw [fits_mkBox hdisj, Finset.singleton_subset_iff, Finset.disjoint_union_right]
    constructor
    · rintro ⟨⟨hd1, hd2⟩, hix⟩
      refine ⟨?_, hix, fun j hjU hjlt hjx => ?_⟩
      · intro u hu
        by_contra hne
        have hu' : u ∈ sideSet w (!s) := by rw [mem_sideSet]; cases s <;> cases hu1 : u.1 <;> simp [hu1] at hne ⊢
        exact Finset.disjoint_left.mp hd1 hu hu'
      · exact Finset.disjoint_left.mp hd2 hjx (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hjU, hjlt⟩, rfl⟩)
    · rintro ⟨hside, hix, hmin⟩
      refine ⟨⟨Finset.disjoint_left.mpr (fun u hu hu' => ?_), Finset.disjoint_left.mpr (fun u hu hu' => ?_)⟩, hix⟩
      · rw [mem_sideSet] at hu'; have := hside u hu; cases s <;> rw [this] at hu' <;> cases hu'
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu'
        simp only [Finset.mem_filter] at hj
        exact hmin j hj.1 hj.2 hu
  by_cases hcond : (∀ u ∈ x, u.1 = s) ∧ ∃ i ∈ U, (s, i) ∈ x
  · rw [if_pos hcond]
    let H : Finset (Fin w) := U.filter (fun i => (s, i) ∈ x)
    have hHne : H.Nonempty := by obtain ⟨i, hiU, hix⟩ := hcond.2; exact ⟨i, Finset.mem_filter.mpr ⟨hiU, hix⟩⟩
    let i0 := H.min' hHne
    have hi0_mem : i0 ∈ H := Finset.min'_mem H hHne
    have heq : U.filter (fun i => fits (mkBox (sideSet w (!s) ∪ (U.filter (· < i)).image (fun j => (s, j))) {(s, i)}) x) = {i0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hiU, hfit⟩
        rcases (hfit_i i hiU).mp hfit with ⟨_, hix, hmin⟩
        have hiH : i ∈ H := Finset.mem_filter.mpr ⟨hiU, hix⟩
        have hle : i0 ≤ i := Finset.min'_le H i hiH
        by_contra hne
        have hlt : i0 < i := lt_of_le_of_ne hle (Ne.symm hne)
        exact hmin i0 (Finset.mem_filter.mp hi0_mem).1 hlt (Finset.mem_filter.mp hi0_mem).2
      · rintro rfl
        refine ⟨(Finset.mem_filter.mp hi0_mem).1, (hfit_i i0 (Finset.mem_filter.mp hi0_mem).1).mpr ⟨hcond.1, (Finset.mem_filter.mp hi0_mem).2, ?_⟩⟩
        intro j hjU hjlt hjx
        have hle : i0 ≤ j := Finset.min'_le H j (Finset.mem_filter.mpr ⟨hjU, hjx⟩)
        exact not_lt_of_ge hle hjlt
    rw [heq, Finset.card_singleton]
  · rw [if_neg hcond, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hiU hfit
    rcases (hfit_i i hiU).mp hfit with ⟨hside, hix, _⟩
    exact hcond ⟨hside, i, hiU, hix⟩

private lemma forward_direction {w r : Nat} (hw : 0 < w) (hr : 0 < r)
    (A : Finset (Finset (Idx w)))
    (haudit : ∀ (d : Nat) (B : Fin d → Box w), d ≤ r * (w + 1) →
      (∀ x ∈ A, ((Finset.univ : Finset (Fin d)).filter (fun i => fits (B i) x)).card =
        if ∃ s : Bool, ∀ i : Fin w, (s, i) ∉ x then r else 0) →
      ∀ x, ((Finset.univ : Finset (Fin d)).filter (fun i => fits (B i) x)).card =
        if ∃ s : Bool, ∀ i : Fin w, (s, i) ∉ x then r else 0) :
    (Finset.univ : Finset (Finset (Idx w))).filter (fun x =>
      x.card ≤ 2 ∨ ((∃ s : Bool, ∀ i ∈ x, i.1 = s) ∧
        Nat.choose (x.card - 1) ((x.card - 2) / 2) ≤ r)) ⊆ A := by
  intro p hp
  by_contra hpA
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hcontra : ∀ L : List (Box w), L.length ≤ r * (w + 1) →
      (∀ x : Finset (Idx w), x ≠ p →
        L.countP (fun B => decide (fits B x)) = if ∃ s : Bool, ∀ i : Fin w, (s, i) ∉ x then r else 0) →
      L.countP (fun B => decide (fits B p)) ≠ (if ∃ s : Bool, ∀ i : Fin w, (s, i) ∉ p then r else 0) →
      False := by
    intro L hlen hneq hp_ne
    let B : Fin L.length → Box w := fun i => L[i.1]'i.2
    have hA : ∀ x ∈ A, ((Finset.univ : Finset (Fin L.length)).filter (fun i => fits (B i) x)).card =
        if ∃ s : Bool, ∀ i : Fin w, (s, i) ∉ x then r else 0 := by
      intro x hxA
      rw [list_to_fin_boxes L x]
      exact hneq x (fun h => hpA (h ▸ hxA))
    have hall := haudit L.length B hlen hA p
    rw [list_to_fin_boxes L p] at hall
    exact hp_ne hall
  have htgt_side : ∀ (s : Bool) (x : Finset (Idx w)), (∀ u ∈ x, u.1 = s) →
      (if ∃ t : Bool, ∀ i : Fin w, (t, i) ∉ x then r else 0) = r := by
    intro s x hx; rw [if_pos ⟨!s, fun i hi => by have := hx (!s, i) hi; cases s <;> cases this⟩]
  have htgt_mixed : ∀ (x : Finset (Idx w)), (∃ i : Fin w, (false, i) ∈ x) → (∃ j : Fin w, (true, j) ∈ x) →
      (if ∃ t : Bool, ∀ i : Fin w, (t, i) ∉ x then r else 0) = 0 := by
    rintro x ⟨i, hi⟩ ⟨j, hj⟩
    rw [if_neg]; rintro ⟨t, ht⟩; cases t; exact ht i hi; exact ht j hj
  by_cases hp0 : p = ∅
  · subst hp0
    let L : List (Box w) :=
      List.replicate r (mkBox (sideSet w false) ∅) ++
      [mkBox (sideSet w true) ∅] ++
      (List.replicate (r - 1) (orderedSideBoxes false (Finset.univ : Finset (Fin w)))).flatten
    have hlen : L.length ≤ r * (w + 1) := by
      simp only [L, List.length_append, List.length_replicate, List.length_singleton]
      have hfl : ((List.replicate (r - 1) (orderedSideBoxes false (Finset.univ : Finset (Fin w)))).flatten).length = (r - 1) * w := by
        have haux : ∀ n, ((List.replicate n (orderedSideBoxes false (Finset.univ : Finset (Fin w)))).flatten).length = n * w := by
          intro n; induction n with
          | zero => simp
          | succ n ihn =>
            rw [List.replicate_succ, List.flatten_cons, List.length_append, ihn, orderedSideBoxes_len,
                Finset.card_univ, Fintype.card_fin]; ring
        exact haux (r - 1)
      rw [hfl]
      have hmw : (r - 1) * w + w = r * w := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hr]
      have hmw2 : r + r * w = r * (w + 1) := by ring
      omega
    have hcnt : ∀ x : Finset (Idx w), L.countP (fun B => decide (fits B x)) =
        (if ∀ u ∈ x, u.1 = true then r else 0) +
        (if ∀ u ∈ x, u.1 = false then 1 else 0) +
        (if (∀ u ∈ x, u.1 = false) ∧ x.Nonempty then r - 1 else 0) := by
      intro x
      simp only [L, List.countP_append, List.countP_replicate, List.countP_cons, List.countP_nil]
      have hfL : fits (mkBox (sideSet w false) ∅) x ↔ ∀ u ∈ x, u.1 = true := by
        rw [fits_mkBox (Finset.disjoint_empty_right _), and_iff_left (Finset.empty_subset _), Finset.disjoint_left]
        exact ⟨fun h u hu => by cases hs : u.1 with | false => exact absurd (mem_sideSet.mpr hs) (h hu) | true => rfl,
               fun h u hu hp => by rw [mem_sideSet] at hp; rw [h u hu] at hp; cases hp⟩
      have hfR : fits (mkBox (sideSet w true) ∅) x ↔ ∀ u ∈ x, u.1 = false := by
        rw [fits_mkBox (Finset.disjoint_empty_right _), and_iff_left (Finset.empty_subset _), Finset.disjoint_left]
        exact ⟨fun h u hu => by cases hs : u.1 with | false => rfl | true => exact absurd (mem_sideSet.mpr hs) (h hu),
               fun h u hu hp => by rw [mem_sideSet] at hp; rw [h u hu] at hp; cases hp⟩
      have hrep_ord : ((List.replicate (r - 1) (orderedSideBoxes false (Finset.univ : Finset (Fin w)))).flatten).countP (fun B => decide (fits B x)) =
          (r - 1) * (if (∀ u ∈ x, u.1 = false) ∧ x.Nonempty then 1 else 0) := by
        have haux : ∀ n, ((List.replicate n (orderedSideBoxes false (Finset.univ : Finset (Fin w)))).flatten).countP (fun B => decide (fits B x)) =
            n * (orderedSideBoxes false (Finset.univ : Finset (Fin w))).countP (fun B => decide (fits B x)) := by
          intro n; induction n with
          | zero => simp
          | succ n ihn => rw [List.replicate_succ, List.flatten_cons, List.countP_append, ihn]; ring
        rw [haux, orderedSideBoxes_count]
        have hex : ((∀ u ∈ x, u.1 = false) ∧ ∃ i ∈ (Finset.univ : Finset (Fin w)), (false, i) ∈ x) ↔
            ((∀ u ∈ x, u.1 = false) ∧ x.Nonempty) := by
          constructor
          · rintro ⟨h1, i, _, hi⟩; exact ⟨h1, (false, i), hi⟩
          · rintro ⟨h1, ⟨s, i⟩, hi⟩
            have hs : s = false := h1 (s, i) hi; subst hs
            exact ⟨h1, i, Finset.mem_univ _, hi⟩
        simp only [hex]
      rw [hrep_ord]
      simp only [hfL, hfR]
      by_cases h1 : ∀ u ∈ x, u.1 = true <;> by_cases h2 : ∀ u ∈ x, u.1 = false <;> by_cases h3 : x.Nonempty <;> simp [h1, h2, h3] <;> omega
    apply hcontra L hlen
    · intro x hne
      rw [hcnt x]
      by_cases hL : ∀ u ∈ x, u.1 = false
      · have hnotR : ¬ ∀ u ∈ x, u.1 = true := by
          obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          intro hR; have h1 := hL u hu; have h2 := hR u hu; rw [h1] at h2; cases h2
        rw [htgt_side false x hL, if_neg hnotR, if_pos hL, if_pos ⟨hL, Finset.nonempty_iff_ne_empty.mpr hne⟩]
        omega
      · by_cases hR : ∀ u ∈ x, u.1 = true
        · rw [htgt_side true x hR, if_pos hR, if_neg hL, if_neg (fun h => hL h.1)]; omega
        · push_neg at hL hR
          obtain ⟨⟨s1, i1⟩, h1, hs1⟩ := hL
          obtain ⟨⟨s2, i2⟩, h2, hs2⟩ := hR
          have hs1' : s1 = true := by cases s1; exact absurd rfl hs1; rfl
          have hs2' : s2 = false := by cases s2; rfl; exact absurd rfl hs2
          subst hs1'; subst hs2'
          rw [htgt_mixed x ⟨i2, h2⟩ ⟨i1, h1⟩, if_neg, if_neg, if_neg]
          · rintro ⟨h, _⟩; have := h (true, i1) h1; cases this
          · intro h; have := h (true, i1) h1; cases this
          · intro h; have := h (false, i2) h2; cases this
    · rw [hcnt ∅, htgt_side false ∅ (by simp)]
      simp only [Finset.notMem_empty, false_implies, implies_true, ↓reduceIte, Finset.not_nonempty_empty, and_false]
      omega
  by_cases hp1 : p.card = 1
  · obtain ⟨⟨s, i0⟩, rfl⟩ := Finset.card_eq_one.mp hp1
    let B_last : Box w := mkBox (Finset.univ.erase (s, i0)) {(s, i0)}
    let L : List (Box w) :=
      List.replicate r (mkBox (sideSet w s) ∅) ++
      (List.replicate r (orderedSideBoxes s (Finset.univ.erase i0))).flatten ++
      List.replicate (r - 1) B_last
    have hlen : L.length ≤ r * (w + 1) := by
      simp only [L, List.length_append, List.length_replicate]
      have hfl : ((List.replicate r (orderedSideBoxes s (Finset.univ.erase i0))).flatten).length = r * (w - 1) := by
        have haux : ∀ n, ((List.replicate n (orderedSideBoxes s (Finset.univ.erase i0))).flatten).length = n * (w - 1) := by
          intro n; induction n with
          | zero => simp
          | succ n ihn =>
            rw [List.replicate_succ, List.flatten_cons, List.length_append, ihn, orderedSideBoxes_len,
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; ring
        exact haux r
      rw [hfl]
      have hmul : r * (w - 1) + r = r * w := by
        calc r * (w - 1) + r = r * (w - 1 + 1) := by ring
          _ = r * w := by rw [show w - 1 + 1 = w by omega]
      have hmul2 : r + r * w = r * (w + 1) := by ring
      omega
    have hfit_last : ∀ x : Finset (Idx w), fits B_last x ↔ x = {(s, i0)} := by
      intro x
      have hdisj : Disjoint (Finset.univ.erase (s, i0)) {(s, i0)} := by simp
      rw [fits_mkBox hdisj, Finset.singleton_subset_iff]
      constructor
      · rintro ⟨hd, hi⟩
        ext u; simp only [Finset.mem_singleton]
        constructor
        · intro hu; by_contra hne
          exact Finset.disjoint_left.mp hd hu (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
        · rintro rfl; exact hi
      · rintro rfl
        exact ⟨by simp, Finset.mem_singleton_self _⟩
    have hcnt : ∀ x : Finset (Idx w), L.countP (fun B => decide (fits B x)) =
        (if ∀ u ∈ x, u.1 = !s then r else 0) +
        (if (∀ u ∈ x, u.1 = s) ∧ ∃ j ≠ i0, (s, j) ∈ x then r else 0) +
        (if x = {(s, i0)} then r - 1 else 0) := by
      intro x
      simp only [L, List.countP_append, List.countP_replicate]
      have hf1 : fits (mkBox (sideSet w s) ∅) x ↔ ∀ u ∈ x, u.1 = !s := by
        rw [fits_mkBox (Finset.disjoint_empty_right _), and_iff_left (Finset.empty_subset _), Finset.disjoint_left]
        exact ⟨fun h u hu => by cases s <;> cases hs : u.1 <;> first | rfl | exact absurd (mem_sideSet.mpr hs) (h hu),
               fun h u hu hp => by rw [mem_sideSet] at hp; have := h u hu; cases s <;> rw [this] at hp <;> cases hp⟩
      have hrep_ord : ((List.replicate r (orderedSideBoxes s (Finset.univ.erase i0))).flatten).countP (fun B => decide (fits B x)) =
          r * (if (∀ u ∈ x, u.1 = s) ∧ ∃ j ≠ i0, (s, j) ∈ x then 1 else 0) := by
        have haux : ∀ n, ((List.replicate n (orderedSideBoxes s (Finset.univ.erase i0))).flatten).countP (fun B => decide (fits B x)) =
            n * (orderedSideBoxes s (Finset.univ.erase i0)).countP (fun B => decide (fits B x)) := by
          intro n; induction n with
          | zero => simp
          | succ n ihn => rw [List.replicate_succ, List.flatten_cons, List.countP_append, ihn]; ring
        rw [haux, orderedSideBoxes_count]
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rw [hrep_ord]
      simp only [hf1, hfit_last]
      by_cases h1 : ∀ u ∈ x, u.1 = !s <;> by_cases h2 : (∀ u ∈ x, u.1 = s) ∧ ∃ j ≠ i0, (s, j) ∈ x <;> by_cases h3 : x = {(s, i0)} <;> simp [h1, h2, h3] <;> omega
    apply hcontra L hlen
    · intro x hne
      rw [hcnt x, if_neg hne, add_zero]
      by_cases hns : ∀ u ∈ x, u.1 = !s
      · have hnot : ¬ ((∀ u ∈ x, u.1 = s) ∧ ∃ j ≠ i0, (s, j) ∈ x) := by
          rintro ⟨_, j, _, hj⟩; have := hns (s, j) hj; cases s <;> cases this
        rw [htgt_side (!s) x hns, if_pos hns, if_neg hnot, add_zero]
      · by_cases hs : ∀ u ∈ x, u.1 = s
        · have hex : ∃ j ≠ i0, (s, j) ∈ x := by
            by_contra hnone; push_neg at hnone
            have hsub : x ⊆ {(s, i0)} := by
              rintro ⟨t, j⟩ hj
              have ht : t = s := hs (t, j) hj; subst ht
              by_cases hji : j = i0
              · subst hji; exact Finset.mem_singleton_self _
              · exact absurd hj (hnone j hji)
            rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
            · exact hns (by simp)
            · exact hne rfl
          rw [htgt_side s x hs, if_neg hns, if_pos ⟨hs, hex⟩, zero_add]
        · push_neg at hns hs
          obtain ⟨⟨t1, j1⟩, h1, ht1⟩ := hns
          obtain ⟨⟨t2, j2⟩, h2, ht2⟩ := hs
          have ht1' : t1 = s := by cases s <;> cases t1 <;> simp at ht1 ⊢
          have ht2' : t2 = !s := by cases s <;> cases t2 <;> simp at ht2 ⊢
          subst t1; subst t2
          have htgt0 : (if ∃ t : Bool, ∀ i : Fin w, (t, i) ∉ x then r else 0) = 0 := by
            rw [if_neg]; rintro ⟨t, ht⟩
            by_cases hts : t = s
            · subst hts; exact ht j1 h1
            · have : t = !s := by cases s <;> cases t <;> simp at hts ⊢
              subst this; exact ht j2 h2
          rw [htgt0, if_neg, if_neg]
          · rintro ⟨h, _⟩; have := h (!s, j2) h2; cases s <;> cases this
          · intro h; have := h (s, j1) h1; cases s <;> cases this
    · rw [hcnt {(s, i0)}, htgt_side s {(s, i0)} (by intro u hu; simp at hu; rw [hu])]
      have h1 : ¬ ∀ u ∈ ({(s, i0)} : Finset (Idx w)), u.1 = !s := by
        intro h; have := h (s, i0) (Finset.mem_singleton_self _); cases s <;> cases this
      have h2 : ¬ ((∀ u ∈ ({(s, i0)} : Finset (Idx w)), u.1 = s) ∧ ∃ j ≠ i0, (s, j) ∈ ({(s, i0)} : Finset (Idx w))) := by
        rintro ⟨_, j, hne, hj⟩; simp at hj; exact hne hj
      rw [if_neg h1, if_neg h2, if_pos rfl]; omega
  have hp_ge2 : 2 ≤ p.card := by
    have : p.card ≠ 0 := fun h => hp0 (Finset.card_eq_zero.mp h)
    omega
  by_cases hsame : ∃ s : Bool, ∀ u ∈ p, u.1 = s
  · obtain ⟨s, hs⟩ := hsame
    have hch_le : Nat.choose (p.card - 1) ((p.card - 2) / 2) ≤ r := by
      rcases hp with hle2 | ⟨_, hch⟩
      · have hp2 : p.card = 2 := by omega
        rw [hp2]; simp; omega
      · exact hch
    let k := p.card
    let U_p : Finset (Fin w) := Finset.univ.filter (fun i => (s, i) ∈ p)
    have hUp_card : U_p.card = k := by
      have heq : p = U_p.image (fun i => (s, i)) := by
        ext ⟨t, i⟩
        simp only [U_p, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; have ht : t = s := hs (t, i) h; subst ht; exact ⟨i, h, rfl⟩
        · rintro ⟨j, hj, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hj
      rw [show k = p.card from rfl, heq, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
    let e : Fin k ≃ U_p := (Fintype.equivFinOfCardEq (by simp [hUp_card])).symm
    obtain ⟨pboxes, Δ, hΔ, hp_val, hp_len, hp_cnt⟩ := build_p_boxes k r hp_ge2 hch_le
    let U_out : Finset (Fin w) := Finset.univ \ U_p
    let emb : Fin k → Idx w := fun idx => (s, (e idx).1)
    have hemb_inj : Function.Injective emb := fun a b h => e.injective (Subtype.ext (Prod.mk.inj h).2)
    have hemb_mem : ∀ idx : Fin k, emb idx ∈ p := fun idx => (Finset.mem_filter.mp (e idx).2).2
    let liftBox (b : Fin k × Finset (Fin k)) : Box w :=
      mkBox (sideSet w (!s) ∪ U_out.image (fun j => (s, j)) ∪ (p \ b.2.image emb)) {emb b.1}
    let L : List (Box w) :=
      List.replicate r (mkBox (sideSet w s) ∅) ++
      (List.replicate r (orderedSideBoxes s U_out)).flatten ++
      pboxes.map liftBox
    have hlen : L.length ≤ r * (w + 1) := by
      simp only [L, List.length_append, List.length_replicate, List.length_map, hp_len]
      have hfl : ((List.replicate r (orderedSideBoxes s U_out)).flatten).length = r * U_out.card := by
        have haux : ∀ n, ((List.replicate n (orderedSideBoxes s U_out)).flatten).length = n * U_out.card := by
          intro n; induction n with
          | zero => simp
          | succ n ihn =>
            rw [List.replicate_succ, List.flatten_cons, List.length_append, ihn, orderedSideBoxes_len]; ring
        exact haux r
      have hcard_out : U_out.card + k = w := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U_p)
        simp only [Finset.card_univ, Fintype.card_fin, hUp_card] at this
        dsimp only [U_out]; omega
      rw [hfl]
      have : r + r * U_out.card + k * r = r * (U_out.card + k + 1) := by ring
      rw [this, hcard_out]
    have hlift_fit : ∀ b ∈ pboxes, ∀ x : Finset (Idx w),
        fits (liftBox b) x ↔ x ⊆ p ∧ emb b.1 ∈ x ∧ x ⊆ b.2.image emb := by
      intro b hb x
      have hb1 : b.1 ∈ b.2 := hp_val b hb
      have hdisj : Disjoint (sideSet w (!s) ∪ U_out.image (fun j => (s, j)) ∪ (p \ b.2.image emb)) {emb b.1} := by
        rw [Finset.disjoint_singleton_right]
        simp only [Finset.mem_union, mem_sideSet, Finset.mem_image, Finset.mem_sdiff, not_or]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · dsimp only [emb]; cases s <;> decide
        · rintro ⟨j, hj, heq⟩
          have hj_eq : j = (e b.1).1 := (Prod.mk.inj heq).2
          subst hj_eq
          exact (Finset.mem_sdiff.mp hj).2 (e b.1).2
        · rintro ⟨_, hnot⟩; exact hnot ⟨b.1, hb1, rfl⟩
      rw [fits_mkBox hdisj, Finset.singleton_subset_iff, Finset.disjoint_union_right, Finset.disjoint_union_right]
      constructor
      · rintro ⟨⟨⟨hd1, hd2⟩, hd3⟩, hmem⟩
        have hxp : x ⊆ p := by
          rintro ⟨t, j⟩ hj
          have ht : t = s := by
            by_contra hne
            have : (t, j) ∈ sideSet w (!s) := by rw [mem_sideSet]; cases s <;> cases t <;> simp at hne ⊢
            exact Finset.disjoint_left.mp hd1 hj this
          subst ht
          by_contra hnp
          have hj_out : j ∈ U_out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [U_p, hnp]⟩
          exact Finset.disjoint_left.mp hd2 hj (Finset.mem_image.mpr ⟨j, hj_out, rfl⟩)
        refine ⟨hxp, hmem, fun u hu => ?_⟩
        by_contra hnot
        exact Finset.disjoint_left.mp hd3 hu (Finset.mem_sdiff.mpr ⟨hxp hu, hnot⟩)
      · rintro ⟨hxp, hmem, hsub⟩
        refine ⟨⟨⟨Finset.disjoint_left.mpr (fun u hu hu' => ?_), Finset.disjoint_left.mpr (fun u hu hu' => ?_)⟩,
          Finset.disjoint_left.mpr (fun u hu hu' => ?_)⟩, hmem⟩
        · rw [mem_sideSet] at hu'; have := hs u (hxp hu); cases s <;> rw [this] at hu' <;> cases hu'
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu'
          exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxp hu⟩)
        · exact (Finset.mem_sdiff.mp hu').2 (hsub hu)
    have hcnt : ∀ x : Finset (Idx w), L.countP (fun B => decide (fits B x)) =
        (if ∀ u ∈ x, u.1 = !s then r else 0) +
        (if (∀ u ∈ x, u.1 = s) ∧ ∃ j ∈ U_out, (s, j) ∈ x then r else 0) +
        (pboxes.map liftBox).countP (fun B => decide (fits B x)) := by
      intro x
      simp only [L, List.countP_append, List.countP_replicate]
      have hf1 : fits (mkBox (sideSet w s) ∅) x ↔ ∀ u ∈ x, u.1 = !s := by
        rw [fits_mkBox (Finset.disjoint_empty_right _), and_iff_left (Finset.empty_subset _), Finset.disjoint_left]
        exact ⟨fun h u hu => by cases s <;> cases hs' : u.1 <;> first | rfl | exact absurd (mem_sideSet.mpr hs') (h hu),
               fun h u hu hp => by rw [mem_sideSet] at hp; have := h u hu; cases s <;> rw [this] at hp <;> cases hp⟩
      have hrep_ord : ((List.replicate r (orderedSideBoxes s U_out)).flatten).countP (fun B => decide (fits B x)) =
          r * (if (∀ u ∈ x, u.1 = s) ∧ ∃ j ∈ U_out, (s, j) ∈ x then 1 else 0) := by
        have haux : ∀ n, ((List.replicate n (orderedSideBoxes s U_out)).flatten).countP (fun B => decide (fits B x)) =
            n * (orderedSideBoxes s U_out).countP (fun B => decide (fits B x)) := by
          intro n; induction n with
          | zero => simp
          | succ n ihn => rw [List.replicate_succ, List.flatten_cons, List.countP_append, ihn]; ring
        rw [haux, orderedSideBoxes_count]
      rw [hrep_ord]
      simp only [hf1]
      by_cases h1 : ∀ u ∈ x, u.1 = !s <;> by_cases h2 : (∀ u ∈ x, u.1 = s) ∧ ∃ j ∈ U_out, (s, j) ∈ x <;> simp [h1, h2] <;> omega
    have hpboxes_eval : ∀ x : Finset (Idx w),
        ((pboxes.map liftBox).countP (fun B => decide (fits B x)) : ℤ) =
        if x ⊆ p ∧ x.Nonempty then (if x = p then (r : ℤ) + Δ else (r : ℤ)) else 0 := by
      intro x
      rw [list_countP_map]
      by_cases hxp : x ⊆ p ∧ x.Nonempty
      · rw [if_pos hxp]
        let S : Finset (Fin k) := Finset.univ.filter (fun idx => emb idx ∈ x)
        have hS_img : S.image emb = x := by
          ext u
          simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨idx, hidx, rfl⟩; exact hidx
          · intro hu
            rcases u with ⟨t, j⟩
            have ht : t = s := hs (t, j) (hxp.1 hu); subst ht
            have hjU : j ∈ U_p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxp.1 hu⟩
            refine ⟨e.symm ⟨j, hjU⟩, ?_, ?_⟩
            · dsimp only [emb]; rw [e.apply_symm_apply]; exact hu
            · dsimp only [emb]; rw [e.apply_symm_apply]
        have hSne : S.Nonempty := by
          obtain ⟨u, hu⟩ := hxp.2
          rw [← hS_img] at hu
          obtain ⟨idx, hidx, _⟩ := Finset.mem_image.mp hu
          exact ⟨idx, hidx⟩
        have hS_univ : S = Finset.univ ↔ x = p := by
          constructor
          · intro hSu
            rw [← hS_img, hSu]
            ext u
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨idx, rfl⟩; exact hemb_mem idx
            · intro hu; rcases u with ⟨t, j⟩
              have ht : t = s := hs (t, j) hu; subst ht
              have hjU : j ∈ U_p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
              exact ⟨e.symm ⟨j, hjU⟩, by dsimp only [emb]; rw [e.apply_symm_apply]⟩
          · intro hxpeq
            ext idx; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            rw [hxpeq]; exact hemb_mem idx
        have hcp_eq : pboxes.countP (fun b => decide (fits (liftBox b) x)) =
            pboxes.countP (fun b => decide (b.1 ∈ S ∧ S ⊆ b.2)) := by
          have haux : ∀ L' : List (Fin k × Finset (Fin k)), (∀ b ∈ L', b ∈ pboxes) →
              L'.countP (fun b => decide (fits (liftBox b) x)) =
              L'.countP (fun b => decide (b.1 ∈ S ∧ S ⊆ b.2)) := by
            intro L' hL'
            induction L' with
            | nil => rfl
            | cons b rest ihr =>
              simp only [List.countP_cons, ihr (fun c hc => hL' c (by simp [hc]))]
              have hiff : fits (liftBox b) x ↔ b.1 ∈ S ∧ S ⊆ b.2 := by
                rw [hlift_fit b (hL' b (by simp)) x]
                constructor
                · rintro ⟨_, hm, hsub⟩
                  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, fun idx hidx => ?_⟩
                  have h1 : emb idx ∈ b.2.image emb := hsub (Finset.mem_filter.mp hidx).2
                  obtain ⟨idx', hidx', heq⟩ := Finset.mem_image.mp h1
                  exact (hemb_inj heq) ▸ hidx'
                · rintro ⟨hm, hsub⟩
                  refine ⟨hxp.1, (Finset.mem_filter.mp hm).2, ?_⟩
                  rw [← hS_img]; exact Finset.image_subset_image hsub
              simp only [hiff]
          exact haux pboxes (fun _ h => h)
        rw [hcp_eq, hp_cnt S hSne]; simp only [hS_univ]
      · rw [if_neg hxp]
        have hzero : pboxes.countP (fun b => decide (fits (liftBox b) x)) = 0 := by
          rw [List.countP_eq_zero]
          intro b hb
          simp only [decide_eq_true_eq]
          intro hfit
          rcases (hlift_fit b hb x).mp hfit with ⟨hsub, hm, _⟩
          exact hxp ⟨hsub, emb b.1, hm⟩
        simp [hzero]
    apply hcontra L hlen
    · intro x hne
      have hcz := hpboxes_eval x
      rw [hcnt x]
      by_cases hns : ∀ u ∈ x, u.1 = !s
      · have hnot_out : ¬ ((∀ u ∈ x, u.1 = s) ∧ ∃ j ∈ U_out, (s, j) ∈ x) := by
          rintro ⟨_, j, _, hj⟩; have := hns (s, j) hj; cases s <;> cases this
        have hnot_p : ¬ (x ⊆ p ∧ x.Nonempty) := by
          rintro ⟨hsub, u, hu⟩; have h1 := hns u hu; have h2 := hs u (hsub hu); rw [h2] at h1; cases s <;> cases h1
        rw [if_neg hnot_p] at hcz
        have hp0' : (pboxes.map liftBox).countP (fun B => decide (fits B x)) = 0 := by omega
        rw [htgt_side (!s) x hns, if_pos hns, if_neg hnot_out, hp0']; omega
      · by_cases hs' : ∀ u ∈ x, u.1 = s
        · by_cases hxp : x ⊆ p
          · have hnot_out : ¬ ((∀ u ∈ x, u.1 = s) ∧ ∃ j ∈ U_out, (s, j) ∈ x) := by
              rintro ⟨_, j, hjout, hjx⟩
              exact (Finset.mem_sdiff.mp hjout).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxp hjx⟩)
            have hxne : x.Nonempty := by
              by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
              exact hns (by simp)
            rw [if_pos ⟨hxp, hxne⟩, if_neg hne] at hcz
            have hp_r : (pboxes.map liftBox).countP (fun B => decide (fits B x)) = r := by omega
            rw [htgt_side s x hs', if_neg hns, if_neg hnot_out, hp_r]; omega
          · have hex : ∃ j ∈ U_out, (s, j) ∈ x := by
              obtain ⟨⟨t, j⟩, hjx, hjnp⟩ := Finset.not_subset.mp hxp
              have ht : t = s := hs' (t, j) hjx; subst ht
              exact ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [U_p, hjnp]⟩, hjx⟩
            rw [if_neg (fun h => hxp h.1)] at hcz
            have hp0' : (pboxes.map liftBox).countP (fun B => decide (fits B x)) = 0 := by omega
            rw [htgt_side s x hs', if_neg hns, if_pos ⟨hs', hex⟩, hp0']; omega
        · push_neg at hns hs'
          obtain ⟨⟨t1, j1⟩, h1, ht1⟩ := hns
          obtain ⟨⟨t2, j2⟩, h2, ht2⟩ := hs'
          have ht1' : t1 = s := by cases s <;> cases t1 <;> simp at ht1 ⊢
          have ht2' : t2 = !s := by cases s <;> cases t2 <;> simp at ht2 ⊢
          subst t1; subst t2
          have hnot_p : ¬ (x ⊆ p ∧ x.Nonempty) := fun ⟨hsub, _⟩ => by
            have := hs (!s, j2) (hsub h2); cases s <;> cases this
          rw [if_neg hnot_p] at hcz
          have hp0' : (pboxes.map liftBox).countP (fun B => decide (fits B x)) = 0 := by omega
          have htgt0 : (if ∃ t : Bool, ∀ i : Fin w, (t, i) ∉ x then r else 0) = 0 := by
            rw [if_neg]; rintro ⟨t, ht⟩
            by_cases hts : t = s
            · subst hts; exact ht j1 h1
            · have : t = !s := by cases s <;> cases t <;> simp at hts ⊢
              subst this; exact ht j2 h2
          rw [htgt0, hp0', if_neg, if_neg]
          · rintro ⟨h, _⟩; have := h (!s, j2) h2; cases s <;> cases this
          · intro h; have := h (s, j1) h1; cases s <;> cases this
    · have hcz := hpboxes_eval p
      have hpne : p.Nonempty := Finset.card_pos.mp (by omega)
      rw [if_pos ⟨Finset.Subset.refl p, hpne⟩, if_pos rfl] at hcz
      rw [hcnt p, htgt_side s p hs]
      have h1 : ¬ ∀ u ∈ p, u.1 = !s := by
        obtain ⟨u, hu⟩ := hpne; intro h; have h1 := h u hu; have h2 := hs u hu; rw [h2] at h1; cases s <;> cases h1
      have h2 : ¬ ((∀ u ∈ p, u.1 = s) ∧ ∃ j ∈ U_out, (s, j) ∈ p) := by
        rintro ⟨_, j, hjout, hjp⟩
        exact (Finset.mem_sdiff.mp hjout).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjp⟩)
      rw [if_neg h1, if_neg h2, zero_add, zero_add]
      rcases hΔ with hΔ1 | hΔ1 <;> rw [hΔ1] at hcz <;> omega
  · have hp2 : p.card = 2 := by
      rcases hp with hle2 | ⟨hsm, _⟩
      · omega
      · exact absurd hsm hsame
    push_neg at hsame
    obtain ⟨⟨s1, j1⟩, h1, hs1⟩ := hsame false
    obtain ⟨⟨s2, i0⟩, h2, hs2⟩ := hsame true
    have hs1' : s1 = true := by cases s1; exact absurd rfl hs1; rfl
    have hs2' : s2 = false := by cases s2; rfl; exact absurd rfl hs2
    subst hs1'; subst hs2'
    have hp_eq : p = {(false, i0), (true, j1)} := by
      have hsub : ({(false, i0), (true, j1)} : Finset (Idx w)) ⊆ p := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl; exact h2; exact h1
      have hne : ((false, i0) : Idx w) ≠ (true, j1) := by intro h; cases h
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hp2])).symm
    subst hp_eq
    let B_last : Box w := mkBox (Finset.univ.erase (false, i0)) {(false, i0)}
    let B_leak : Box w := mkBox (Finset.univ \ {(false, i0), (true, j1)}) {(false, i0)}
    let L : List (Box w) :=
      List.replicate r (mkBox (sideSet w false) ∅) ++
      (List.replicate r (orderedSideBoxes false (Finset.univ.erase i0))).flatten ++
      List.replicate (r - 1) B_last ++ [B_leak]
    have hlen : L.length ≤ r * (w + 1) := by
      simp only [L, List.length_append, List.length_replicate, List.length_singleton]
      have hfl : ((List.replicate r (orderedSideBoxes false (Finset.univ.erase i0))).flatten).length = r * (w - 1) := by
        have haux : ∀ n, ((List.replicate n (orderedSideBoxes false (Finset.univ.erase i0))).flatten).length = n * (w - 1) := by
          intro n; induction n with
          | zero => simp
          | succ n ihn =>
            rw [List.replicate_succ, List.flatten_cons, List.length_append, ihn, orderedSideBoxes_len,
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; ring
        exact haux r
      rw [hfl]
      have hmul : r * (w - 1) + r = r * w := by
        calc r * (w - 1) + r = r * (w - 1 + 1) := by ring
          _ = r * w := by rw [show w - 1 + 1 = w by omega]
      have hmul2 : r + r * w = r * (w + 1) := by ring
      omega
    have hfit_last : ∀ x : Finset (Idx w), fits B_last x ↔ x = {(false, i0)} := by
      intro x
      rw [fits_mkBox (by simp), Finset.singleton_subset_iff]
      constructor
      · rintro ⟨hd, hi⟩
        ext u; simp only [Finset.mem_singleton]
        exact ⟨fun hu => by by_contra hne; exact Finset.disjoint_left.mp hd hu (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
               fun h => h ▸ hi⟩
      · rintro rfl; exact ⟨by simp, Finset.mem_singleton_self _⟩
    have hfit_leak : ∀ x : Finset (Idx w), fits B_leak x ↔ x = {(false, i0)} ∨ x = {(false, i0), (true, j1)} := by
      intro x
      have hdisj : Disjoint (Finset.univ \ {(false, i0), (true, j1)}) {(false, i0)} := by
        rw [Finset.disjoint_singleton_right]; simp
      rw [fits_mkBox hdisj, Finset.singleton_subset_iff]
      constructor
      · rintro ⟨hd, hi⟩
        have hsub : x ⊆ {(false, i0), (true, j1)} := fun u hu => by
          by_contra hnot
          exact Finset.disjoint_left.mp hd hu (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
        by_cases hj : (true, j1) ∈ x
        · right; exact Finset.Subset.antisymm hsub (fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption)
        · left; ext u; simp only [Finset.mem_singleton]
          exact ⟨fun hu => by have := hsub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                              rcases this with rfl | rfl; rfl; exact absurd hu hj,
                 fun h => h ▸ hi⟩
      · rintro (rfl | rfl)
        · exact ⟨by rw [Finset.disjoint_singleton_left]; simp, Finset.mem_singleton_self _⟩
        · exact ⟨Finset.disjoint_sdiff, Finset.mem_insert_self _ _⟩
    have hcnt : ∀ x : Finset (Idx w), L.countP (fun B => decide (fits B x)) =
        (if ∀ u ∈ x, u.1 = true then r else 0) +
        (if (∀ u ∈ x, u.1 = false) ∧ ∃ j ≠ i0, (false, j) ∈ x then r else 0) +
        (if x = {(false, i0)} then r else 0) +
        (if x = {(false, i0), (true, j1)} then 1 else 0) := by
      intro x
      simp only [L, List.countP_append, List.countP_replicate, List.countP_cons, List.countP_nil]
      have hf1 : fits (mkBox (sideSet w false) ∅) x ↔ ∀ u ∈ x, u.1 = true := by
        rw [fits_mkBox (Finset.disjoint_empty_right _), and_iff_left (Finset.empty_subset _), Finset.disjoint_left]
        exact ⟨fun h u hu => by cases hs' : u.1 with | false => exact absurd (mem_sideSet.mpr hs') (h hu) | true => rfl,
               fun h u hu hp => by rw [mem_sideSet] at hp; rw [h u hu] at hp; cases hp⟩
      have hrep_ord : ((List.replicate r (orderedSideBoxes false (Finset.univ.erase i0))).flatten).countP (fun B => decide (fits B x)) =
          r * (if (∀ u ∈ x, u.1 = false) ∧ ∃ j ≠ i0, (false, j) ∈ x then 1 else 0) := by
        have haux : ∀ n, ((List.replicate n (orderedSideBoxes false (Finset.univ.erase i0))).flatten).countP (fun B => decide (fits B x)) =
            n * (orderedSideBoxes false (Finset.univ.erase i0)).countP (fun B => decide (fits B x)) := by
          intro n; induction n with
          | zero => simp
          | succ n ihn => rw [List.replicate_succ, List.flatten_cons, List.countP_append, ihn]; ring
        rw [haux, orderedSideBoxes_count]
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rw [hrep_ord, hf1, hfit_last, hfit_leak]
      have hne_sets : ({(false, i0)} : Finset (Idx w)) ≠ {(false, i0), (true, j1)} := by
        intro h
        have hm : (true, j1) ∈ ({(false, i0)} : Finset (Idx w)) := by rw [h]; simp
        simp at hm
      by_cases hx1 : x = {(false, i0)}
      · subst hx1; simp only [hne_sets, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true, or_false]
        by_cases h1 : ∀ u ∈ ({(false, i0)} : Finset (Idx w)), u.1 = true <;>
        by_cases h2 : (∀ u ∈ ({(false, i0)} : Finset (Idx w)), u.1 = false) ∧ ∃ j ≠ i0, (false, j) ∈ ({(false, i0)} : Finset (Idx w)) <;>
        simp [h1, h2] <;> omega
      · by_cases hx2 : x = {(false, i0), (true, j1)}
        · subst hx2; simp only [hne_sets.symm, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true, false_or]
          by_cases h1 : ∀ u ∈ ({(false, i0), (true, j1)} : Finset (Idx w)), u.1 = true <;>
          by_cases h2 : (∀ u ∈ ({(false, i0), (true, j1)} : Finset (Idx w)), u.1 = false) ∧ ∃ j ≠ i0, (false, j) ∈ ({(false, i0), (true, j1)} : Finset (Idx w)) <;>
          simp [h1, h2] <;> omega
        · simp only [hx1, hx2, ↓reduceIte, decide_false, Bool.false_eq_true, or_self]
          by_cases h1 : ∀ u ∈ x, u.1 = true <;>
          by_cases h2 : (∀ u ∈ x, u.1 = false) ∧ ∃ j ≠ i0, (false, j) ∈ x <;>
          simp [h1, h2] <;> omega
    apply hcontra L hlen
    · intro x hne
      rw [hcnt x, if_neg hne, add_zero]
      by_cases hR : ∀ u ∈ x, u.1 = true
      · have hnot1 : ¬ ((∀ u ∈ x, u.1 = false) ∧ ∃ j ≠ i0, (false, j) ∈ x) := by
          rintro ⟨_, j, _, hj⟩; have := hR (false, j) hj; cases this
        have hnot2 : x ≠ {(false, i0)} := by
          rintro rfl; have := hR (false, i0) (Finset.mem_singleton_self _); cases this
        rw [htgt_side true x hR, if_pos hR, if_neg hnot1, if_neg hnot2]; omega
      · by_cases hL : ∀ u ∈ x, u.1 = false
        · by_cases hx1 : x = {(false, i0)}
          · subst hx1
            have hnot1 : ¬ ((∀ u ∈ ({(false, i0)} : Finset (Idx w)), u.1 = false) ∧
                ∃ j ≠ i0, (false, j) ∈ ({(false, i0)} : Finset (Idx w))) := by
              rintro ⟨_, j, hne', hj⟩; simp at hj; exact hne' hj
            rw [htgt_side false _ hL, if_neg hR, if_neg hnot1, if_pos rfl]; omega
          · have hex : ∃ j ≠ i0, (false, j) ∈ x := by
              by_contra hnone; push_neg at hnone
              have hsub : x ⊆ {(false, i0)} := by
                rintro ⟨t, j⟩ hj
                have ht : t = false := hL (t, j) hj; subst ht
                by_cases hji : j = i0
                · subst hji; exact Finset.mem_singleton_self _
                · exact absurd hj (hnone j hji)
              rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
              · exact hR (by simp)
              · exact hx1 rfl
            rw [htgt_side false x hL, if_neg hR, if_pos ⟨hL, hex⟩, if_neg hx1]; omega
        · push_neg at hR hL
          obtain ⟨⟨t1, j1'⟩, h1', ht1⟩ := hR
          obtain ⟨⟨t2, j2'⟩, h2', ht2⟩ := hL
          have ht1' : t1 = false := by cases t1; rfl; exact absurd rfl ht1
          have ht2' : t2 = true := by cases t2; exact absurd rfl ht2; rfl
          subst ht1'; subst ht2'
          rw [htgt_mixed x ⟨j1', h1'⟩ ⟨j2', h2'⟩, if_neg, if_neg, if_neg]
          · rintro rfl; simp at h2'
          · rintro ⟨h, _⟩; have := h (true, j2') h2'; cases this
          · intro h; have := h (false, j1') h1'; cases this
    · rw [hcnt {(false, i0), (true, j1)},
          htgt_mixed _ ⟨i0, Finset.mem_insert_self _ _⟩ ⟨j1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩]
      rw [if_pos rfl]; omega

end PEqualNP.Outside.L_lib_2490_aux

theorem PEqualNP.Outside.L_lib_2490 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ∀ w r : Nat, 0 < w → 0 < r →
    let I := Bool × Fin w
    let X := Finset I
    let Box := I → Option Bool
    let fits := fun (B : Box) (x : X) =>
      ∀ i, B i = none ∨ B i = some (decide (i ∉ x))
    let target := fun x : X =>
      if ∃ s : Bool, ∀ i : Fin w, (s,i) ∉ x then r else 0
    let probes := (Finset.univ : Finset X).filter (fun x =>
      x.card ≤ 2 ∨ ((∃ s : Bool, ∀ i ∈ x, i.1 = s) ∧
        Nat.choose (x.card-1) ((x.card-2)/2) ≤ r))
    ∀ A : Finset X,
      ( (∀ (d : Nat) (B : Fin d → Box), d ≤ r*(w+1) →
          let count := fun x : X =>
            ((Finset.univ : Finset (Fin d)).filter (fun i => fits (B i) x)).card
          (∀ x ∈ A, count x = target x) → ∀ x, count x = target x) ↔ probes ⊆ A ) := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  intro w r hw hr
  dsimp only
  intro A
  have hcard_eq : ∀ (d : Nat) (B : Fin d → Bool × Fin w → Option Bool) (x : Finset (Bool × Fin w)),
      (@Finset.filter (Fin d) (fun i => ∀ j, B i j = none ∨ B i j = some (decide (j ∉ x)))
        (fun i => Classical.propDecidable _) Finset.univ).card =
      (@Finset.filter (Fin d) (fun i => PEqualNP.Outside.L_lib_2490_aux.fits (B i) x)
        (fun i => Classical.propDecidable _) Finset.univ).card := by
    intro d B x; congr 1; ext i; simp [PEqualNP.Outside.L_lib_2490_aux.fits]
  have hprobes_eq :
      (@Finset.filter (Finset (Bool × Fin w)) (fun x => x.card ≤ 2 ∨ ((∃ s : Bool, ∀ i ∈ x, i.1 = s) ∧
          Nat.choose (x.card - 1) ((x.card - 2) / 2) ≤ r))
        (fun _ => Classical.propDecidable _) Finset.univ) =
      (@Finset.filter (Finset (Bool × Fin w)) (fun x => x.card ≤ 2 ∨ ((∃ s : Bool, ∀ i ∈ x, i.1 = s) ∧
          Nat.choose (x.card - 1) ((x.card - 2) / 2) ≤ r))
        (fun _ => Classical.propDecidable _) Finset.univ) := rfl
  constructor
  · intro haudit
    have h1 := PEqualNP.Outside.L_lib_2490_aux.forward_direction hw hr A (fun d B hd hA x => by
      have hA' : ∀ y ∈ A,
          ((Finset.univ : Finset (Fin d)).filter (fun i => ∀ j, B i j = none ∨ B i j = some (decide (j ∉ y)))).card =
          if ∃ s : Bool, ∀ i : Fin w, (s, i) ∉ y then r else 0 := fun y hy => by
        rw [hcard_eq d B y]; convert hA y hy
      have hx := haudit d B hd hA' x
      rw [hcard_eq d B x] at hx
      convert hx)
    intro x hx
    exact h1 (by simpa using hx)
  · intro hprobes d B hd hA x
    have hx := PEqualNP.Outside.L_lib_2490_aux.backward_direction hw hr A
      (fun y hy => hprobes (by simpa using hy)) d B hd
      (fun y hy => by rw [← hcard_eq d B y]; convert hA y hy) x
    rw [hcard_eq d B x]
    convert hx
