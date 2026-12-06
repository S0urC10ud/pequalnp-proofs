import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_1484

private lemma sum_choose_lt_half (d : Nat) :
    2 * (∑ j ∈ Finset.range (d / 2), Nat.choose d j) +
      (if d % 2 = 0 then Nat.choose d (d / 2) else 2 * Nat.choose d (d / 2)) = 2 ^ d := by
  have htot := Nat.sum_range_choose d
  by_cases he : d % 2 = 0
  · obtain ⟨p, rfl⟩ : ∃ p, d = 2 * p := ⟨d / 2, by omega⟩
    have hdiv : 2 * p / 2 = p := by omega
    rw [if_pos he, hdiv]
    have hsp1 : Finset.range (2 * p + 1) =
        Finset.range p ∪ insert p ((Finset.range p).image (fun j => 2 * p - j)) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hx
        by_cases h1 : x < p
        · exact Or.inl h1
        · by_cases h2 : x = p
          · exact Or.inr (Or.inl h2)
          · refine Or.inr (Or.inr ⟨2 * p - x, by omega, by omega⟩)
      · rintro (h1 | rfl | ⟨j, hj, rfl⟩) <;> omega
    have hdisj1 : Disjoint (Finset.range p) (insert p ((Finset.range p).image (fun j => 2 * p - j))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range] at hx1
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hx2
      rcases hx2 with rfl | ⟨j, hj, rfl⟩ <;> omega
    have hp_ni : p ∉ (Finset.range p).image (fun j => 2 * p - j) := by
      simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
      intro j hj; omega
    have himg : ∑ x ∈ (Finset.range p).image (fun j => 2 * p - j), Nat.choose (2 * p) x =
        ∑ j ∈ Finset.range p, Nat.choose (2 * p) j := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjp : j ≤ 2 * p := by simp at hj; omega
        exact Nat.choose_symm hjp
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        dsimp only at hab; omega
    rw [hsp1, Finset.sum_union hdisj1, Finset.sum_insert hp_ni, himg] at htot
    omega
  · obtain ⟨p, rfl⟩ : ∃ p, d = 2 * p + 1 := ⟨d / 2, by omega⟩
    have hdiv : (2 * p + 1) / 2 = p := by omega
    rw [if_neg he, hdiv]
    have hsp1 : Finset.range (2 * p + 2) =
        Finset.range (p + 1) ∪ (Finset.range (p + 1)).image (fun j => 2 * p + 1 - j) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hx
        by_cases h1 : x < p + 1
        · exact Or.inl h1
        · exact Or.inr ⟨2 * p + 1 - x, by omega, by omega⟩
      · rintro (h1 | ⟨j, hj, rfl⟩) <;> omega
    have hdisj1 : Disjoint (Finset.range (p + 1))
        ((Finset.range (p + 1)).image (fun j => 2 * p + 1 - j)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range] at hx1
      simp only [Finset.mem_image, Finset.mem_range] at hx2
      rcases hx2 with ⟨j, hj, rfl⟩
      omega
    have himg : ∑ x ∈ (Finset.range (p + 1)).image (fun j => 2 * p + 1 - j),
          Nat.choose (2 * p + 1) x =
        ∑ j ∈ Finset.range (p + 1), Nat.choose (2 * p + 1) j := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjp : j ≤ 2 * p + 1 := by simp at hj; omega
        exact Nat.choose_symm hjp
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        dsimp only at hab; omega
    rw [hsp1, Finset.sum_union hdisj1, himg, Finset.sum_range_succ] at htot
    omega

private lemma choose_two_mul_eq (p : Nat) (hp : 1 ≤ p) :
    Nat.choose (2 * p) p = 2 * Nat.choose (2 * p - 1) (p - 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have h1 : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
  have h2 : 2 * (q + 1) - 1 = 2 * q + 1 := by omega
  rw [h2, h1, Nat.add_sub_cancel, Nat.choose_succ_succ]
  have hsym : Nat.choose (2 * q + 1) (q + 1) = Nat.choose (2 * q + 1) q := by
    have := Nat.choose_symm (n := 2 * q + 1) (k := q) (by omega)
    have heq : 2 * q + 1 - q = q + 1 := by omega
    rw [heq] at this
    exact this
  simp only [Nat.succ_eq_add_one] at *
  omega

private lemma catalan_step_ge (p : Nat) :
    2 * Nat.choose (2 * p) p ≥ Nat.choose (2 * p + 1) p +
      (if 3 ≤ p then 5 else if p = 2 then 2 else 1) := by
  have hcat_pos : ∀ q : Nat,
      (q + 1) * (2 * Nat.choose (2 * q) q - Nat.choose (2 * q + 1) q) = Nat.choose (2 * q) q ∧
      Nat.choose (2 * q + 1) q ≤ 2 * Nat.choose (2 * q) q := by
    intro q
    cases q with
    | zero => simp
    | succ m =>
      have hrec : Nat.choose (2 * (m + 1) + 1) (m + 1) =
          Nat.choose (2 * (m + 1)) (m + 1) + Nat.choose (2 * (m + 1)) m := by
        rw [Nat.choose_succ_succ]; simp [Nat.add_comm]
      have h4 := Nat.choose_succ_right_eq (2 * (m + 1)) m
      have h3 : 2 * (m + 1) - m = m + 2 := by omega
      rw [h3] at h4
      have hle : Nat.choose (2 * (m + 1)) m ≤ Nat.choose (2 * (m + 1)) (m + 1) := by nlinarith
      have hdiff : 2 * Nat.choose (2 * (m + 1)) (m + 1) - Nat.choose (2 * (m + 1) + 1) (m + 1) =
          Nat.choose (2 * (m + 1)) (m + 1) - Nat.choose (2 * (m + 1)) m := by omega
      refine ⟨?_, by omega⟩
      rw [hdiff, Nat.mul_sub_left_distrib]
      have hmul : (m + 2) * Nat.choose (2 * (m + 1)) m = (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) := by
        nlinarith
      have hmul2 : (m + 1 + 1) * Nat.choose (2 * (m + 1)) (m + 1) =
          (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) + Nat.choose (2 * (m + 1)) (m + 1) := by ring
      have hmul3 : (m + 1 + 1) * Nat.choose (2 * (m + 1)) m =
          (m + 2) * Nat.choose (2 * (m + 1)) m := by ring
      omega
  have hge_all : ∀ n, 3 ≤ n → (n + 1) * 5 ≤ Nat.choose (2 * n) n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ q hq ih =>
      have hstep : (q + 1) * Nat.choose (2 * (q + 1)) (q + 1) =
          2 * (2 * q + 1) * Nat.choose (2 * q) q := by
        have h1 : Nat.choose (2 * (q + 1)) (q + 1) =
            2 * Nat.choose (2 * q + 1) q := choose_two_mul_eq (q + 1) (by omega)
        have h2 := Nat.choose_succ_right_eq (2 * q) q
        have h3' : 2 * q - q = q := by omega
        rw [h3'] at h2
        have hrec : Nat.choose (2 * q + 1) (q + 1) =
            Nat.choose (2 * q) q + Nat.choose (2 * q) (q + 1) := by
          rw [Nat.choose_succ_succ]
        have hsym : Nat.choose (2 * q + 1) (q + 1) = Nat.choose (2 * q + 1) q := by
          have := Nat.choose_symm (n := 2 * q + 1) (k := q) (by omega)
          rw [show 2 * q + 1 - q = q + 1 by omega] at this; exact this
        nlinarith
      nlinarith
  obtain ⟨hcat, hpos⟩ := hcat_pos p
  split_ifs with h3 h2
  · have hge : (p + 1) * 5 ≤ Nat.choose (2 * p) p := hge_all p h3
    have hdiv : 5 ≤ 2 * Nat.choose (2 * p) p - Nat.choose (2 * p + 1) p :=
      Nat.le_of_mul_le_mul_left (hcat.symm ▸ hge) (by omega)
    omega
  · subst h2; decide
  · have hge1 : (p + 1) * 1 ≤ Nat.choose (2 * p) p := by
      have : p = 0 ∨ p = 1 := by omega
      rcases this with rfl | rfl <;> decide
    have hdiv : 1 ≤ 2 * Nat.choose (2 * p) p - Nat.choose (2 * p + 1) p :=
      Nat.le_of_mul_le_mul_left (hcat.symm ▸ hge1) (by omega)
    omega

private def pen (d : Nat) : Nat :=
  if 4 ≤ d then 2 * d else if d = 3 then 3 else 0

private lemma g_step_two (t k : Nat) (ht : 6 ≤ t) (hk : k + 2 ≤ t - 2)
    (hne : ¬ (t = 6 ∧ k + 2 = 3)) :
    2 ^ k * Nat.choose (t - k) ((t - k) / 2) + pen (t - k) ≤
    2 ^ (k + 2) * Nat.choose (t - (k + 2)) ((t - (k + 2)) / 2) + pen (t - (k + 2)) := by
  set d := t - k
  have hd4 : 4 ≤ d := by omega
  have hsub : t - (k + 2) = d - 2 := by omega
  rw [hsub]
  by_cases he : d % 2 = 0
  · obtain ⟨p, hp⟩ : ∃ p, d = 2 * p := ⟨d / 2, by omega⟩
    have hp2 : 2 ≤ p := by omega
    rw [hp]
    have h1 : (2 * p) / 2 = p := by omega
    have h2 : (2 * p - 2) / 2 = p - 1 := by omega
    rw [h1, h2]
    have hEq1 : Nat.choose (2 * p) p = 2 * Nat.choose (2 * p - 1) (p - 1) :=
      choose_two_mul_eq p (by omega)
    have hEq2 : 2 * p - 1 = 2 * (p - 1) + 1 := by omega
    have hEq3 : 2 * p - 2 = 2 * (p - 1) := by omega
    rw [hEq1, hEq2, hEq3]
    have hcat := catalan_step_ge (p - 1)
    have hpow : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    by_cases hp3 : 3 ≤ p
    · have hpen1 : pen (2 * p) = 4 * p := by unfold pen; split_ifs <;> omega
      have hpen2 : pen (2 * (p - 1)) = 4 * p - 4 := by unfold pen; split_ifs <;> omega
      rw [hpen1, hpen2, hpow]
      have hcat' : 2 * Nat.choose (2 * (p - 1)) (p - 1) ≥ Nat.choose (2 * (p - 1) + 1) (p - 1) + 2 := by
        split_ifs at hcat <;> omega
      have hm1 : 2 ^ k * (4 * Nat.choose (2 * (p - 1)) (p - 1)) ≥ 2 ^ k * (2 * Nat.choose (2 * (p - 1) + 1) (p - 1) + 4) :=
        Nat.mul_le_mul_left _ (by omega)
      have hm2 : 4 * 2 ^ k * Nat.choose (2 * (p - 1)) (p - 1) = 2 ^ k * (4 * Nat.choose (2 * (p - 1)) (p - 1)) := by ring
      have hm3 : 2 ^ k * (2 * Nat.choose (2 * (p - 1) + 1) (p - 1) + 4) = 2 ^ k * (2 * Nat.choose (2 * (p - 1) + 1) (p - 1)) + 4 * 2 ^ k := by ring
      omega
    · have hp_eq : p = 2 := by omega
      subst hp_eq
      have hpen1 : pen 4 = 8 := by decide
      have hpen2 : pen 2 = 0 := by decide
      rw [show 2 * 2 = 4 by rfl, show 2 * (2 - 1) = 2 by rfl, show 2 * (2 - 1) + 1 = 3 by rfl,
          show 2 - 1 = 1 by rfl, hpen1, hpen2, hpow]
      have hk2 : 2 ≤ k := by omega
      have h2k : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk2
      have hc3 : Nat.choose 3 1 = 3 := by decide
      have hc2 : Nat.choose 2 1 = 2 := by decide
      rw [hc3, hc2]
      omega
  · obtain ⟨p, hp⟩ : ∃ p, d = 2 * p + 1 := ⟨d / 2, by omega⟩
    have hp2 : 2 ≤ p := by omega
    rw [hp]
    have h1 : (2 * p + 1) / 2 = p := by omega
    have h2 : (2 * p + 1 - 2) / 2 = p - 1 := by omega
    have h3 : 2 * p + 1 - 2 = 2 * p - 1 := by omega
    rw [h1, h2, h3]
    have hEq1 : Nat.choose (2 * p) p = 2 * Nat.choose (2 * p - 1) (p - 1) :=
      choose_two_mul_eq p (by omega)
    have hcat := catalan_step_ge p
    have hpow : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    by_cases hp3 : 3 ≤ p
    · have hpen1 : pen (2 * p + 1) = 4 * p + 2 := by unfold pen; split_ifs <;> omega
      have hpen2 : pen (2 * p - 1) = 4 * p - 2 := by unfold pen; split_ifs <;> omega
      rw [hpen1, hpen2, hpow]
      have hcat' : 2 * Nat.choose (2 * p) p ≥ Nat.choose (2 * p + 1) p + 5 := by
        rw [if_pos hp3] at hcat; exact hcat
      have hm1 : 2 ^ k * (4 * Nat.choose (2 * p - 1) (p - 1)) ≥ 2 ^ k * (Nat.choose (2 * p + 1) p + 5) :=
        Nat.mul_le_mul_left _ (by omega)
      have hm2 : 4 * 2 ^ k * Nat.choose (2 * p - 1) (p - 1) = 2 ^ k * (4 * Nat.choose (2 * p - 1) (p - 1)) := by ring
      have hm3 : 2 ^ k * (Nat.choose (2 * p + 1) p + 5) = 2 ^ k * Nat.choose (2 * p + 1) p + 5 * 2 ^ k := by ring
      omega
    · have hp_eq : p = 2 := by omega
      subst hp_eq
      have hpen1 : pen 5 = 10 := by decide
      have hpen2 : pen 3 = 3 := by decide
      rw [show 2 * 2 + 1 = 5 by rfl, show 2 * 2 - 1 = 3 by rfl,
          show 2 - 1 = 1 by rfl, hpen1, hpen2, hpow]
      have hk2 : 2 ≤ k := by omega
      have h2k : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk2
      have hc5 : Nat.choose 5 2 = 10 := by decide
      have hc3 : Nat.choose 3 1 = 3 := by decide
      rw [hc5, hc3]
      omega

private lemma g_ge_base (t k : Nat) (ht : 6 ≤ t) (hk : k ≤ t - 2) (hne : ¬ (t = 6 ∧ k = 3)) :
    Nat.choose t (t / 2) + 2 * t - (if t % 2 = 0 then 2 else 0) ≤
    2 ^ k * Nat.choose (t - k) ((t - k) / 2) + pen (t - k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp only [pow_zero, one_mul, Nat.sub_zero]
      have hpen : pen t = 2 * t := by unfold pen; split_ifs <;> omega
      rw [hpen]; split_ifs <;> omega
    · by_cases hk1 : k = 1
      · subst hk1
        simp only [pow_one]
        have hpen : pen (t - 1) = 2 * (t - 1) := by unfold pen; split_ifs <;> omega
        rw [hpen]
        by_cases he : t % 2 = 0
        · obtain ⟨p, rfl⟩ : ∃ p, t = 2 * p := ⟨t / 2, by omega⟩
          have hp3 : 3 ≤ p := by omega
          rw [if_pos he]
          have h1 : (2 * p) / 2 = p := by omega
          have h2 : (2 * p - 1) / 2 = p - 1 := by omega
          rw [h1, h2, choose_two_mul_eq p (by omega)]
          omega
        · obtain ⟨p, rfl⟩ : ∃ p, t = 2 * p + 1 := ⟨t / 2, by omega⟩
          have hp3 : 3 ≤ p := by omega
          rw [if_neg he]
          have h1 : (2 * p + 1) / 2 = p := by omega
          have h2 : (2 * p + 1 - 1) = 2 * p := by omega
          have h3 : (2 * p) / 2 = p := by omega
          rw [h1, h2, h3]
          have hcat := catalan_step_ge p
          rw [if_pos hp3] at hcat
          omega
      · have hk2 : 2 ≤ k := by omega
        have hne_prev : ¬ (t = 6 ∧ k - 2 = 3) := by omega
        have hprev := ih (k - 2) (by omega) (by omega) hne_prev
        have hstep := g_step_two t (k - 2) ht (by omega) (by omega)
        have heqk : k - 2 + 2 = k := by omega
        rw [heqk] at hstep
        exact le_trans hprev hstep

private lemma card_subsets_diff_card {t : Nat} (T : Finset (Fin t)) (j : Nat) :
    ((Finset.univ : Finset (Finset (Fin t))).filter (fun X => (X \ T).card = j)).card =
    2 ^ T.card * Nat.choose (t - T.card) j := by
  let R := Finset.univ \ T
  have hRcard : R.card = t - T.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin]
  have hbij :
      ((Finset.univ : Finset (Finset (Fin t))).filter (fun X => (X \ T).card = j)).card =
      (T.powerset ×ˢ R.powersetCard j).card := by
    refine Finset.card_bij (fun X _ => (X ∩ T, X \ T)) ?_ ?_ ?_
    · intro X hX
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powersetCard]
      refine ⟨Finset.inter_subset_right, ?_, hX⟩
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨Finset.mem_univ _, hx.2⟩
    · intro X _ Y _ hXY
      simp only [Prod.mk.injEq] at hXY
      ext x
      by_cases hx : x ∈ T
      · have h1 : x ∈ X ∩ T ↔ x ∈ Y ∩ T := by rw [hXY.1]
        simp only [Finset.mem_inter, hx, and_true] at h1
        exact h1
      · have h2 : x ∈ X \ T ↔ x ∈ Y \ T := by rw [hXY.2]
        simp only [Finset.mem_sdiff, hx, not_false_eq_true, and_true] at h2
        exact h2
    · intro p hp
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powersetCard] at hp
      refine ⟨p.1 ∪ p.2, ?_, ?_⟩
      · have hdisj : Disjoint p.1 p.2 := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact (Finset.mem_sdiff.mp (hp.2.1 hx2)).2 (hp.1 hx1)
        have hsdiff : (p.1 ∪ p.2) \ T = p.2 := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨h1 | h2, hnt⟩
            · exact absurd (hp.1 h1) hnt
            · exact h2
          · intro h2
            exact ⟨Or.inr h2, (Finset.mem_sdiff.mp (hp.2.1 h2)).2⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsdiff, hp.2.2]
      · have hinter : (p.1 ∪ p.2) ∩ T = p.1 := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨h1 | h2, ht'⟩
            · exact h1
            · exact absurd ht' (Finset.mem_sdiff.mp (hp.2.1 h2)).2
          · intro h1; exact ⟨Or.inl h1, hp.1 h1⟩
        have hsdiff : (p.1 ∪ p.2) \ T = p.2 := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨h1 | h2, hnt⟩
            · exact absurd (hp.1 h1) hnt
            · exact h2
          · intro h2
            exact ⟨Or.inr h2, (Finset.mem_sdiff.mp (hp.2.1 h2)).2⟩
        exact Prod.ext hinter hsdiff
  rw [hbij, Finset.card_product, Finset.card_powerset, Finset.card_powersetCard, hRcard]

private lemma upper_bound_t6_k3
    {m : Nat} (f : Fin m × Bool → Finset (Fin 6))
    (hinj : Function.Injective f)
    (hne : ∀ a, (f a).Nonempty)
    (hpair : ∀ i, Disjoint (f (i, false)) (f (i, true)) ∧ f (i, false) ∪ f (i, true) ≠ Finset.univ)
    (hexcl : ∀ a i, let u := f (i, false) ∪ f (i, true); f a ≠ u ∧ f a ≠ Finset.univ \ u)
    (T : Finset (Fin 6)) (hTcard : T.card = 3)
    (hTdc : ∀ Q ⊆ T, Q.Nonempty → Q ∈ Finset.univ.image f)
    (hTmax : ∀ z ∈ Finset.univ \ T, ∃ Q ⊆ insert z T, Q.Nonempty ∧ Q ∉ Finset.univ.image f) :
    m ≤ 16 := by
  classical
  set F := Finset.univ.image f
  set R := Finset.univ \ T
  have hRcard : R.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin, hTcard]
  have hj_le : ∀ i : Fin m, (f (i, false) \ T).card + (f (i, true) \ T).card ≤ 2 := by
    intro i
    set u := f (i, false) ∪ f (i, true)
    have hdisj : Disjoint (f (i, false) \ T) (f (i, true) \ T) :=
      Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset (hpair i).1
    have hun : (f (i, false) \ T) ∪ (f (i, true) \ T) = u \ T := by
      ext x; simp [u]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hun]
    set Q := T \ u
    by_cases hQ : Q.Nonempty
    · have hQF : Q ∈ F := hTdc Q Finset.sdiff_subset hQ
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hQF
      have hne_u : u ≠ Finset.univ \ Q := by
        intro heq
        have hcomp : Finset.univ \ u = Q := by
          rw [heq]; ext x; simp
        exact (hexcl a i).2 (ha.trans hcomp.symm)
      have hsub_u : u ⊆ Finset.univ \ Q := by
        intro x hx; simp only [Q, Finset.mem_sdiff, Finset.mem_univ, true_and, not_and, not_not]
        intro _; exact hx
      have hlt_u : u.card < (Finset.univ \ Q).card :=
        Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub_u, hne_u⟩)
      have hcard_c : (Finset.univ \ Q).card = 6 - Q.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ Q), Finset.card_univ, Fintype.card_fin]
      have huT : (u ∩ T).card + Q.card = 3 := by
        have h1 : (u ∩ T) ∪ Q = T := by ext x; simp [Q]; tauto
        have h2 : Disjoint (u ∩ T) Q := by rw [Finset.disjoint_left]; intro x h1 h2; simp [Q] at h1 h2; exact h2.2 h1.1
        rw [← Finset.card_union_of_disjoint h2, h1, hTcard]
      have hu_sp : (u \ T).card + (u ∩ T).card = u.card := Finset.card_sdiff_add_card_inter u T
      omega
    · have hQe : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hQ
      have hTu : T ⊆ u := Finset.sdiff_eq_empty_iff_subset.mp hQe
      have huc : u.card < 6 := by
        have h1 := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ u, (hpair i).2⟩)
        simpa using h1
      have hTle : T.card ≤ u.card := Finset.card_le_card hTu
      have hsp : (u \ T).card + T.card = u.card := by
        rw [Finset.card_sdiff_of_subset hTu]; omega
      omega
  have hcard_le4 : ∀ a, (f a).card ≤ 4 := by
    intro ⟨i, b⟩
    have hlt : (f (i, false) ∪ f (i, true)).card < 6 := by
      have := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, (hpair i).2⟩)
      simpa using this
    rw [Finset.card_union_of_disjoint (hpair i).1] at hlt
    have h1 := Finset.card_pos.mpr (hne (i, false))
    have h2 := Finset.card_pos.mpr (hne (i, true))
    cases b <;> omega
  let w : Finset (Fin 6) → Nat := fun X =>
    if (X \ T).card = 0 then 2 else if (X \ T).card = 1 then 1 else 0
  have hpair_w : ∀ i : Fin m, 2 ≤ w (f (i, false)) + w (f (i, true)) := by
    intro i; have := hj_le i; dsimp only [w]; split_ifs <;> omega
  let J1 := (Finset.univ : Finset (Finset (Fin 6))).filter (fun X => (X \ T).card = 1)
  have hJ1card : J1.card = 24 := by
    have := card_subsets_diff_card T 1
    rw [hTcard] at this
    simpa [J1] using this
  let J0 := (Finset.univ : Finset (Finset (Fin 6))).filter (fun X => (X \ T).card = 0)
  have hJ0card : J0.card = 8 := by
    have := card_subsets_diff_card T 0
    rw [hTcard] at this
    simpa [J0] using this
  let excess := ∑ i : Fin m, (w (f (i, false)) + w (f (i, true)) - 2)
  have hF_sum : 2 * m + excess = ∑ X ∈ F, w X := by
    have hF_bij : ∑ X ∈ F, w X = ∑ a : Fin m × Bool, w (f a) :=
      Finset.sum_image (fun a _ b _ h => hinj h)
    rw [hF_bij, Fintype.sum_prod_type]
    have hpair_sum : ∀ i : Fin m, (∑ b : Bool, w (f (i, b))) =
        2 + (w (f (i, false)) + w (f (i, true)) - 2) := by
      intro i; have := hpair_w i; simp; omega
    simp_rw [hpair_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    dsimp only [excess]; ring
  have hF_le : ∑ X ∈ F, w X + (J1 \ F).card ≤ 38 := by
    have hdisj01 : Disjoint (F ∩ J0) (F ∩ J1) := by
      rw [Finset.disjoint_left]; intro X h1 h2
      have h1' := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
      have h2' := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
      omega
    have hsumF : ∑ X ∈ F, w X = 2 * (F ∩ J0).card + (F ∩ J1).card := by
      have hsplit : ∑ X ∈ F, w X = ∑ X ∈ (F ∩ J0) ∪ (F ∩ J1), w X := by
        refine (Finset.sum_subset ?_ ?_).symm
        · exact Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
        · intro X hXF hnot
          simp only [Finset.mem_union, Finset.mem_inter, hXF, true_and, J0, J1,
            Finset.mem_filter, Finset.mem_univ] at hnot
          push_neg at hnot
          dsimp only [w]; rw [if_neg hnot.1, if_neg hnot.2]
      rw [hsplit, Finset.sum_union hdisj01]
      have h0 : ∑ X ∈ F ∩ J0, w X = 2 * (F ∩ J0).card := by
        have : ∑ X ∈ F ∩ J0, w X = ∑ _X ∈ F ∩ J0, 2 :=
          Finset.sum_congr rfl fun X hX => by
            have h0' : (X \ T).card = 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hX).2).2
            dsimp only [w]; rw [if_pos h0']
        rw [this, Finset.sum_const, smul_eq_mul]; ring
      have h1 : ∑ X ∈ F ∩ J1, w X = (F ∩ J1).card := by
        have : ∑ X ∈ F ∩ J1, w X = ∑ _X ∈ F ∩ J1, 1 :=
          Finset.sum_congr rfl fun X hX => by
            have h1' : (X \ T).card = 1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hX).2).2
            dsimp only [w]; rw [if_neg (by omega), if_pos h1']
        rw [this, Finset.sum_const, smul_eq_mul, mul_one]
      rw [h0, h1]
    have hJ0_le : (F ∩ J0).card ≤ 7 := by
      have hsub : F ∩ J0 ⊆ J0.erase ∅ := by
        intro X hX
        rw [Finset.mem_erase]
        refine ⟨?_, (Finset.mem_inter.mp hX).2⟩
        intro heq; subst heq
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hX).1
        exact Finset.not_nonempty_empty (ha ▸ hne a)
      have hmem0 : (∅ : Finset (Fin 6)) ∈ J0 := by simp [J0]
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmem0, hJ0card] at this
      exact this
    have hJ1_sp : (F ∩ J1).card + (J1 \ F).card = 24 := by
      rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff, hJ1card]
    omega
  have hbad_set_bound : ∀ (B P : Finset (Finset (Fin 6))), B ⊆ J1 →
      (∀ i : Fin m, ∀ b : Bool, f (i, b) ∈ B →
        (f (i, !b) \ T).card = 1 → f (i, !b) ∈ P) →
      (∀ i : Fin m, ∀ b : Bool, f (i, b) ∈ B → (f (i, !b) \ T).card ≤ 1) →
      B.card ≤ (B \ F).card + P.card + excess := by
    intro B P hBJ1 htoP hle1
    set B_in := B ∩ F
    have hB_sp : B_in.card + (B \ F).card = B.card := by
      rw [Finset.card_inter_add_card_sdiff]
    have hidx : ∀ X ∈ B_in, ∃ i : Fin m, ∃ b : Bool, f (i, b) = X := by
      intro X hX
      obtain ⟨⟨i, b⟩, _, hfa⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hX).2
      exact ⟨i, b, hfa⟩
    choose idxI idxB hidx_eq using hidx
    let B0 := B_in.filter (fun X => if hX : X ∈ B_in then (f (idxI X hX, !(idxB X hX)) \ T).card = 0 else False)
    let B1 := B_in.filter (fun X => if hX : X ∈ B_in then (f (idxI X hX, !(idxB X hX)) \ T).card = 1 else False)
    have hB_un : B_in = B0 ∪ B1 := by
      ext X
      simp only [B0, B1, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hX
        have hX_B : X ∈ B := (Finset.mem_inter.mp hX).1
        have hle := hle1 (idxI X hX) (idxB X hX) (by rw [hidx_eq X hX]; exact hX_B)
        have h01 : (f (idxI X hX, !(idxB X hX)) \ T).card = 0 ∨
                   (f (idxI X hX, !(idxB X hX)) \ T).card = 1 := by omega
        rcases h01 with h0 | h1
        · left; exact ⟨hX, by simp [hX, h0]⟩
        · right; exact ⟨hX, by simp [hX, h1]⟩
      · rintro (⟨hX, _⟩ | ⟨hX, _⟩) <;> exact hX
    have hB_le : B_in.card ≤ B0.card + B1.card := by
      rw [hB_un]; exact Finset.card_union_le _ _
    have hB1_le : B1.card ≤ P.card := by
      refine Finset.card_le_card_of_injOn
        (fun X => if hX : X ∈ B_in then f (idxI X hX, !(idxB X hX)) else ∅) ?_ ?_
      · intro X hX
        have hXin : X ∈ B_in := (Finset.mem_filter.mp hX).1
        have h1 : (f (idxI X hXin, !(idxB X hXin)) \ T).card = 1 := by
          have := (Finset.mem_filter.mp hX).2; simp [hXin] at this; exact this
        simp only [Finset.mem_coe, hXin, ↓reduceDIte]
        exact htoP (idxI X hXin) (idxB X hXin) (by rw [hidx_eq X hXin]; exact (Finset.mem_inter.mp hXin).1) h1
      · intro X hX Y hY hEq
        have hXin : X ∈ B_in := (Finset.mem_filter.mp hX).1
        have hYin : Y ∈ B_in := (Finset.mem_filter.mp hY).1
        simp only [hXin, hYin, ↓reduceDIte] at hEq
        have hpair_eq := hinj hEq
        simp only [Prod.mk.injEq] at hpair_eq
        have hb : idxB X hXin = idxB Y hYin := by
          cases h1 : idxB X hXin <;> cases h2 : idxB Y hYin <;> simp_all
        rw [← hidx_eq X hXin, ← hidx_eq Y hYin, hpair_eq.1, hb]
    have hB0_le : B0.card ≤ excess := by
      by_cases hm0 : m = 0
      · subst hm0
        have hB0e : B0 = ∅ := by
          ext X; simp only [B0, Finset.mem_filter, Finset.notMem_empty, iff_false]
          intro ⟨hXin, _⟩
          exact Fin.elim0 (idxI X hXin)
        rw [hB0e]; exact Nat.zero_le _
      · let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm0⟩
        let g : Finset (Fin 6) → Fin m := fun X => if hX : X ∈ B_in then idxI X hX else i0
        have hg_inj : Set.InjOn g (B0 : Set (Finset (Fin 6))) := by
          intro X hX Y hY hEq
          have hXin : X ∈ B_in := (Finset.mem_filter.mp hX).1
          have hYin : Y ∈ B_in := (Finset.mem_filter.mp hY).1
          simp only [g, hXin, hYin, ↓reduceDIte] at hEq
          have hX1 : (X \ T).card = 1 := (Finset.mem_filter.mp (hBJ1 (Finset.mem_inter.mp hXin).1)).2
          have hY1 : (Y \ T).card = 1 := (Finset.mem_filter.mp (hBJ1 (Finset.mem_inter.mp hYin).1)).2
          have hX0 : (f (idxI X hXin, !(idxB X hXin)) \ T).card = 0 := by
            have := (Finset.mem_filter.mp hX).2; simp only [hXin, ↓reduceDIte] at this; exact this
          have hb_eq : idxB X hXin = idxB Y hYin := by
            by_contra hne'
            have hflip : idxB Y hYin = !(idxB X hXin) := by
              cases h1 : idxB X hXin <;> cases h2 : idxB Y hYin <;> simp_all
            have : Y = f (idxI X hXin, !(idxB X hXin)) := by
              rw [← hidx_eq Y hYin, hEq, hflip]
            rw [this] at hY1; omega
          rw [← hidx_eq X hXin, ← hidx_eq Y hYin, hEq, hb_eq]
        have hg_val : ∀ i ∈ B0.image g, 1 ≤ w (f (i, false)) + w (f (i, true)) - 2 := by
          intro i hi
          obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hi
          have hXin : X ∈ B_in := (Finset.mem_filter.mp hX).1
          simp only [g, hXin, ↓reduceDIte]
          have hX1 : (f (idxI X hXin, idxB X hXin) \ T).card = 1 := by
            rw [hidx_eq X hXin]
            exact (Finset.mem_filter.mp (hBJ1 (Finset.mem_inter.mp hXin).1)).2
          have hX0 : (f (idxI X hXin, !(idxB X hXin)) \ T).card = 0 := by
            have := (Finset.mem_filter.mp hX).2; simp only [hXin, ↓reduceDIte] at this; exact this
          cases hb : idxB X hXin
          · rw [hb] at hX1 hX0
            simp only [Bool.not_false] at hX0
            dsimp only [w]; rw [if_neg (by omega), if_pos hX1, if_pos hX0]
          · rw [hb] at hX1 hX0
            simp only [Bool.not_true] at hX0
            dsimp only [w]; rw [if_pos hX0, if_neg (by omega), if_pos hX1]
        calc B0.card = (B0.image g).card := (Finset.card_image_of_injOn hg_inj).symm
          _ = ∑ _i ∈ B0.image g, 1 := by simp
          _ ≤ ∑ i ∈ B0.image g, (w (f (i, false)) + w (f (i, true)) - 2) := Finset.sum_le_sum hg_val
          _ ≤ excess := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  let SR := R.filter (fun z => ({z} : Finset (Fin 6)) ∈ F)
  have hSR_le : SR.card ≤ 3 := by
    calc SR.card ≤ R.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = 3 := hRcard
  have hTz_partner : ∀ z ∈ R, ∀ i : Fin m, ∀ b : Bool,
      f (i, b) = insert z T →
      ∃ z' ∈ R, z' ≠ z ∧ f (i, !b) = {z'} ∧
        ∃ z'' ∈ R, z'' ≠ z ∧ z'' ≠ z' ∧ ({z''} : Finset (Fin 6)) ∉ F := by
    intro z hz i b hfb
    have hdisj : Disjoint (insert z T) (f (i, !b)) := by
      rw [← hfb]; cases b
      · exact (hpair i).1
      · exact (hpair i).1.symm
    have hcard_Tz : (insert z T).card = 4 := by
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hz).2, hTcard]
    have hun_lt : (insert z T ∪ f (i, !b)).card < 6 := by
      have hu_eq : insert z T ∪ f (i, !b) = f (i, false) ∪ f (i, true) := by
        rw [← hfb]; cases b <;> simp [Finset.union_comm]
      rw [hu_eq]
      have := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, (hpair i).2⟩)
      simpa using this
    rw [Finset.card_union_of_disjoint hdisj, hcard_Tz] at hun_lt
    have hpos : 0 < (f (i, !b)).card := Finset.card_pos.mpr (hne (i, !b))
    have hcard1 : (f (i, !b)).card = 1 := by omega
    obtain ⟨z', hz'⟩ := Finset.card_eq_one.mp hcard1
    have hz'_ni : z' ∉ insert z T := by
      intro hm; exact Finset.disjoint_left.mp hdisj hm (by rw [hz']; simp)
    have hz'R : z' ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => hz'_ni (Finset.mem_insert_of_mem hm)⟩
    have hz'_ne : z' ≠ z := fun heq => hz'_ni (heq ▸ Finset.mem_insert_self z T)
    have hR3 : ((R.erase z).erase z').card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz'_ne, hz'R⟩),
          Finset.card_erase_of_mem hz, hRcard]
    obtain ⟨z'', hz''⟩ := Finset.card_pos.mp (by omega : 0 < ((R.erase z).erase z').card)
    have hz''_ne2 : z'' ≠ z' := (Finset.mem_erase.mp hz'').1
    have hz''_er1 : z'' ∈ R.erase z := (Finset.mem_erase.mp hz'').2
    have hz''_ne1 : z'' ≠ z := (Finset.mem_erase.mp hz''_er1).1
    have hz''R : z'' ∈ R := (Finset.mem_erase.mp hz''_er1).2
    have hcomp : Finset.univ \ (f (i, false) ∪ f (i, true)) = {z''} := by
      have hu_eq : f (i, false) ∪ f (i, true) = insert z' (insert z T) := by
        cases b
        · simp only [Bool.not_false] at hz'; rw [hfb, hz']; ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
        · simp only [Bool.not_true] at hz'; rw [hfb, hz']; ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      rw [hu_eq]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      constructor
      · intro ⟨h1, h2, h3⟩
        have hxR : x ∈ (R.erase z).erase z' :=
          Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h3⟩⟩⟩
        exact Finset.card_le_one.mp (le_of_eq hR3) x hxR z'' hz''
      · rintro rfl
        exact ⟨hz''_ne2, hz''_ne1, (Finset.mem_sdiff.mp hz''R).2⟩
    have hni : ({z''} : Finset (Fin 6)) ∉ F := by
      intro hm
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hm
      exact (hexcl a i).2 (ha.trans hcomp.symm)
    exact ⟨z', hz'R, hz'_ne, hz', z'', hz''R, hz''_ne1, hz''_ne2, hni⟩
  have hSR_cases : SR.card = 0 ∨ SR.card = 1 ∨ SR.card = 2 ∨ SR.card = 3 := by omega
  rcases hSR_cases with hc0 | hc1 | hc2 | hc3
  ·
    have hsub : (R.image (fun z => ({z} : Finset (Fin 6))) ∪ R.image (fun z => insert z T)) ⊆ J1 \ F := by
      intro X hX
      rw [Finset.mem_union] at hX
      rcases hX with h1 | h2
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h1
        rw [Finset.mem_sdiff]
        refine ⟨?_, ?_⟩
        · simp only [J1, Finset.mem_filter, Finset.mem_univ, true_and]
          have hnz : z ∉ T := (Finset.mem_sdiff.mp hz).2
          have : ({z} : Finset (Fin 6)) \ T = {z} := by ext x; simp; intro rfl; exact hnz
          rw [this]; simp
        · intro hmem
          have : z ∈ SR := Finset.mem_filter.mpr ⟨hz, hmem⟩
          have := Finset.card_pos.mpr ⟨z, this⟩
          omega
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h2
        rw [Finset.mem_sdiff]
        refine ⟨?_, ?_⟩
        · simp only [J1, Finset.mem_filter, Finset.mem_univ, true_and]
          have hnz : z ∉ T := (Finset.mem_sdiff.mp hz).2
          have : insert z T \ T = {z} := by ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right h2, by rintro rfl; exact ⟨Or.inl rfl, hnz⟩⟩
          rw [this]; simp
        · intro hmem
          obtain ⟨⟨i, b⟩, _, hfb⟩ := Finset.mem_image.mp hmem
          obtain ⟨z', hz'R, _, hz'eq, _, _, _, _, _⟩ := hTz_partner z hz i b hfb
          have hz'F : ({z'} : Finset (Fin 6)) ∈ F := hz'eq ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)
          have : z' ∈ SR := Finset.mem_filter.mpr ⟨hz'R, hz'F⟩
          have := Finset.card_pos.mpr ⟨z', this⟩
          omega
    have hdisj : Disjoint (R.image (fun z => ({z} : Finset (Fin 6)))) (R.image (fun z => insert z T)) := by
      rw [Finset.disjoint_left]
      intro X h1 h2
      obtain ⟨z1, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨z2, hz2, heq⟩ := Finset.mem_image.mp h2
      have hcard1 : (insert z2 T).card = 4 := by
        rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hz2).2, hTcard]
      have hcard2 : ({z1} : Finset (Fin 6)).card = 1 := Finset.card_singleton z1
      rw [heq] at hcard1; omega
    have hcard_u : (R.image (fun z => ({z} : Finset (Fin 6))) ∪ R.image (fun z => insert z T)).card = 6 := by
      rw [Finset.card_union_of_disjoint hdisj]
      have h1 : (R.image (fun z => ({z} : Finset (Fin 6)))).card = 3 := by
        rw [Finset.card_image_of_injective _ Finset.singleton_injective, hRcard]
      have h2 : (R.image (fun z => insert z T)).card = 3 := by
        rw [Finset.card_image_of_injOn]
        · exact hRcard
        · intro a ha b hb hab
          have ha' : a ∉ T := (Finset.mem_sdiff.mp ha).2
          have hb' : b ∉ T := (Finset.mem_sdiff.mp hb).2
          dsimp only at hab
          have : a ∈ insert b T := hab ▸ Finset.mem_insert_self a T
          rcases Finset.mem_insert.mp this with rfl | hm
          · rfl
          · exact absurd hm ha'
      omega
    have hmiss6 : 6 ≤ (J1 \ F).card := calc 6 = (R.image (fun z => ({z} : Finset (Fin 6))) ∪ R.image (fun z => insert z T)).card := hcard_u.symm
      _ ≤ (J1 \ F).card := Finset.card_le_card hsub
    omega
  ·
    obtain ⟨z0, hSR_eq⟩ := Finset.card_eq_one.mp hc1
    have hz0_SR : z0 ∈ SR := by rw [hSR_eq]; simp
    have hz0R : z0 ∈ R := (Finset.mem_filter.mp hz0_SR).1
    have hz0F : ({z0} : Finset (Fin 6)) ∈ F := (Finset.mem_filter.mp hz0_SR).2
    have hR_er : (R.erase z0).card = 2 := by rw [Finset.card_erase_of_mem hz0R, hRcard]
    let R2 := R.erase z0
    have hni_R2 : ∀ z ∈ R2, ({z} : Finset (Fin 6)) ∉ F := by
      intro z hz hmem
      have hzR : z ∈ R := Finset.mem_of_mem_erase hz
      have hzne : z ≠ z0 := Finset.ne_of_mem_erase hz
      have : z ∈ SR := Finset.mem_filter.mpr ⟨hzR, hmem⟩
      rw [hSR_eq, Finset.mem_singleton] at this
      exact hzne this
    let B := R2.image (fun z => insert z T) ∪
      (R2 ×ˢ T).image (fun p => insert p.1 (T.erase p.2))
    let P := insert ({z0} : Finset (Fin 6)) (T.image (fun x => ({x, z0} : Finset (Fin 6))))
    let D := insert (insert z0 T) (R2.image (fun z => ({z} : Finset (Fin 6))))
    have hBJ1 : B ⊆ J1 := by
      intro X hX
      simp only [B, J1, Finset.mem_union, Finset.mem_image, Finset.mem_product,
        Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
      rcases hX with ⟨z, hz, rfl⟩ | ⟨⟨z, x⟩, ⟨hz, _⟩, rfl⟩
      · have hnz : z ∉ T := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hz)).2
        have : insert z T \ T = {z} := by ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right h2, by rintro rfl; exact ⟨Or.inl rfl, hnz⟩⟩
        rw [this]; simp
      · have hnz : z ∉ T := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hz)).2
        have : insert z (T.erase x) \ T = {z} := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | ⟨_, hyT⟩, hnt⟩
            · rfl
            · exact absurd hyT hnt
          · rintro rfl; exact ⟨Or.inl rfl, hnz⟩
        rw [this]; simp
    have hB_card : B.card = 8 := by
      have hdisj : Disjoint (R2.image (fun z => insert z T))
          ((R2 ×ˢ T).image (fun p => insert p.1 (T.erase p.2))) := by
        rw [Finset.disjoint_left]
        intro X h1 h2
        obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨⟨z2, x⟩, hp2, heq⟩ := Finset.mem_image.mp h2
        obtain ⟨hz2, hx⟩ := Finset.mem_product.mp hp2
        have hnz1 : z1 ∉ T := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hz1)).2
        have hnz2 : z2 ∉ T := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hz2)).2
        have hc1 : (insert z1 T).card = 4 := by rw [Finset.card_insert_of_notMem hnz1, hTcard]
        have hc2 : (insert z2 (T.erase x)).card = 3 := by
          rw [Finset.card_insert_of_notMem (fun hm => hnz2 (Finset.mem_of_mem_erase hm)),
              Finset.card_erase_of_mem hx, hTcard]
        dsimp only at heq; rw [heq] at hc2; omega
      rw [Finset.card_union_of_disjoint hdisj]
      have h1 : (R2.image (fun z => insert z T)).card = 2 := by
        rw [Finset.card_image_of_injOn]
        · exact hR_er
        · intro a ha b hb hab
          have ha' : a ∉ T := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase ha)).2
          dsimp only at hab
          have : a ∈ insert b T := hab ▸ Finset.mem_insert_self a T
          rcases Finset.mem_insert.mp this with rfl | hm
          · rfl
          · exact absurd hm ha'
      have h2 : ((R2 ×ˢ T).image (fun p => insert p.1 (T.erase p.2))).card = 6 := by
        rw [Finset.card_image_of_injOn]
        · rw [Finset.card_product, hR_er, hTcard]
        · intro ⟨z1, x1⟩ h1' ⟨z2, x2⟩ h2' heq
          have hz1 : z1 ∈ R2 := (Finset.mem_product.mp h1').1
          have hx1 : x1 ∈ T := (Finset.mem_product.mp h1').2
          have hz2 : z2 ∈ R2 := (Finset.mem_product.mp h2').1
          have hx2 : x2 ∈ T := (Finset.mem_product.mp h2').2
          have hnz1 : z1 ∉ T := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hz1)).2
          have hnz2 : z2 ∉ T := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hz2)).2
          have hzeq : z1 = z2 := by
            dsimp only at heq
            have : z1 ∈ insert z2 (T.erase x2) := heq ▸ Finset.mem_insert_self z1 _
            rcases Finset.mem_insert.mp this with rfl | hm
            · rfl
            · exact absurd (Finset.mem_of_mem_erase hm) hnz1
          subst hzeq
          have hxeq : x1 = x2 := by
            by_contra hne'
            have : x1 ∈ insert z1 (T.erase x2) := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne', hx1⟩)
            dsimp only at heq; rw [← heq] at this
            rcases Finset.mem_insert.mp this with rfl | hm
            · exact hnz1 hx1
            · exact (Finset.mem_erase.mp hm).1 rfl
          subst hxeq; rfl
      omega
    have hP_card : P.card ≤ 4 := by
      calc P.card ≤ (T.image (fun x => ({x, z0} : Finset (Fin 6)))).card + 1 := Finset.card_insert_le _ _
        _ ≤ T.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = 4 := by omega
    have hD_sub : D ⊆ J1 \ F := by
      intro X hX
      simp only [D, Finset.mem_insert, Finset.mem_image] at hX
      rw [Finset.mem_sdiff]
      rcases hX with rfl | ⟨z, hz, rfl⟩
      · refine ⟨?_, ?_⟩
        · simp only [J1, Finset.mem_filter, Finset.mem_univ, true_and]
          have hnz : z0 ∉ T := (Finset.mem_sdiff.mp hz0R).2
          have : insert z0 T \ T = {z0} := by ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right h2, by rintro rfl; exact ⟨Or.inl rfl, hnz⟩⟩
          rw [this]; simp
        · intro hm
          obtain ⟨⟨i, b⟩, _, hfb⟩ := Finset.mem_image.mp hm
          obtain ⟨z', hz'R, hz'_ne, hz'eq, _, _, _, _, _⟩ := hTz_partner z0 hz0R i b hfb
          have hz'R2 : z' ∈ R2 := Finset.mem_erase.mpr ⟨hz'_ne, hz'R⟩
          exact hni_R2 z' hz'R2 (hz'eq ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
      · refine ⟨?_, hni_R2 z hz⟩
        simp only [J1, Finset.mem_filter, Finset.mem_univ, true_and]
        have hnz : z ∉ T := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hz)).2
        have : ({z} : Finset (Fin 6)) \ T = {z} := by ext y; simp; intro rfl; exact hnz
        rw [this]; simp
    have hD_card : D.card = 3 := by
      have hni : insert z0 T ∉ R2.image (fun z => ({z} : Finset (Fin 6))) := by
        intro hm
        obtain ⟨z, _, heq⟩ := Finset.mem_image.mp hm
        have hc1 : (insert z0 T).card = 4 := by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hz0R).2, hTcard]
        have hc2 : ({z} : Finset (Fin 6)).card = 1 := Finset.card_singleton z
        rw [← heq] at hc1; omega
      rw [Finset.card_insert_of_notMem hni, Finset.card_image_of_injective _ Finset.singleton_injective, hR_er]
    have hDB_disj : Disjoint D B := by
      rw [Finset.disjoint_left]
      intro X hXD hXB
      simp only [D, Finset.mem_insert, Finset.mem_image] at hXD
      simp only [B, Finset.mem_union, Finset.mem_image, Finset.mem_product] at hXB
      rcases hXD with rfl | ⟨z, hz, rfl⟩
      · rcases hXB with ⟨z2, hz2, heq⟩ | ⟨⟨z2, x⟩, ⟨hz2, hx⟩, heq⟩
        · have hnz0 : z0 ∉ T := (Finset.mem_sdiff.mp hz0R).2
          have : z0 ∈ insert z2 T := heq ▸ Finset.mem_insert_self z0 T
          rcases Finset.mem_insert.mp this with rfl | hm
          · exact (Finset.mem_erase.mp hz2).1 rfl
          · exact hnz0 hm
        · have hc1 : (insert z0 T).card = 4 := by
            rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hz0R).2, hTcard]
          have hnz2 : z2 ∉ T := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hz2)).2
          have hc2 : (insert z2 (T.erase x)).card = 3 := by
            rw [Finset.card_insert_of_notMem (fun hm => hnz2 (Finset.mem_of_mem_erase hm)),
                Finset.card_erase_of_mem hx, hTcard]
          dsimp only at heq; rw [heq] at hc2; omega
      · have hc0 : ({z} : Finset (Fin 6)).card = 1 := Finset.card_singleton z
        rcases hXB with ⟨z2, hz2, heq⟩ | ⟨⟨z2, x⟩, ⟨hz2, hx⟩, heq⟩
        · have hnz2 : z2 ∉ T := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hz2)).2
          have hc1 : (insert z2 T).card = 4 := by rw [Finset.card_insert_of_notMem hnz2, hTcard]
          rw [heq] at hc1; omega
        · have hnz2 : z2 ∉ T := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hz2)).2
          have hc2 : (insert z2 (T.erase x)).card = 3 := by
            rw [Finset.card_insert_of_notMem (fun hm => hnz2 (Finset.mem_of_mem_erase hm)),
                Finset.card_erase_of_mem hx, hTcard]
          rw [heq] at hc2; omega
    have hB_le1 : ∀ i : Fin m, ∀ b : Bool, f (i, b) ∈ B → (f (i, !b) \ T).card ≤ 1 := by
      intro i b hfb
      have hj := hj_le i
      have h1 : (f (i, b) \ T).card = 1 := (Finset.mem_filter.mp (hBJ1 hfb)).2
      cases b <;> (simp only [Bool.not_false, Bool.not_true] at *; omega)
    have hB_toP : ∀ i : Fin m, ∀ b : Bool, f (i, b) ∈ B →
        (f (i, !b) \ T).card = 1 → f (i, !b) ∈ P := by
      intro i b hfb hj1
      have hdisj : Disjoint (f (i, b)) (f (i, !b)) := by
        cases b
        · exact (hpair i).1
        · exact (hpair i).1.symm
      simp only [B, Finset.mem_union, Finset.mem_image, Finset.mem_product] at hfb
      rcases hfb with ⟨z, hz, heq⟩ | ⟨⟨z, x⟩, ⟨hz, hx⟩, heq⟩
      · obtain ⟨z', hz'R, hz'_ne, hz'eq, _, _, _, _, _⟩ := hTz_partner z (Finset.mem_of_mem_erase hz) i b heq.symm
        have hz'0 : z' = z0 := by
          by_contra hne'
          exact hni_R2 z' (Finset.mem_erase.mpr ⟨hne', hz'R⟩)
            (hz'eq ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
        rw [hz'eq, hz'0]; exact Finset.mem_insert_self _ _
      ·
        obtain ⟨z', hz'⟩ := Finset.card_eq_one.mp hj1
        have hz'R : z' ∈ R := by
          have : z' ∈ f (i, !b) \ T := by rw [hz']; simp
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp this).2⟩
        have hz'_ne_z : z' ≠ z := by
          intro heq'; subst heq'
          have h1 : z' ∈ f (i, b) := by rw [← heq]; simp
          have h2 : z' ∈ f (i, !b) := (Finset.mem_sdiff.mp (by rw [hz']; simp : z' ∈ f (i, !b) \ T)).1
          exact Finset.disjoint_left.mp hdisj h1 h2
        have hsub_partner : f (i, !b) ⊆ ({x, z'} : Finset (Fin 6)) := by
          intro y hy
          by_cases hyT : y ∈ T
          · by_cases hyx : y = x
            · subst hyx; simp
            · have : y ∈ f (i, b) := by rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyx, hyT⟩)
              exact absurd hy (Finset.disjoint_left.mp hdisj this)
          · have : y ∈ f (i, !b) \ T := Finset.mem_sdiff.mpr ⟨hy, hyT⟩
            rw [hz', Finset.mem_singleton] at this
            subst this; simp
        have hz'_in : z' ∈ f (i, !b) :=
          (Finset.mem_sdiff.mp (by rw [hz']; simp : z' ∈ f (i, !b) \ T)).1
        have hpartner_cases : f (i, !b) = {z'} ∨ f (i, !b) = {x, z'} := by
          by_cases hx_in : x ∈ f (i, !b)
          · right; ext y; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hy; exact by simpa using hsub_partner hy
            · rintro (rfl | rfl) <;> assumption
          · left; ext y; simp only [Finset.mem_singleton]
            constructor
            · intro hy
              have := hsub_partner hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl
              · exact absurd hy hx_in
              · rfl
            · rintro rfl; exact hz'_in
        have hz'0 : z' = z0 := by
          by_contra hne'
          have hz'R2 : z' ∈ R2 := Finset.mem_erase.mpr ⟨hne', hz'R⟩
          rcases hpartner_cases with heq1 | heq2
          · exact hni_R2 z' hz'R2 (heq1 ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
          ·
            have hcomp : Finset.univ \ (f (i, false) ∪ f (i, true)) = {z0} := by
              have hu_eq : f (i, false) ∪ f (i, true) = insert z (T.erase x) ∪ {x, z'} := by
                dsimp only at heq
                cases b
                · simp only [Bool.not_false] at heq2; rw [← heq, heq2]
                · simp only [Bool.not_true] at heq2; rw [← heq, heq2, Finset.union_comm]
              rw [hu_eq]
              ext y
              simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
              constructor
              · intro hy
                push_neg at hy
                have hyT : y ∉ T := by
                  intro hm
                  by_cases hyx : y = x
                  · exact hy.2.1 hyx
                  · exact hy.1.2 hyx hm
                have hyR2 : y ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyT⟩
                by_contra hy0
                have h1 : y ∈ R2 := Finset.mem_erase.mpr ⟨hy0, hyR2⟩
                have h2 : R2 = {z, z'} := by
                  have hsub2 : ({z, z'} : Finset (Fin 6)) ⊆ R2 := by
                    intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
                  exact (Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hz'_ne_z.symm, hR_er])).symm
                rw [h2] at h1; simp at h1
                rcases h1 with rfl | rfl
                · exact hy.1.1 rfl
                · exact hy.2.2 rfl
              · intro hy0; subst y
                have hnz0 : z0 ∉ T := (Finset.mem_sdiff.mp hz0R).2
                have hz0_ne_z : z0 ≠ z := (Finset.mem_erase.mp hz).1.symm
                have hz0_ne_x : z0 ≠ x := fun h => hnz0 (h ▸ hx)
                rintro ((h1 | ⟨_, h2⟩) | h3 | h4)
                · exact hz0_ne_z h1
                · exact hnz0 h2
                · exact hz0_ne_x h3
                · exact hne' h4.symm
            obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hz0F
            exact (hexcl a i).2 (ha.trans hcomp.symm)
        rw [hz'0] at hpartner_cases
        rcases hpartner_cases with heq1 | heq2
        · rw [heq1]; exact Finset.mem_insert_self _ _
        · rw [heq2]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)
    have hbd := hbad_set_bound B P hBJ1 hB_toP hB_le1
    have hmiss_sum : D.card + (B \ F).card ≤ (J1 \ F).card := by
      have hsub_un : D ∪ (B \ F) ⊆ J1 \ F :=
        Finset.union_subset hD_sub (Finset.sdiff_subset_sdiff hBJ1 le_rfl)
      have hdisj' : Disjoint D (B \ F) := Disjoint.mono_right Finset.sdiff_subset hDB_disj
      rw [← Finset.card_union_of_disjoint hdisj']
      exact Finset.card_le_card hsub_un
    omega
  ·
    have hR_sdiff : (R \ SR).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hRcard, hc2]
    obtain ⟨z2, hR_eq⟩ := Finset.card_eq_one.mp hR_sdiff
    have hz2_mem : z2 ∈ R \ SR := by rw [hR_eq]; simp
    have hz2R : z2 ∈ R := (Finset.mem_sdiff.mp hz2_mem).1
    have hz2_nSR : z2 ∉ SR := (Finset.mem_sdiff.mp hz2_mem).2
    have hz2_nF : ({z2} : Finset (Fin 6)) ∉ F := fun hm => hz2_nSR (Finset.mem_filter.mpr ⟨hz2R, hm⟩)
    have hSR_sub : ∀ z ∈ R, z ≠ z2 → ({z} : Finset (Fin 6)) ∈ F := by
      intro z hz hne'
      by_contra hnf
      have : z ∈ R \ SR := Finset.mem_sdiff.mpr ⟨hz, fun hm => hnf (Finset.mem_filter.mp hm).2⟩
      rw [hR_eq, Finset.mem_singleton] at this
      exact hne' this
    let B := SR.image (fun z => insert z T) ∪ T.image (fun x => insert z2 (T.erase x))
    let P := SR.image (fun z => ({z} : Finset (Fin 6)))
    let D : Finset (Finset (Fin 6)) := {{z2}, insert z2 T}
    have hBJ1 : B ⊆ J1 := by
      intro X hX
      simp only [B, J1, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at hX ⊢
      rcases hX with ⟨z, hz, rfl⟩ | ⟨x, _, rfl⟩
      · have hnz : z ∉ T := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
        have : insert z T \ T = {z} := by ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right h2, by rintro rfl; exact ⟨Or.inl rfl, hnz⟩⟩
        rw [this]; simp
      · have hnz : z2 ∉ T := (Finset.mem_sdiff.mp hz2R).2
        have : insert z2 (T.erase x) \ T = {z2} := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | ⟨_, hyT⟩, hnt⟩
            · rfl
            · exact absurd hyT hnt
          · rintro rfl; exact ⟨Or.inl rfl, hnz⟩
        rw [this]; simp
    have hB_card : B.card = 5 := by
      have hdisj : Disjoint (SR.image (fun z => insert z T)) (T.image (fun x => insert z2 (T.erase x))) := by
        rw [Finset.disjoint_left]
        intro X h1 h2
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp h2
        have hnz : z ∉ T := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
        have hnz2 : z2 ∉ T := (Finset.mem_sdiff.mp hz2R).2
        have hc1 : (insert z T).card = 4 := by rw [Finset.card_insert_of_notMem hnz, hTcard]
        have hc2' : (insert z2 (T.erase x)).card = 3 := by
          rw [Finset.card_insert_of_notMem (fun hm => hnz2 (Finset.mem_of_mem_erase hm)),
              Finset.card_erase_of_mem hx, hTcard]
        rw [heq] at hc2'; omega
      rw [Finset.card_union_of_disjoint hdisj]
      have h1 : (SR.image (fun z => insert z T)).card = 2 := by
        rw [Finset.card_image_of_injOn]
        · exact hc2
        · intro a ha b hb hab
          have ha' : a ∉ T := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).2
          dsimp only at hab
          have : a ∈ insert b T := hab ▸ Finset.mem_insert_self a T
          rcases Finset.mem_insert.mp this with rfl | hm
          · rfl
          · exact absurd hm ha'
      have h2 : (T.image (fun x => insert z2 (T.erase x))).card = 3 := by
        rw [Finset.card_image_of_injOn]
        · exact hTcard
        · intro x1 hx1 x2 hx2 heq
          have hnz2 : z2 ∉ T := (Finset.mem_sdiff.mp hz2R).2
          by_contra hne'
          have : x1 ∈ insert z2 (T.erase x2) := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne', hx1⟩)
          dsimp only at heq; rw [← heq] at this
          rcases Finset.mem_insert.mp this with rfl | hm
          · exact hnz2 hx1
          · exact (Finset.mem_erase.mp hm).1 rfl
      omega
    have hP_card : P.card = 2 := by
      rw [Finset.card_image_of_injective _ Finset.singleton_injective, hc2]
    have hD_sub : D ⊆ J1 \ F := by
      intro X hX
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hX
      rw [Finset.mem_sdiff]
      rcases hX with rfl | rfl
      · refine ⟨?_, hz2_nF⟩
        simp only [J1, Finset.mem_filter, Finset.mem_univ, true_and]
        have hnz : z2 ∉ T := (Finset.mem_sdiff.mp hz2R).2
        have : ({z2} : Finset (Fin 6)) \ T = {z2} := by ext y; simp; intro rfl; exact hnz
        rw [this]; simp
      · refine ⟨?_, ?_⟩
        · simp only [J1, Finset.mem_filter, Finset.mem_univ, true_and]
          have hnz : z2 ∉ T := (Finset.mem_sdiff.mp hz2R).2
          have : insert z2 T \ T = {z2} := by ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right h2, by rintro rfl; exact ⟨Or.inl rfl, hnz⟩⟩
          rw [this]; simp
        · intro hm
          obtain ⟨⟨i, b⟩, _, hfb⟩ := Finset.mem_image.mp hm
          obtain ⟨_, _, _, _, z'', hz''R, hz''_ne1, _, hz''nF⟩ := hTz_partner z2 hz2R i b hfb
          exact hz''nF (hSR_sub z'' hz''R hz''_ne1)
    have hD_card : D.card = 2 := by
      refine Finset.card_pair ?_
      intro heq
      have hnz : z2 ∉ T := (Finset.mem_sdiff.mp hz2R).2
      have hc1 : (insert z2 T).card = 4 := by rw [Finset.card_insert_of_notMem hnz, hTcard]
      have hc2' : ({z2} : Finset (Fin 6)).card = 1 := Finset.card_singleton z2
      rw [heq] at hc2'; omega
    have hDB_disj : Disjoint D B := by
      rw [Finset.disjoint_left]
      intro X hXD hXB
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hXD
      simp only [B, Finset.mem_union, Finset.mem_image] at hXB
      have hnz2 : z2 ∉ T := (Finset.mem_sdiff.mp hz2R).2
      rcases hXD with rfl | rfl
      · have hc0 : ({z2} : Finset (Fin 6)).card = 1 := Finset.card_singleton z2
        rcases hXB with ⟨z, hz, heq⟩ | ⟨x, hx, heq⟩
        · have hnz : z ∉ T := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
          have hc1 : (insert z T).card = 4 := by rw [Finset.card_insert_of_notMem hnz, hTcard]
          rw [heq] at hc1; omega
        · have hc1 : (insert z2 (T.erase x)).card = 3 := by
            rw [Finset.card_insert_of_notMem (fun hm => hnz2 (Finset.mem_of_mem_erase hm)),
                Finset.card_erase_of_mem hx, hTcard]
          rw [heq] at hc1; omega
      · rcases hXB with ⟨z, hz, heq⟩ | ⟨x, hx, heq⟩
        · have : z2 ∈ insert z T := heq ▸ Finset.mem_insert_self z2 T
          rcases Finset.mem_insert.mp this with rfl | hm
          · exact hz2_nSR hz
          · exact hnz2 hm
        · have hc1 : (insert z2 T).card = 4 := by rw [Finset.card_insert_of_notMem hnz2, hTcard]
          have hc2' : (insert z2 (T.erase x)).card = 3 := by
            rw [Finset.card_insert_of_notMem (fun hm => hnz2 (Finset.mem_of_mem_erase hm)),
                Finset.card_erase_of_mem hx, hTcard]
          rw [← heq] at hc1; omega
    have hB_le1 : ∀ i : Fin m, ∀ b : Bool, f (i, b) ∈ B → (f (i, !b) \ T).card ≤ 1 := by
      intro i b hfb
      have hj := hj_le i
      have h1 : (f (i, b) \ T).card = 1 := (Finset.mem_filter.mp (hBJ1 hfb)).2
      cases b <;> (simp only [Bool.not_false, Bool.not_true] at *; omega)
    have hB_toP : ∀ i : Fin m, ∀ b : Bool, f (i, b) ∈ B →
        (f (i, !b) \ T).card = 1 → f (i, !b) ∈ P := by
      intro i b hfb hj1
      have hdisj : Disjoint (f (i, b)) (f (i, !b)) := by
        cases b
        · exact (hpair i).1
        · exact (hpair i).1.symm
      simp only [B, Finset.mem_union, Finset.mem_image] at hfb
      rcases hfb with ⟨z, hz, heq⟩ | ⟨x, hx, heq⟩
      · obtain ⟨z', hz'R, _, hz'eq, _, _, _, _, _⟩ :=
          hTz_partner z (Finset.mem_filter.mp hz).1 i b heq.symm
        have hz'SR : z' ∈ SR := Finset.mem_filter.mpr ⟨hz'R, hz'eq ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
        rw [hz'eq]; exact Finset.mem_image_of_mem _ hz'SR
      · obtain ⟨z', hz'⟩ := Finset.card_eq_one.mp hj1
        have hz'R : z' ∈ R := by
          have : z' ∈ f (i, !b) \ T := by rw [hz']; simp
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp this).2⟩
        have hz'_ne_z2 : z' ≠ z2 := by
          intro heq'; subst heq'
          have h1 : z' ∈ f (i, b) := by rw [← heq]; simp
          have h2 : z' ∈ f (i, !b) := (Finset.mem_sdiff.mp (by rw [hz']; simp : z' ∈ f (i, !b) \ T)).1
          exact Finset.disjoint_left.mp hdisj h1 h2
        have hz'SR : z' ∈ SR := Finset.mem_filter.mpr ⟨hz'R, hSR_sub z' hz'R hz'_ne_z2⟩
        have hz'_in : z' ∈ f (i, !b) := (Finset.mem_sdiff.mp (by rw [hz']; simp : z' ∈ f (i, !b) \ T)).1
        have hsub_partner : f (i, !b) ⊆ ({x, z'} : Finset (Fin 6)) := by
          intro y hy
          by_cases hyT : y ∈ T
          · by_cases hyx : y = x
            · subst hyx; simp
            · have : y ∈ f (i, b) := by rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyx, hyT⟩)
              exact absurd hy (Finset.disjoint_left.mp hdisj this)
          · have : y ∈ f (i, !b) \ T := Finset.mem_sdiff.mpr ⟨hy, hyT⟩
            rw [hz', Finset.mem_singleton] at this
            subst this; simp
        have hnx : x ∉ f (i, !b) := by
          intro hx_in
          have hpartner_eq : f (i, !b) = {x, z'} := by
            ext y; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hy; exact by simpa using hsub_partner hy
            · rintro (rfl | rfl) <;> assumption
          have hR3 : ((R.erase z2).erase z').card = 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz'_ne_z2, hz'R⟩),
                Finset.card_erase_of_mem hz2R, hRcard]
          obtain ⟨z3, hz3⟩ := Finset.card_pos.mp (by omega : 0 < ((R.erase z2).erase z').card)
          have hz3_ne2 : z3 ≠ z' := (Finset.mem_erase.mp hz3).1
          have hz3_ne1 : z3 ≠ z2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz3).2).1
          have hz3R : z3 ∈ R := (Finset.mem_erase.mp (Finset.mem_erase.mp hz3).2).2
          have hcomp : Finset.univ \ (f (i, false) ∪ f (i, true)) = {z3} := by
            have hu_eq : f (i, false) ∪ f (i, true) = insert z2 (T.erase x) ∪ {x, z'} := by
              cases b
              · simp only [Bool.not_false] at hpartner_eq; rw [← heq, hpartner_eq]
              · simp only [Bool.not_true] at hpartner_eq; rw [← heq, hpartner_eq, Finset.union_comm]
            rw [hu_eq]
            ext y
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
            constructor
            · intro hy
              push_neg at hy
              have hyT : y ∉ T := by
                intro hm
                by_cases hyx : y = x
                · exact hy.2.1 hyx
                · exact hy.1.2 hyx hm
              have hyR : y ∈ (R.erase z2).erase z' :=
                Finset.mem_erase.mpr ⟨hy.2.2, Finset.mem_erase.mpr ⟨hy.1.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyT⟩⟩⟩
              exact Finset.card_le_one.mp (le_of_eq hR3) y hyR z3 hz3
            · intro hy3; subst y
              have hnz3 : z3 ∉ T := (Finset.mem_sdiff.mp hz3R).2
              have hz3_ne_x : z3 ≠ x := fun h => hnz3 (h ▸ hx)
              rintro ((h1 | ⟨_, h2⟩) | h3 | h4)
              · exact hz3_ne1 h1
              · exact hnz3 h2
              · exact hz3_ne_x h3
              · exact hz3_ne2 h4
          obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (hSR_sub z3 hz3R hz3_ne1)
          exact (hexcl a i).2 (ha.trans hcomp.symm)
        have hpartner_eq : f (i, !b) = {z'} := by
          ext y; simp only [Finset.mem_singleton]
          constructor
          · intro hy
            have := hsub_partner hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl
            · exact absurd hy hnx
            · rfl
          · rintro rfl; exact hz'_in
        rw [hpartner_eq]; exact Finset.mem_image_of_mem _ hz'SR
    have hbd := hbad_set_bound B P hBJ1 hB_toP hB_le1
    have hmiss_sum : D.card + (B \ F).card ≤ (J1 \ F).card := by
      have hsub_un : D ∪ (B \ F) ⊆ J1 \ F :=
        Finset.union_subset hD_sub (Finset.sdiff_subset_sdiff hBJ1 le_rfl)
      have hdisj' : Disjoint D (B \ F) := Disjoint.mono_right Finset.sdiff_subset hDB_disj
      rw [← Finset.card_union_of_disjoint hdisj']
      exact Finset.card_le_card hsub_un
    omega
  ·
    have hall_sing : ∀ x : Fin 6, ({x} : Finset (Fin 6)) ∈ F := by
      intro x
      by_cases hxT : x ∈ T
      · exact hTdc {x} (Finset.singleton_subset_iff.mpr hxT) (Finset.singleton_nonempty x)
      · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxT⟩
        have hSR_eq : SR = R := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
        have hxSR : x ∈ SR := hSR_eq.symm ▸ hxR
        exact (Finset.mem_filter.mp hxSR).2
    have hsum4 : ∀ i : Fin m, (f (i, false)).card + (f (i, true)).card ≤ 4 := by
      intro i
      set u := f (i, false) ∪ f (i, true)
      have hlt : u.card < 6 := by
        have := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ u, (hpair i).2⟩)
        simpa using this
      have hne5 : u.card ≠ 5 := by
        intro h5
        have hcomp1 : (Finset.univ \ u).card = 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ u), Finset.card_univ, Fintype.card_fin, h5]
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcomp1
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (hall_sing x)
        exact (hexcl a i).2 (ha.trans hx.symm)
      rw [← Finset.card_union_of_disjoint (hpair i).1]; dsimp only [u] at hlt hne5; omega
    let w4 : Finset (Fin 6) → Nat := fun X => if X.card = 1 then 2 else if X.card = 2 then 1 else 0
    have hw4_pair : ∀ i : Fin m, 2 ≤ w4 (f (i, false)) + w4 (f (i, true)) := by
      intro i
      have h1 := Finset.card_pos.mpr (hne (i, false))
      have h2 := Finset.card_pos.mpr (hne (i, true))
      have h3 := hsum4 i
      dsimp only [w4]; split_ifs <;> omega
    have h2m : 2 * m ≤ ∑ X ∈ F, w4 X := by
      have hF_bij : ∑ X ∈ F, w4 X = ∑ a : Fin m × Bool, w4 (f a) :=
        Finset.sum_image (fun a _ b _ h => hinj h)
      rw [hF_bij, Fintype.sum_prod_type]
      calc 2 * m = ∑ _i : Fin m, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ i : Fin m, (w4 (f (i, false)) + w4 (f (i, true))) :=
          Finset.sum_le_sum fun i _ => hw4_pair i
        _ = ∑ i : Fin m, ∑ b : Bool, w4 (f (i, b)) := by
          refine Finset.sum_congr rfl fun i _ => by simp [Nat.add_comm]
    have hsum_all : ∑ X ∈ F, w4 X ≤ 2 * (Finset.univ.powersetCard 1 : Finset (Finset (Fin 6))).card +
        (Finset.univ.powersetCard 2 : Finset (Finset (Fin 6))).card := by
      have hle : ∑ X ∈ F, w4 X ≤ ∑ X : Finset (Fin 6), w4 X :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ F)
      have htot : ∑ X : Finset (Fin 6), w4 X =
          2 * (Finset.univ.powersetCard 1 : Finset (Finset (Fin 6))).card +
          (Finset.univ.powersetCard 2 : Finset (Finset (Fin 6))).card := by
        have hdisj : Disjoint (Finset.univ.powersetCard 1 : Finset (Finset (Fin 6)))
            (Finset.univ.powersetCard 2) := by
          rw [Finset.disjoint_left]; intro X h1 h2
          rw [Finset.mem_powersetCard] at h1 h2; omega
        have hsp : ∑ X : Finset (Fin 6), w4 X =
            ∑ X ∈ (Finset.univ.powersetCard 1 : Finset (Finset (Fin 6))) ∪ Finset.univ.powersetCard 2, w4 X := by
          refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
          intro X _ hnot
          simp only [Finset.mem_union, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hnot
          push_neg at hnot
          simp [w4, hnot.1, hnot.2]
        rw [hsp, Finset.sum_union hdisj]
        have h1 : ∑ X ∈ (Finset.univ.powersetCard 1 : Finset (Finset (Fin 6))), w4 X =
            2 * (Finset.univ.powersetCard 1 : Finset (Finset (Fin 6))).card := by
          have : ∑ X ∈ (Finset.univ.powersetCard 1 : Finset (Finset (Fin 6))), w4 X =
              ∑ _X ∈ (Finset.univ.powersetCard 1 : Finset (Finset (Fin 6))), 2 :=
            Finset.sum_congr rfl fun X hX => by
              rw [Finset.mem_powersetCard] at hX; simp [w4, hX.2]
          rw [this, Finset.sum_const, smul_eq_mul]; ring
        have h2 : ∑ X ∈ (Finset.univ.powersetCard 2 : Finset (Finset (Fin 6))), w4 X =
            (Finset.univ.powersetCard 2 : Finset (Finset (Fin 6))).card := by
          have : ∑ X ∈ (Finset.univ.powersetCard 2 : Finset (Finset (Fin 6))), w4 X =
              ∑ _X ∈ (Finset.univ.powersetCard 2 : Finset (Finset (Fin 6))), 1 :=
            Finset.sum_congr rfl fun X hX => by
              rw [Finset.mem_powersetCard] at hX; simp [w4, hX.2]
          rw [this, Finset.sum_const, smul_eq_mul, mul_one]
        rw [h1, h2]
      omega
    rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hsum_all
    have hc1' : Nat.choose 6 1 = 6 := by decide
    have hc2' : Nat.choose 6 2 = 15 := by decide
    omega

private lemma upper_bound_all (t m : Nat)
    (h : ∃ f : Fin m × Bool → Finset (Fin t),
      Function.Injective f ∧ (∀ a, (f a).Nonempty) ∧
      (∀ i, Disjoint (f (i, false)) (f (i, true)) ∧ f (i, false) ∪ f (i, true) ≠ Finset.univ) ∧
      ∀ a i, let u := f (i, false) ∪ f (i, true); f a ≠ u ∧ f a ≠ Finset.univ \ u) :
    if t < 6 then m + 1 ≤ 2 ^ (t - 2) else
    2 * m + Nat.choose t (t / 2) + 2 * t + 2 ≤ 2 ^ t + (if t % 2 = 0 then 2 else 0) := by
  classical
  obtain ⟨f, hinj, hne, hpair, hexcl⟩ := h
  by_cases ht2 : t ≤ 2
  · have hm0 : m = 0 := by
      by_contra hne0
      let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hne0⟩
      have h1 := Finset.card_pos.mpr (hne (i0, false))
      have h2 := Finset.card_pos.mpr (hne (i0, true))
      have hlt : (f (i0, false) ∪ f (i0, true)).card < t := by
        have := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, (hpair i0).2⟩)
        simpa using this
      rw [Finset.card_union_of_disjoint (hpair i0).1] at hlt
      omega
    subst hm0
    rw [if_pos (by omega)]
    have : t - 2 = 0 := by omega
    rw [this]; simp
  · have ht3 : 3 ≤ t := by omega
    set F := Finset.univ.image f
    have hcard_le : ∀ a, (f a).card ≤ t - 2 := by
      intro ⟨i, b⟩
      have hlt : (f (i, false) ∪ f (i, true)).card < t := by
        have := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, (hpair i).2⟩)
        simpa using this
      rw [Finset.card_union_of_disjoint (hpair i).1] at hlt
      have h1 := Finset.card_pos.mpr (hne (i, false))
      have h2 := Finset.card_pos.mpr (hne (i, true))
      cases b <;> omega
    let dcSets := (Finset.univ : Finset (Finset (Fin t))).filter
      (fun T => ∀ Q ⊆ T, Q.Nonempty → Q ∈ F)
    have hdc_ne : dcSets.Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun Q hQ hQne =>
        absurd (Finset.subset_empty.mp hQ ▸ hQne) Finset.not_nonempty_empty⟩⟩
    obtain ⟨T, hTmem, hTmax_card⟩ := Finset.exists_max_image dcSets Finset.card hdc_ne
    have hTdc : ∀ Q ⊆ T, Q.Nonempty → Q ∈ F := (Finset.mem_filter.mp hTmem).2
    have hTmax : ∀ z ∈ Finset.univ \ T, ∃ Q ⊆ insert z T, Q.Nonempty ∧ Q ∉ F := by
      intro z hz
      by_contra hall
      push_neg at hall
      have hmem : insert z T ∈ dcSets := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩
      have hle := hTmax_card (insert z T) hmem
      have hnz : z ∉ T := (Finset.mem_sdiff.mp hz).2
      rw [Finset.card_insert_of_notMem hnz] at hle
      omega
    set k := T.card
    have hk_le : k ≤ t - 2 := by
      by_cases hTe : T.Nonempty
      · have hTF : T ∈ F := hTdc T le_rfl hTe
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hTF
        have := hcard_le a
        rw [ha] at this; exact this
      · have : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTe
        dsimp only [k]; rw [this, Finset.card_empty]; omega
    set d := t - k
    have hd2 : 2 ≤ d := by omega
    by_cases ht6k3 : t = 6 ∧ k = 3
    · rcases ht6k3 with ⟨rfl, hk3⟩
      rw [if_neg (by omega)]
      have hm16 := upper_bound_t6_k3 f hinj hne hpair hexcl T hk3 hTdc hTmax
      have hc63 : Nat.choose 6 3 = 20 := by decide
      rw [show (6 : Nat) / 2 = 3 by rfl, hc63, show 6 % 2 = 0 by rfl]
      simp; omega
    · have hj_le : ∀ i : Fin m, (f (i, false) \ T).card + (f (i, true) \ T).card ≤ d - 1 := by
        intro i
        set u := f (i, false) ∪ f (i, true)
        have hdisj : Disjoint (f (i, false) \ T) (f (i, true) \ T) :=
          Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset (hpair i).1
        have hun : (f (i, false) \ T) ∪ (f (i, true) \ T) = u \ T := by
          ext x; simp [u]; tauto
        rw [← Finset.card_union_of_disjoint hdisj, hun]
        set Q := T \ u
        by_cases hQ : Q.Nonempty
        · have hQF : Q ∈ F := hTdc Q Finset.sdiff_subset hQ
          obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hQF
          have hne_u : u ≠ Finset.univ \ Q := by
            intro heq
            have hcomp : Finset.univ \ u = Q := by rw [heq]; ext x; simp
            exact (hexcl a i).2 (ha.trans hcomp.symm)
          have hsub_u : u ⊆ Finset.univ \ Q := by
            intro x hx; simp only [Q, Finset.mem_sdiff, Finset.mem_univ, true_and, not_and, not_not]
            intro _; exact hx
          have hlt_u : u.card < (Finset.univ \ Q).card :=
            Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub_u, hne_u⟩)
          have hcard_c : (Finset.univ \ Q).card = t - Q.card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ Q), Finset.card_univ, Fintype.card_fin]
          have huT : (u ∩ T).card + Q.card = k := by
            have h1 : (u ∩ T) ∪ Q = T := by ext x; simp [Q]; tauto
            have h2 : Disjoint (u ∩ T) Q := by
              rw [Finset.disjoint_left]; intro x h1 h2; simp [Q] at h1 h2; exact h2.2 h1.1
            rw [← Finset.card_union_of_disjoint h2, h1]
          have hu_sp : (u \ T).card + (u ∩ T).card = u.card := Finset.card_sdiff_add_card_inter u T
          omega
        · have hQe : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hQ
          have hTu : T ⊆ u := Finset.sdiff_eq_empty_iff_subset.mp hQe
          have huc : u.card < t := by
            have := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ u, (hpair i).2⟩)
            simpa using this
          have hTle : k ≤ u.card := Finset.card_le_card hTu
          have hsp : (u \ T).card + k = u.card := by
            rw [Finset.card_sdiff_of_subset hTu]; omega
          omega
      let w : Finset (Fin t) → Nat := fun X =>
        if d % 2 = 0 then
          if (X \ T).card < d / 2 then 2 else 0
        else
          if (X \ T).card < d / 2 then 2 else if (X \ T).card = d / 2 then 1 else 0
      have hw_pair : ∀ i : Fin m, 2 ≤ w (f (i, false)) + w (f (i, true)) := by
        intro i; have := hj_le i; dsimp only [w]; split_ifs <;> omega
      have h2m_le : 2 * m ≤ ∑ X ∈ F, w X := by
        have hF_bij : ∑ X ∈ F, w X = ∑ a : Fin m × Bool, w (f a) :=
          Finset.sum_image (fun a _ b _ h => hinj h)
        rw [hF_bij, Fintype.sum_prod_type]
        calc 2 * m = ∑ _i : Fin m, 2 := by simp [Nat.mul_comm]
          _ ≤ ∑ i : Fin m, (w (f (i, false)) + w (f (i, true))) :=
            Finset.sum_le_sum fun i _ => hw_pair i
          _ = ∑ i : Fin m, ∑ b : Bool, w (f (i, b)) := by
            refine Finset.sum_congr rfl fun i _ => by simp [Nat.add_comm]
      have htot_w : ∑ X : Finset (Fin t), w X = 2 ^ t - 2 ^ k * Nat.choose d (d / 2) := by
        have hby_j : ∑ X : Finset (Fin t), w X =
            ∑ j ∈ Finset.range (d + 1),
              ∑ X ∈ (Finset.univ : Finset (Finset (Fin t))).filter (fun X => (X \ T).card = j), w X := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun X : Finset (Fin t) => (X \ T).card)]
          intro X _
          rw [Finset.mem_range]
          have hle : (X \ T).card ≤ (Finset.univ \ T).card :=
            Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ X) le_rfl)
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin] at hle
          omega
        rw [hby_j]
        have hinner : ∀ j ∈ Finset.range (d + 1),
            (∑ X ∈ (Finset.univ : Finset (Finset (Fin t))).filter (fun X => (X \ T).card = j), w X) =
            2 ^ k * Nat.choose d j *
              (if d % 2 = 0 then (if j < d / 2 then 2 else 0)
               else (if j < d / 2 then 2 else if j = d / 2 then 1 else 0)) := by
          intro j _
          have hcon :
              (∑ X ∈ (Finset.univ : Finset (Finset (Fin t))).filter (fun X => (X \ T).card = j), w X) =
              ∑ _X ∈ (Finset.univ : Finset (Finset (Fin t))).filter (fun X => (X \ T).card = j),
                (if d % 2 = 0 then (if j < d / 2 then 2 else 0)
                 else (if j < d / 2 then 2 else if j = d / 2 then 1 else 0)) := by
            refine Finset.sum_congr rfl fun X hX => ?_
            have hX' : (X \ T).card = j := (Finset.mem_filter.mp hX).2
            simp [w, hX']
          rw [hcon, Finset.sum_const, smul_eq_mul, card_subsets_diff_card T j]
        rw [Finset.sum_congr rfl hinner]
        have hsum_d := sum_choose_lt_half d
        have hpow_t : 2 ^ k * 2 ^ d = 2 ^ t := by rw [← pow_add]; congr 1; omega
        by_cases he : d % 2 = 0
        · simp only [he, ↓reduceIte]
          have hsp : ∑ j ∈ Finset.range (d + 1), 2 ^ k * Nat.choose d j * (if j < d / 2 then 2 else 0) =
              ∑ j ∈ Finset.range (d / 2), 2 ^ k * Nat.choose d j * 2 := by
            have h1 : ∑ j ∈ Finset.range (d / 2), 2 ^ k * Nat.choose d j * (if j < d / 2 then 2 else 0) =
                ∑ j ∈ Finset.range (d + 1), 2 ^ k * Nat.choose d j * (if j < d / 2 then 2 else 0) :=
              Finset.sum_subset (Finset.range_mono (by omega : d / 2 ≤ d + 1)) fun j _ hnj => by
                rw [if_neg (by simpa using hnj), mul_zero]
            rw [← h1]
            exact Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_range.mp hj)]
          rw [hsp]
          have hfact : ∑ j ∈ Finset.range (d / 2), 2 ^ k * Nat.choose d j * 2 =
              2 ^ k * (2 * ∑ j ∈ Finset.range (d / 2), Nat.choose d j) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hfact]
          rw [if_pos he] at hsum_d
          have hmul_d : 2 ^ k * (2 * ∑ j ∈ Finset.range (d / 2), Nat.choose d j) +
              2 ^ k * Nat.choose d (d / 2) = 2 ^ t := by
            rw [← mul_add, hsum_d, hpow_t]
          omega
        · simp only [he, ↓reduceIte]
          have hsp : ∑ j ∈ Finset.range (d + 1),
                2 ^ k * Nat.choose d j * (if j < d / 2 then 2 else if j = d / 2 then 1 else 0) =
              (∑ j ∈ Finset.range (d / 2), 2 ^ k * Nat.choose d j * 2) +
              2 ^ k * Nat.choose d (d / 2) := by
            have h1 : ∑ j ∈ Finset.range (d / 2 + 1),
                  2 ^ k * Nat.choose d j * (if j < d / 2 then 2 else if j = d / 2 then 1 else 0) =
                ∑ j ∈ Finset.range (d + 1),
                  2 ^ k * Nat.choose d j * (if j < d / 2 then 2 else if j = d / 2 then 1 else 0) :=
              Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnj => by
                have hge : d / 2 + 1 ≤ j := by simpa using hnj
                rw [if_neg (by omega), if_neg (by omega), mul_zero]
            rw [← h1, Finset.sum_range_succ]
            refine congrArg₂ (· + ·) ?_ (by simp)
            exact Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_range.mp hj)]
          rw [hsp]
          have hfact : ∑ j ∈ Finset.range (d / 2), 2 ^ k * Nat.choose d j * 2 =
              2 ^ k * (2 * ∑ j ∈ Finset.range (d / 2), Nat.choose d j) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hfact]
          rw [if_neg he] at hsum_d
          have hmul_d : 2 ^ k * (2 * ∑ j ∈ Finset.range (d / 2), Nat.choose d j) +
              2 ^ k * Nat.choose d (d / 2) + 2 ^ k * Nat.choose d (d / 2) = 2 ^ t := by
            have : 2 ^ k * (2 * ∑ j ∈ Finset.range (d / 2), Nat.choose d j + 2 * Nat.choose d (d / 2)) = 2 ^ t := by
              rw [hsum_d, hpow_t]
            linarith
          omega
      have hmiss_j1 : ∃ M1 : Finset (Finset (Fin t)), M1.card = d ∧
          ∀ X ∈ M1, (X \ T).card = 1 ∧ X ∉ F := by
        let R := Finset.univ \ T
        choose qf hqf_sub hqf_ne hqf_nF using hTmax
        let M1 := R.attach.image (fun z => qf z.1 z.2)
        have hq_diff : ∀ z (hz : z ∈ R), qf z hz \ T = {z} := by
          intro z hz
          have hnz : z ∉ T := (Finset.mem_sdiff.mp hz).2
          have hz_in : z ∈ qf z hz := by
            by_contra hni
            have hsubT : qf z hz ⊆ T := by
              intro x hx
              have := hqf_sub z hz hx
              rcases Finset.mem_insert.mp this with rfl | hxT
              · exact absurd hx hni
              · exact hxT
            exact hqf_nF z hz (hTdc _ hsubT (hqf_ne z hz))
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · rintro ⟨hxq, hxnt⟩
            rcases Finset.mem_insert.mp (hqf_sub z hz hxq) with rfl | hxT
            · rfl
            · exact absurd hxT hxnt
          · rintro rfl; exact ⟨hz_in, hnz⟩
        refine ⟨M1, ?_, ?_⟩
        · have hRcard : R.card = d := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin]
          rw [Finset.card_image_of_injective]
          · rw [Finset.card_attach, hRcard]
          · intro ⟨z1, hz1⟩ ⟨z2, hz2⟩ heq
            dsimp only at heq
            have h1 := hq_diff z1 hz1
            have h2 := hq_diff z2 hz2
            rw [heq] at h1
            have h12 : ({z1} : Finset (Fin t)) = {z2} := h1.symm.trans h2
            have : z1 ∈ ({z2} : Finset (Fin t)) := h12 ▸ Finset.mem_singleton_self z1
            have hzeq : z1 = z2 := Finset.mem_singleton.mp this
            exact Subtype.ext hzeq
        · intro X hX
          obtain ⟨⟨z, hz⟩, _, rfl⟩ := Finset.mem_image.mp hX
          refine ⟨?_, hqf_nF z hz⟩
          rw [hq_diff z hz, Finset.card_singleton]
      obtain ⟨M1, hM1card, hM1prop⟩ := hmiss_j1
      have h0_nF : (∅ : Finset (Fin t)) ∉ F := by
        intro hm; obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hm
        exact Finset.not_nonempty_empty (ha ▸ hne a)
      have h0_nM1 : (∅ : Finset (Fin t)) ∉ M1 := by
        intro hm; have := (hM1prop ∅ hm).1; simp at this
      have hmiss_w : 2 + pen d ≤ ∑ X ∈ Finset.univ \ F, w X := by
        have hsub : insert (∅ : Finset (Fin t)) M1 ⊆ Finset.univ \ F := by
          intro X hX
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_insert.mp hX with rfl | hX1
          · exact h0_nF
          · exact (hM1prop X hX1).2
        have hle := Finset.sum_le_sum_of_subset (f := w) hsub
        rw [Finset.sum_insert h0_nM1] at hle
        have hw0 : w ∅ = 2 := by
          dsimp only [w]; simp only [Finset.empty_sdiff, Finset.card_empty]
          split_ifs <;> omega
        have hw1 : ∑ X ∈ M1, w X = pen d := by
          have hcon : ∑ X ∈ M1, w X = ∑ _X ∈ M1, (if 4 ≤ d then 2 else if d = 3 then 1 else 0) := by
            refine Finset.sum_congr rfl fun X hX => ?_
            have h1 := (hM1prop X hX).1
            dsimp only [w]; rw [h1]; split_ifs <;> omega
          rw [hcon, Finset.sum_const, smul_eq_mul, hM1card]
          unfold pen; split_ifs <;> omega
        omega
      have hF_split : (∑ X ∈ F, w X) + (∑ X ∈ Finset.univ \ F, w X) = ∑ X : Finset (Fin t), w X := by
        rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ F)]
      have hub2 : 2 * m + 2 ^ k * Nat.choose d (d / 2) + 2 + pen d ≤ 2 ^ t := by
        have hpow_le : 2 ^ k * Nat.choose d (d / 2) ≤ 2 ^ t := by
          have h1 := sum_choose_lt_half d
          have h2 : Nat.choose d (d / 2) ≤ 2 ^ d := by split_ifs at h1 <;> omega
          calc 2 ^ k * Nat.choose d (d / 2) ≤ 2 ^ k * 2 ^ d := Nat.mul_le_mul_left _ h2
            _ = 2 ^ t := by rw [← pow_add]; congr 1; omega
        omega
      by_cases ht6 : t < 6
      · rw [if_pos ht6]
        have ht345 : t = 3 ∨ t = 4 ∨ t = 5 := by omega
        rcases ht345 with rfl | rfl | rfl
        · have hk01 : k = 0 ∨ k = 1 := by omega
          rcases hk01 with hk' | hk' <;> (dsimp only [d] at hub2; rw [hk'] at hub2; simp [pen, Nat.choose] at hub2; omega)
        · have hk012 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases hk012 with hk' | hk' | hk' <;> (dsimp only [d] at hub2; rw [hk'] at hub2; simp [pen, Nat.choose] at hub2; omega)
        · have hk0123 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
          rcases hk0123 with hk' | hk' | hk' | hk' <;> (dsimp only [d] at hub2; rw [hk'] at hub2; simp [pen, Nat.choose] at hub2; omega)
      · rw [if_neg ht6]
        have hge := g_ge_base t k (by omega) hk_le ht6k3
        dsimp only [d] at hub2
        split_ifs at hge ⊢ <;> omega

private lemma exists_step_up (m k : Nat) (hk : 2 * k < m) :
    ∃ φ : {A : Finset (Fin m) // A.card = k} → {B : Finset (Fin m) // B.card = k + 1},
      Function.Injective φ ∧ ∀ A, A.1 ⊆ (φ A).1 := by
  classical
  let t : {A : Finset (Fin m) // A.card = k} → Finset {B : Finset (Fin m) // B.card = k + 1} :=
    fun A => Finset.univ.filter (fun B => A.1 ⊆ B.1)
  have hhall : ∀ s : Finset {A : Finset (Fin m) // A.card = k}, s.card ≤ (s.biUnion t).card := by
    intro s
    set N := s.biUnion t
    let edges := (s ×ˢ N).filter (fun p => p.1.1 ⊆ p.2.1)
    have hdegL : ∀ A ∈ s, (N.filter (fun B => A.1 ⊆ B.1)).card = m - k := by
      intro A hA
      have hsub : t A ⊆ N := Finset.subset_biUnion_of_mem t hA
      have heq : N.filter (fun B => A.1 ⊆ B.1) = t A := by
        ext B; simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), h⟩⟩
      rw [heq]
      have hbij : (Finset.univ \ A.1).card = (t A).card := by
        refine Finset.card_bij (fun x hx => ⟨insert x A.1, by
            rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx).2, A.2]⟩) ?_ ?_ ?_
        · intro x hx
          simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Finset.subset_insert x A.1
        · intro x hx y hy hxy
          have heq' : insert x A.1 = insert y A.1 := congrArg Subtype.val hxy
          have hnx : x ∉ A.1 := (Finset.mem_sdiff.mp hx).2
          have : x ∈ insert y A.1 := heq' ▸ Finset.mem_insert_self x A.1
          rcases Finset.mem_insert.mp this with rfl | hm
          · rfl
          · exact absurd hm hnx
        · intro B hB
          have hAB : A.1 ⊆ B.1 := (Finset.mem_filter.mp hB).2
          have hcard1 : (B.1 \ A.1).card = 1 := by
            rw [Finset.card_sdiff_of_subset hAB, B.2, A.2]; omega
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
          have hx_in : x ∈ B.1 \ A.1 := by rw [hx]; simp
          have hx_sdiff : x ∈ Finset.univ \ A.1 :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx_in).2⟩
          refine ⟨x, hx_sdiff, Subtype.ext ?_⟩
          ext y
          simp only [Finset.mem_insert]
          constructor
          · rintro (rfl | hyA)
            · exact (Finset.mem_sdiff.mp hx_in).1
            · exact hAB hyA
          · intro hyB
            by_cases hyA : y ∈ A.1
            · exact Or.inr hyA
            · left
              have : y ∈ B.1 \ A.1 := Finset.mem_sdiff.mpr ⟨hyB, hyA⟩
              rw [hx, Finset.mem_singleton] at this; exact this
      rw [← hbij, Finset.card_sdiff_of_subset (Finset.subset_univ A.1), Finset.card_univ, Fintype.card_fin, A.2]
    have hdegR : ∀ B ∈ N, (s.filter (fun A => A.1 ⊆ B.1)).card ≤ k + 1 := by
      intro B _
      have hle : (s.filter (fun A => A.1 ⊆ B.1)).card ≤
          ((Finset.univ : Finset {A : Finset (Fin m) // A.card = k}).filter (fun A => A.1 ⊆ B.1)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ s))
      have hbij : ((Finset.univ : Finset {A : Finset (Fin m) // A.card = k}).filter (fun A => A.1 ⊆ B.1)).card =
          B.1.card := by
        refine Finset.card_bij (fun A hA =>
            (Finset.card_eq_one.mp (by
              have hAB : A.1 ⊆ B.1 := (Finset.mem_filter.mp hA).2
              rw [Finset.card_sdiff_of_subset hAB, B.2, A.2]; omega)).choose) ?_ ?_ ?_
        · intro A hA
          have hAB : A.1 ⊆ B.1 := (Finset.mem_filter.mp hA).2
          have h1 : (B.1 \ A.1).card = 1 := by rw [Finset.card_sdiff_of_subset hAB, B.2, A.2]; omega
          have hspec : B.1 \ A.1 = {(Finset.card_eq_one.mp h1).choose} := (Finset.card_eq_one.mp h1).choose_spec
          have hmem : (Finset.card_eq_one.mp h1).choose ∈ ({(Finset.card_eq_one.mp h1).choose} : Finset (Fin m)) := Finset.mem_singleton_self _
          rw [← hspec] at hmem
          exact (Finset.mem_sdiff.mp hmem).1
        · intro A1 hA1 A2 hA2 hEq
          have h1 : (B.1 \ A1.1).card = 1 := by
            rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hA1).2, B.2, A1.2]; omega
          have h2 : (B.1 \ A2.1).card = 1 := by
            rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hA2).2, B.2, A2.2]; omega
          have hs1 := (Finset.card_eq_one.mp h1).choose_spec
          have hs2 := (Finset.card_eq_one.mp h2).choose_spec
          have hdiff : B.1 \ A1.1 = B.1 \ A2.1 := by rw [hs1, hs2, hEq]
          apply Subtype.ext
          have hsub1 : A1.1 ⊆ B.1 := (Finset.mem_filter.mp hA1).2
          have hsub2 : A2.1 ⊆ B.1 := (Finset.mem_filter.mp hA2).2
          ext y
          by_cases hyB : y ∈ B.1
          · have : y ∈ B.1 \ A1.1 ↔ y ∈ B.1 \ A2.1 := by rw [hdiff]
            simp only [Finset.mem_sdiff, hyB, true_and] at this
            tauto
          · exact ⟨fun h => absurd (hsub1 h) hyB, fun h => absurd (hsub2 h) hyB⟩
        · intro x hx
          let A : {A : Finset (Fin m) // A.card = k} :=
            ⟨B.1.erase x, by rw [Finset.card_erase_of_mem hx, B.2]; omega⟩
          refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.erase_subset x B.1⟩, ?_⟩
          have h1 : (B.1 \ A.1).card = 1 := by
            rw [Finset.card_sdiff_of_subset (Finset.erase_subset x B.1), B.2, A.2]; omega
          have hs1 : B.1 \ A.1 = {(Finset.card_eq_one.mp h1).choose} := (Finset.card_eq_one.mp h1).choose_spec
          have hdiff : B.1 \ A.1 = {x} := by
            ext y; simp only [A, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
            constructor
            · rintro ⟨hyB, hne⟩; by_contra hyx; exact hne ⟨hyx, hyB⟩
            · rintro rfl; exact ⟨hx, fun h => h.1 rfl⟩
          exact Finset.singleton_injective (hs1.symm.trans hdiff)
      rw [hbij, B.2] at hle
      exact hle
    have hE1 : edges.card = s.card * (m - k) := by
      have h1 : edges.card = ∑ A ∈ s, (N.filter (fun B => A.1 ⊆ B.1)).card := by
        have hbi : edges = s.biUnion (fun A => (N.filter (fun B => A.1 ⊆ B.1)).image (fun B => (A, B))) := by
          ext ⟨A, B⟩
          simp only [edges, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
          constructor
          · rintro ⟨⟨hAs, hBN⟩, hsub⟩
            exact ⟨A, hAs, B, ⟨hBN, hsub⟩, rfl⟩
          · rintro ⟨A', hA's, B', ⟨hB'N, hsub⟩, hEq⟩
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            exact ⟨⟨hA's, hB'N⟩, hsub⟩
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun A _ => ?_
          exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
        · intro A1 _ A2 _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro p h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2
          exact hne (Prod.mk.inj hEq).1.symm
      rw [h1, Finset.sum_congr rfl hdegL, Finset.sum_const, smul_eq_mul]
    have hE2 : edges.card ≤ N.card * (k + 1) := by
      have h1 : edges.card = ∑ B ∈ N, (s.filter (fun A => A.1 ⊆ B.1)).card := by
        have hbi : edges = N.biUnion (fun B => (s.filter (fun A => A.1 ⊆ B.1)).image (fun A => (A, B))) := by
          ext ⟨A, B⟩
          simp only [edges, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
          constructor
          · rintro ⟨⟨hAs, hBN⟩, hsub⟩
            exact ⟨B, hBN, A, ⟨hAs, hsub⟩, rfl⟩
          · rintro ⟨B', hB'N, A', ⟨hA's, hsub⟩, hEq⟩
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            exact ⟨⟨hA's, hB'N⟩, hsub⟩
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun B _ => ?_
          exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
        · intro B1 _ B2 _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro p h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2
          exact hne (Prod.mk.inj hEq).2.symm
      rw [h1]
      calc ∑ B ∈ N, (s.filter (fun A => A.1 ⊆ B.1)).card
          ≤ ∑ _B ∈ N, (k + 1) := Finset.sum_le_sum hdegR
        _ = N.card * (k + 1) := by simp
    have hle_mul : s.card * (k + 1) ≤ N.card * (k + 1) := by
      calc s.card * (k + 1) ≤ s.card * (m - k) := Nat.mul_le_mul_left _ (by omega)
        _ = edges.card := hE1.symm
        _ ≤ N.card * (k + 1) := hE2
    exact Nat.le_of_mul_le_mul_right hle_mul (by omega)
  obtain ⟨φ, hφ_inj, hφ_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  exact ⟨φ, hφ_inj, fun A => (Finset.mem_filter.mp (hφ_mem A)).2⟩

private lemma cut_submodular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    let cut := fun S : Finset V =>
      ((S ×ˢ (Finset.univ \ S)).filter (fun p => G.Adj p.1 p.2)).card
    cut (X ∩ Y) + cut (X ∪ Y) ≤ cut X + cut Y := by
  dsimp only
  let ind : Finset V → V × V → Nat := fun S p =>
    if p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2 then 1 else 0
  have hcut_eq : ∀ S : Finset V,
      ((S ×ˢ (Finset.univ \ S)).filter (fun p => G.Adj p.1 p.2)).card =
      ∑ p : V × V, ind S p := by
    intro S
    have : ∑ p : V × V, ind S p =
        ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p => p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2), 1 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2)]
      have h0 : ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p => ¬ (p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2)),
          ind S p = 0 := Finset.sum_eq_zero fun p hp => by
            have := (Finset.mem_filter.mp hp).2; simp [ind, this]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun p hp => by
        have := (Finset.mem_filter.mp hp).2; simp [ind, this]
    rw [this, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext ⟨u, v⟩; simp [and_assoc]
  rw [hcut_eq, hcut_eq, hcut_eq, hcut_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ⟨u, v⟩ _ => ?_
  dsimp only [ind]
  by_cases huX : u ∈ X <;> by_cases huY : u ∈ Y <;>
    by_cases hvX : v ∈ X <;> by_cases hvY : v ∈ Y <;>
    by_cases hadj : G.Adj u v <;>
    simp [huX, huY, hvX, hvY, hadj]

private lemma cut_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    (( (Finset.univ \ X) ×ˢ (Finset.univ \ (Finset.univ \ X))).filter (fun p => G.Adj p.1 p.2)).card =
    ((X ×ˢ (Finset.univ \ X)).filter (fun p => G.Adj p.1 p.2)).card := by
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
      true_and, not_not] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
  · intro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
      true_and, not_not] at hp ⊢
    exact ⟨(v, u), ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩, rfl⟩

private lemma mader_edge_cut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : Nat) (hd : 1 ≤ d)
    (hreg : ∀ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card = d)
    (hconn : G.Connected)
    (htrans : ∀ u v : V, ∃ σ : G ≃g G, σ u = v)
    (C : Finset V) (hCne : C.Nonempty) (hCpr : C ≠ Finset.univ) :
    d ≤ ((C ×ˢ (Finset.univ \ C)).filter (fun p => G.Adj p.1 p.2)).card := by
  classical
  let cut : Finset V → Nat := fun S =>
    ((S ×ˢ (Finset.univ \ S)).filter (fun p => G.Adj p.1 p.2)).card
  have hcut_aut : ∀ (σ : G ≃g G) (S : Finset V), cut (S.map σ.toEquiv.toEmbedding) = cut S := by
    intro σ S
    refine Finset.card_bij (fun p _ => (σ.symm p.1, σ.symm p.2)) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
        Finset.mem_map, Equiv.coe_toEmbedding, true_and] at hp ⊢
      obtain ⟨⟨a, ha, rfl⟩, hv⟩ := hp.1
      refine ⟨⟨by simpa using ha, ?_⟩, ?_⟩
      · intro hm; exact hv ⟨σ.symm v, hm, by simp⟩
      · have := σ.symm.map_rel_iff.mpr hp.2
        exact this
    · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (σ.symm.injective h1) (σ.symm.injective h2)
    · intro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
        Finset.mem_map, Equiv.coe_toEmbedding, true_and] at hp ⊢
      refine ⟨(σ a, σ b), ⟨⟨⟨a, hp.1.1, rfl⟩, ?_⟩, σ.map_rel_iff.mpr hp.2⟩, by simp⟩
      rintro ⟨c, hc, hce⟩
      exact hp.1.2 (σ.injective hce ▸ hc)
  have hcut_pos : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 0 < cut S := by
    intro S ⟨u, hu⟩ hne
    have hcomp : (Finset.univ \ S).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
      exact hne (Finset.eq_univ_iff_forall.mpr fun x => hem (Finset.mem_univ x))
    obtain ⟨v, hv⟩ := hcomp
    obtain ⟨p⟩ := hconn u v
    have hex : ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
      have hwalk : ∀ {x y : V} (q : G.Walk x y), x ∈ S → y ∉ S → ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
        intro x y q
        induction q with
        | nil => intro h1 h2; exact absurd h1 h2
        | @cons a mid _ hadj q' ih =>
          intro hx hy
          by_cases hm : mid ∈ S
          · exact ih hm hy
          · exact ⟨a, hx, mid, hm, hadj⟩
      exact hwalk p hu (Finset.mem_sdiff.mp hv).2
    obtain ⟨a, ha, b, hb, hab⟩ := hex
    exact Finset.card_pos.mpr ⟨(a, b), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩⟩, hab⟩⟩
  let propSets := (Finset.univ : Finset (Finset V)).filter (fun S => S.Nonempty ∧ S ≠ Finset.univ)
  have hprop_ne : propSets.Nonempty := ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCne, hCpr⟩⟩
  obtain ⟨A0, hA0, hmin_cut⟩ := Finset.exists_min_image propSets cut hprop_ne
  let minCuts := propSets.filter (fun S => cut S = cut A0)
  have hmin_ne : minCuts.Nonempty := ⟨A0, Finset.mem_filter.mpr ⟨hA0, rfl⟩⟩
  obtain ⟨A, hA_mem, hA_min_card⟩ := Finset.exists_min_image minCuts Finset.card hmin_ne
  have hA_prop : A.Nonempty ∧ A ≠ Finset.univ := (Finset.mem_filter.mp (Finset.mem_filter.mp hA_mem).1).2
  have hA_cut : cut A = cut A0 := (Finset.mem_filter.mp hA_mem).2
  have hle_C : cut A ≤ cut C := by
    rw [hA_cut]; exact hmin_cut C (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCne, hCpr⟩)
  have hatom : ∀ σ : G ≃g G,
      A.map σ.toEquiv.toEmbedding = A ∨ Disjoint A (A.map σ.toEquiv.toEmbedding) := by
    intro σ
    set B := A.map σ.toEquiv.toEmbedding
    have hB_card : B.card = A.card := Finset.card_map _
    have hB_cut : cut B = cut A := hcut_aut σ A
    by_cases hdisj : Disjoint A B
    · exact Or.inr hdisj
    · left
      by_contra hne_AB
      have hinter_ne : (A ∩ B).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hdisj
      have hinter_lt : (A ∩ B).card < A.card := by
        refine Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩)
        intro heq
        have hsub : A ⊆ B := Finset.inter_eq_left.mp heq
        exact hne_AB (Finset.eq_of_subset_of_card_le hsub (le_of_eq hB_card)).symm
      have hinter_pr : A ∩ B ≠ Finset.univ := by
        intro heq
        have := Finset.eq_univ_iff_forall.mpr fun x => Finset.inter_subset_left (heq ▸ Finset.mem_univ x)
        exact hA_prop.2 this
      have hinter_gt : cut A < cut (A ∩ B) := by
        have hge : cut A0 ≤ cut (A ∩ B) :=
          hmin_cut (A ∩ B) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinter_ne, hinter_pr⟩)
        have hne' : cut (A ∩ B) ≠ cut A0 := by
          intro heq
          have hmem : A ∩ B ∈ minCuts := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinter_ne, hinter_pr⟩, heq⟩
          have := hA_min_card (A ∩ B) hmem
          omega
        omega
      by_cases hun_eq : A ∪ B = Finset.univ
      ·
        have hAB_ne : (A \ B).Nonempty := by
          by_contra hem
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
          exact hne_AB (Finset.eq_of_subset_of_card_le hem (le_of_eq hB_card)).symm
        have hBA_ne : (B \ A).Nonempty := by
          by_contra hem
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
          exact hne_AB (Finset.eq_of_subset_of_card_le hem (le_of_eq hB_card.symm))
        have hAB_lt : (A \ B).card < A.card := by
          have := Finset.card_sdiff_add_card_inter A B
          have := Finset.card_pos.mpr hinter_ne; omega
        have hBA_lt : (B \ A).card < A.card := by
          have := Finset.card_sdiff_add_card_inter B A
          rw [Finset.inter_comm] at this
          have := Finset.card_pos.mpr hinter_ne; omega
        have hAB_pr : A \ B ≠ Finset.univ := fun heq =>
          hA_prop.2 (Finset.eq_univ_iff_forall.mpr fun x => Finset.sdiff_subset (heq ▸ Finset.mem_univ x))
        have hBA_pr : B \ A ≠ Finset.univ := fun heq => by
          have hBu : B = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x => Finset.sdiff_subset (heq ▸ Finset.mem_univ x)
          have : A.card = Fintype.card V := by rw [← hB_card, hBu, Finset.card_univ]
          exact hA_prop.2 (Finset.eq_univ_of_card A this)
        have hsub1 : cut (A ∩ (Finset.univ \ B)) + cut (A ∪ (Finset.univ \ B)) ≤ cut A + cut (Finset.univ \ B) :=
          cut_submodular G A (Finset.univ \ B)
        have h1 : A ∩ (Finset.univ \ B) = A \ B := by ext x; simp
        have h2 : A ∪ (Finset.univ \ B) = Finset.univ \ (B \ A) := by
          ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
        have hcB : cut (Finset.univ \ B) = cut B := cut_compl G B
        have hcBA : cut (Finset.univ \ (B \ A)) = cut (B \ A) := cut_compl G (B \ A)
        rw [h1, h2, hcB, hcBA] at hsub1
        have hgt1 : cut A < cut (A \ B) := by
          have hge := hmin_cut (A \ B) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB_ne, hAB_pr⟩)
          have hne' : cut (A \ B) ≠ cut A0 := by
            intro heq
            have := hA_min_card (A \ B) (Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB_ne, hAB_pr⟩, heq⟩)
            omega
          omega
        have hgt2 : cut A < cut (B \ A) := by
          have hge := hmin_cut (B \ A) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBA_ne, hBA_pr⟩)
          have hne' : cut (B \ A) ≠ cut A0 := by
            intro heq
            have := hA_min_card (B \ A) (Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBA_ne, hBA_pr⟩, heq⟩)
            omega
          omega
        omega
      · have hun_ne : (A ∪ B).Nonempty := hA_prop.1.mono Finset.subset_union_left
        have hge_un : cut A ≤ cut (A ∪ B) := by
          rw [hA_cut]; exact hmin_cut (A ∪ B) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hun_ne, hun_eq⟩)
        have hsub : cut (A ∩ B) + cut (A ∪ B) ≤ cut A + cut B := cut_submodular G A B
        omega
  let outDeg : V → Nat := fun v => ((Finset.univ \ A).filter (fun w => G.Adj v w)).card
  have hconst : ∀ u ∈ A, ∀ v ∈ A, outDeg u = outDeg v := by
    intro u hu v hv
    obtain ⟨σ, hσ⟩ := htrans u v
    have hfix : A.map σ.toEquiv.toEmbedding = A := by
      rcases hatom σ with heq | hdisj
      · exact heq
      · exfalso
        have hv1 : v ∈ A.map σ.toEquiv.toEmbedding := by
          rw [Finset.mem_map]; exact ⟨u, hu, hσ⟩
        exact Finset.disjoint_left.mp hdisj hv hv1
    refine Finset.card_bij (fun w _ => σ w) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hw ⊢
      refine ⟨?_, by rw [← hσ]; exact σ.map_rel_iff.mpr hw.2⟩
      intro hm
      rw [← hfix, Finset.mem_map] at hm
      obtain ⟨w', hw', hweq⟩ := hm
      exact hw.1 (σ.injective hweq ▸ hw')
    · intro w1 _ w2 _ h; exact σ.injective h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hw
      refine ⟨σ.symm w, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro hm
        have : w ∈ A.map σ.toEquiv.toEmbedding := by rw [Finset.mem_map]; exact ⟨σ.symm w, hm, by simp⟩
        rw [hfix] at this; exact hw.1 this
      · have : G.Adj (σ u) w := by rw [hσ]; exact hw.2
        have := σ.symm.map_rel_iff.mpr this
        simpa using this
  have hcut_eq_sum : cut A = ∑ v ∈ A, outDeg v := by
    have hbi : (A ×ˢ (Finset.univ \ A)).filter (fun p => G.Adj p.1 p.2) =
        A.biUnion (fun v => ((Finset.univ \ A).filter (fun w => G.Adj v w)).image (fun w => (v, w))) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨hu, hv⟩, hadj⟩; exact ⟨u, hu, v, ⟨hv, hadj⟩, rfl⟩
      · rintro ⟨u', hu', v', ⟨hv', hadj⟩, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨⟨hu', hv'⟩, hadj⟩
    dsimp only [cut]; rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro v1 _ v2 _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2
      exact hne (Prod.mk.inj hEq).1.symm
  obtain ⟨v0, hv0⟩ := hA_prop.1
  have hcut_mul : cut A = A.card * outDeg v0 := by
    rw [hcut_eq_sum]
    have : ∑ v ∈ A, outDeg v = ∑ _v ∈ A, outDeg v0 :=
      Finset.sum_congr rfl fun v hv => hconst v hv v0 hv0
    rw [this, Finset.sum_const, smul_eq_mul]
  have hout_pos : 1 ≤ outDeg v0 := by
    have hpos := hcut_pos A hA_prop.1 hA_prop.2
    rw [hcut_mul] at hpos
    by_contra h0; push_neg at h0
    have : outDeg v0 = 0 := by omega
    rw [this, mul_zero] at hpos; omega
  have hcut_ge_d : d ≤ cut A := by
    by_cases hAd : d ≤ A.card
    · rw [hcut_mul]; nlinarith
    · have hin : ((A.filter (fun w => G.Adj v0 w)).card) ≤ A.card - 1 := by
        have hsub : A.filter (fun w => G.Adj v0 w) ⊆ A.erase v0 := by
          intro w hw
          have hwA := (Finset.mem_filter.mp hw).1
          have hwadj := (Finset.mem_filter.mp hw).2
          exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hwadj).symm, hwA⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hv0] at this; exact this
      have hdeg_sp : (A.filter (fun w => G.Adj v0 w)).card + outDeg v0 = d := by
        have hdisj : Disjoint (A.filter (fun w => G.Adj v0 w)) ((Finset.univ \ A).filter (fun w => G.Adj v0 w)) :=
          Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) disjoint_sdiff_self_right
        have hun : A.filter (fun w => G.Adj v0 w) ∪ (Finset.univ \ A).filter (fun w => G.Adj v0 w) =
            Finset.univ.filter (fun w => G.Adj v0 w) := by
          ext w; simp; tauto
        rw [← Finset.card_union_of_disjoint hdisj, hun, hreg v0]
      have hAltd : A.card < d := not_le.mp hAd
      have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr hA_prop.1
      have hout_ge : d + 1 - A.card ≤ outDeg v0 := by omega
      rw [hcut_mul]
      have hquad : d ≤ A.card * (d + 1 - A.card) := by
        have hAltd : A.card < d := not_le.mp hAd
        have hmul : A.card * (d + 1 - A.card) = d + (A.card - 1) * (d - A.card) := by
          zify [hA_pos, le_of_lt hAltd, show A.card ≤ d + 1 by omega]; ring
        omega
      exact le_trans hquad (Nat.mul_le_mul_left _ hout_ge)
  exact le_trans hcut_ge_d hle_C

private lemma exists_kneser_matching (r : Nat) (hr : 2 ≤ r) :
    ∃ g : Fin (Nat.choose (2 * r + 1) r / 2) × Bool → Finset (Fin (2 * r + 1)),
      Function.Injective g ∧
      (∀ a, (g a).card = r) ∧
      (∀ i, Disjoint (g (i, false)) (g (i, true))) := by
  classical
  let V := {A : Finset (Fin (2 * r + 1)) // A.card = r}
  have hVcard : Fintype.card V = Nat.choose (2 * r + 1) r := by
    have hbij : (Finset.univ : Finset V).card = (Finset.univ.powersetCard r : Finset (Finset (Fin (2 * r + 1)))).card := by
      refine Finset.card_bij (fun A _ => A.1) ?_ ?_ ?_
      · intro A _; rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, A.2⟩
      · intro A _ B _ h; exact Subtype.ext h
      · intro A hA
        rw [Finset.mem_powersetCard] at hA
        exact ⟨⟨A, hA.2⟩, Finset.mem_univ _, rfl⟩
    rw [← Finset.card_univ, hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let G : SimpleGraph V :=
    { Adj := fun A B => Disjoint A.1 B.1
      symm := ⟨fun _ _ h => Disjoint.symm h⟩
      loopless := ⟨fun A h => by
        have := disjoint_self.mp h
        have h0 := A.2; rw [this] at h0; simp at h0; omega⟩ }
  have hreg : ∀ A : V, (Finset.univ.filter (fun B : V => G.Adj A B)).card = r + 1 := by
    intro A
    have hbij : (Finset.univ.filter (fun B : V => G.Adj A B)).card =
        ((Finset.univ \ A.1).powersetCard r).card := by
      refine Finset.card_bij (fun B _ => B.1) ?_ ?_ ?_
      · intro B hB
        have hdisj : Disjoint A.1 B.1 := (Finset.mem_filter.mp hB).2
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm =>
          Finset.disjoint_left.mp hdisj hm hx⟩, B.2⟩
      · intro B1 _ B2 _ h; exact Subtype.ext h
      · intro B hB
        rw [Finset.mem_powersetCard] at hB
        refine ⟨⟨B, hB.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        change Disjoint A.1 B; rw [Finset.disjoint_left]
        intro x hxA hxB; exact (Finset.mem_sdiff.mp (hB.1 hxB)).2 hxA
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A.1),
        Finset.card_univ, Fintype.card_fin, A.2]
    have h1 : 2 * r + 1 - r = r + 1 := by omega
    rw [h1, Nat.choose_succ_self_right]
  have hVne : Nonempty V := by
    have hne : (Finset.univ.powersetCard r : Finset (Finset (Fin (2 * r + 1)))).Nonempty := by
      rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_pos (by omega)
    obtain ⟨A, hA⟩ := hne
    exact ⟨⟨A, (Finset.mem_powersetCard.mp hA).2⟩⟩
  have hconn : G.Connected := by
    refine @SimpleGraph.Connected.mk V G ?_ hVne
    · intro A B
      suffices ∀ k : Nat, ∀ A B : V, (A.1 \ B.1).card ≤ k → G.Reachable A B from
        this (A.1 \ B.1).card A B le_rfl
      intro k
      induction k with
      | zero =>
        intro A B h0
        have hsub : A.1 ⊆ B.1 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0))
        have heq : A = B := Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [A.2, B.2]))
        rw [heq]
      | succ k ih =>
        intro A B hk
        by_cases h0 : (A.1 \ B.1).card = 0
        · exact ih A B (by omega)
        · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (A.1 \ B.1).card)
          have haA : a ∈ A.1 := (Finset.mem_sdiff.mp ha).1
          have haB : a ∉ B.1 := (Finset.mem_sdiff.mp ha).2
          have hBA_pos : 0 < (B.1 \ A.1).card := by
            have h1 := Finset.card_sdiff_add_card_inter A.1 B.1
            have h2 := Finset.card_sdiff_add_card_inter B.1 A.1
            rw [A.2] at h1; rw [Finset.inter_comm, B.2] at h2; omega
          obtain ⟨b, hb⟩ := Finset.card_pos.mp hBA_pos
          have hbB : b ∈ B.1 := (Finset.mem_sdiff.mp hb).1
          have hbA : b ∉ A.1 := (Finset.mem_sdiff.mp hb).2
          let C : V := ⟨Finset.univ \ insert b A.1, by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
                Finset.card_insert_of_notMem hbA, A.2]; omega⟩
          let A' : V := ⟨insert b (A.1.erase a), by
            rw [Finset.card_insert_of_notMem (fun hm => hbA (Finset.mem_of_mem_erase hm)),
                Finset.card_erase_of_mem haA, A.2]; omega⟩
          have hAC : G.Adj A C := by
            change Disjoint A.1 C.1; rw [Finset.disjoint_left]; intro x hxA hxC
            exact (Finset.mem_sdiff.mp hxC).2 (Finset.mem_insert_of_mem hxA)
          have hCA' : G.Adj C A' := by
            change Disjoint C.1 A'.1; rw [Finset.disjoint_right]; intro x hxA' hxC
            have hsub : A'.1 ⊆ insert b A.1 := by
              intro y hy; rcases Finset.mem_insert.mp hy with rfl | hm
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hm)
            exact (Finset.mem_sdiff.mp hxC).2 (hsub hxA')
          have hdec : (A'.1 \ B.1).card ≤ k := by
            have hsub : A'.1 \ B.1 ⊆ (A.1 \ B.1).erase a := by
              intro x hx
              have hx1 := (Finset.mem_sdiff.mp hx).1
              have hx2 := (Finset.mem_sdiff.mp hx).2
              rcases Finset.mem_insert.mp hx1 with rfl | hm
              · exact absurd hbB hx2
              · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hm).1,
                  Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hm, hx2⟩⟩
            have := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem ha] at this; omega
          exact (hAC.reachable.trans hCA'.reachable).trans (ih A' B hdec)

  have htrans : ∀ A B : V, ∃ σ : G ≃g G, σ A = B := by
    intro A B
    have he1 : Fintype.card {x : Fin (2 * r + 1) // x ∈ A.1} = Fintype.card {x : Fin (2 * r + 1) // x ∈ B.1} := by
      simp [A.2, B.2]
    have he2 : Fintype.card {x : Fin (2 * r + 1) // x ∉ A.1} = Fintype.card {x : Fin (2 * r + 1) // x ∉ B.1} := by
      have h1 : Fintype.card {x : Fin (2 * r + 1) // x ∉ A.1} = (Finset.univ \ A.1).card := by
        rw [Fintype.card_subtype]; congr 1; ext x; simp
      have h2 : Fintype.card {x : Fin (2 * r + 1) // x ∉ B.1} = (Finset.univ \ B.1).card := by
        rw [Fintype.card_subtype]; congr 1; ext x; simp
      rw [h1, h2, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_sdiff_of_subset (Finset.subset_univ _),
          A.2, B.2]
    let e1 := Fintype.equivOfCardEq he1
    let e2 := Fintype.equivOfCardEq he2
    let π : Equiv.Perm (Fin (2 * r + 1)) :=
      (Equiv.sumCompl (fun x : Fin (2 * r + 1) => x ∈ A.1)).symm.trans
      ((Equiv.sumCongr e1 e2).trans
      (Equiv.sumCompl (fun x : Fin (2 * r + 1) => x ∈ B.1)))
    have hπA : A.1.map π.toEmbedding = B.1 := by
      ext y
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, hxA, rfl⟩
        have : π x = (e1 ⟨x, hxA⟩).1 := by
          dsimp only [π]
          simp [Equiv.sumCompl_symm_apply_of_pos hxA]
        rw [this]; exact (e1 ⟨x, hxA⟩).2
      · intro hyB
        refine ⟨(e1.symm ⟨y, hyB⟩).1, (e1.symm ⟨y, hyB⟩).2, ?_⟩
        dsimp only [π]
        simp [Equiv.sumCompl_symm_apply_of_pos (e1.symm ⟨y, hyB⟩).2]
    let σV : V ≃ V :=
      { toFun := fun X => ⟨X.1.map π.toEmbedding, by rw [Finset.card_map, X.2]⟩
        invFun := fun X => ⟨X.1.map π.symm.toEmbedding, by rw [Finset.card_map, X.2]⟩
        left_inv := fun X => Subtype.ext (by ext y; simp)
        right_inv := fun X => Subtype.ext (by ext y; simp) }
    refine ⟨{ toEquiv := σV, map_rel_iff' := ?_ }, Subtype.ext hπA⟩
    intro X Y
    change Disjoint (X.1.map π.toEmbedding) (Y.1.map π.toEmbedding) ↔ Disjoint X.1 Y.1
    rw [Finset.disjoint_left, Finset.disjoint_left]
    constructor
    · intro h x hxX hxY
      exact h (Finset.mem_map_of_mem _ hxX) (Finset.mem_map_of_mem _ hxY)
    · intro h y hyX hyY
      obtain ⟨x1, hx1, rfl⟩ := Finset.mem_map.mp hyX
      obtain ⟨x2, hx2, heq⟩ := Finset.mem_map.mp hyY
      exact h hx1 (π.injective heq ▸ hx2)
  have hG_not_viol : ∀ u : Set V, u.Nonempty → ¬ G.IsTutteViolator u := by
    intro u hu_ne hviol
    rw [SimpleGraph.IsTutteViolator] at hviol
    set H := (⊤ : G.Subgraph).deleteVerts u
    let uFin : Finset V := u.toFinset
    have hu_card : u.ncard = uFin.card := by
      rw [Set.ncard_eq_toFinset_card']
    let compSet : H.coe.ConnectedComponent → Finset V := fun K =>
      Finset.univ.filter (fun v : V => ∃ hv : v ∈ H.verts, H.coe.connectedComponentMk ⟨v, hv⟩ = K)
    have hK_props : ∀ K : H.coe.ConnectedComponent,
        (compSet K).Nonempty ∧ compSet K ≠ Finset.univ ∧ Disjoint (compSet K) uFin := by
      intro K
      obtain ⟨⟨v, hv⟩, hvK⟩ := K.exists_rep
      have hv_in : v ∈ compSet K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hvK⟩
      have hdisj : Disjoint (compSet K) uFin := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨hxH, _⟩ := (Finset.mem_filter.mp hx1).2
        have hxu : x ∈ u := Set.mem_toFinset.mp hx2
        have : x ∉ u := (Set.mem_diff x).mp hxH |>.2
        exact this hxu
      refine ⟨⟨v, hv_in⟩, ?_, hdisj⟩
      intro heq
      obtain ⟨w, hw⟩ := hu_ne
      have hw1 : w ∈ uFin := Set.mem_toFinset.mpr hw
      have hw2 : w ∈ compSet K := heq ▸ Finset.mem_univ w
      exact Finset.disjoint_left.mp hdisj hw2 hw1
    have hK_disj : ∀ K1 K2 : H.coe.ConnectedComponent, K1 ≠ K2 → Disjoint (compSet K1) (compSet K2) := by
      intro K1 K2 hne
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨h1, heq1⟩ := (Finset.mem_filter.mp hx1).2
      obtain ⟨h2, heq2⟩ := (Finset.mem_filter.mp hx2).2
      exact hne (heq1.symm.trans heq2)
    have hK_edges_to_u : ∀ K : H.coe.ConnectedComponent, ∀ a ∈ compSet K, ∀ b ∉ compSet K,
        G.Adj a b → b ∈ uFin := by
      intro K a ha b hb hadj
      by_contra hnb
      have hb_nu : b ∉ u := fun hm => hnb (Set.mem_toFinset.mpr hm)
      have hbH : b ∈ H.verts := ⟨trivial, hb_nu⟩
      obtain ⟨haH, haK⟩ := (Finset.mem_filter.mp ha).2
      have hadjH : H.coe.Adj ⟨a, haH⟩ ⟨b, hbH⟩ := ⟨haH, hbH, hadj⟩
      have hreach : H.coe.Reachable ⟨a, haH⟩ ⟨b, hbH⟩ := hadjH.reachable
      have hbK : H.coe.connectedComponentMk ⟨b, hbH⟩ = K :=
        (SimpleGraph.ConnectedComponent.eq.mpr hreach.symm).trans haK
      exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbH, hbK⟩)
    let oddFin : Finset H.coe.ConnectedComponent := H.coe.oddComponents.toFinset
    have hodd_card : H.coe.oddComponents.ncard = oddFin.card := by
      rw [Set.ncard_eq_toFinset_card']
    have hcut_each : ∀ K ∈ oddFin, r + 1 ≤ ((compSet K ×ˢ uFin).filter (fun p => G.Adj p.1 p.2)).card := by
      intro K _
      obtain ⟨hne, hpr, _⟩ := hK_props K
      have hmader := mader_edge_cut G (r + 1) (by omega) hreg hconn htrans (compSet K) hne hpr
      have hsub : ((compSet K ×ˢ (Finset.univ \ compSet K)).filter (fun p => G.Adj p.1 p.2)) ⊆
          ((compSet K ×ˢ uFin).filter (fun p => G.Adj p.1 p.2)) := by
        intro ⟨a, b⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨⟨hp.1.1, hK_edges_to_u K a hp.1.1 b hp.1.2 hp.2⟩, hp.2⟩
      exact le_trans hmader (Finset.card_le_card hsub)
    have hsum_le : oddFin.card * (r + 1) ≤ uFin.card * (r + 1) := by
      have h1 : oddFin.card * (r + 1) ≤ ∑ K ∈ oddFin, ((compSet K ×ˢ uFin).filter (fun p => G.Adj p.1 p.2)).card := by
        calc oddFin.card * (r + 1) = ∑ _K ∈ oddFin, (r + 1) := by simp
          _ ≤ _ := Finset.sum_le_sum hcut_each
      have hbi_card : (∑ K ∈ oddFin, ((compSet K ×ˢ uFin).filter (fun p => G.Adj p.1 p.2)).card) =
          (oddFin.biUnion (fun K => (compSet K ×ˢ uFin).filter (fun p => G.Adj p.1 p.2))).card := by
        rw [Finset.card_biUnion]
        intro K1 _ K2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1' h2'
        exact Finset.disjoint_left.mp (hK_disj K1 K2 hne)
          (Finset.mem_product.mp (Finset.mem_filter.mp h1').1).1
          (Finset.mem_product.mp (Finset.mem_filter.mp h2').1).1
      have hsub_all : oddFin.biUnion (fun K => (compSet K ×ˢ uFin).filter (fun p => G.Adj p.1 p.2)) ⊆
          uFin.biUnion (fun v => (Finset.univ.filter (fun w => G.Adj v w)).image (fun w => (w, v))) := by
        intro ⟨a, b⟩ hp
        obtain ⟨K, _, hKp⟩ := Finset.mem_biUnion.mp hp
        have hbp := (Finset.mem_filter.mp hKp)
        rw [Finset.mem_biUnion]
        refine ⟨b, (Finset.mem_product.mp hbp.1).2, Finset.mem_image.mpr ⟨a, ?_, rfl⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbp.2.symm⟩
      have hrhs : (uFin.biUnion (fun v => (Finset.univ.filter (fun w => G.Adj v w)).image (fun w => (w, v)))).card ≤
          uFin.card * (r + 1) := by
        calc _ ≤ ∑ v ∈ uFin, ((Finset.univ.filter (fun w => G.Adj v w)).image (fun w => (w, v))).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ v ∈ uFin, (Finset.univ.filter (fun w => G.Adj v w)).card :=
              Finset.sum_le_sum fun v _ => Finset.card_image_le
          _ = ∑ _v ∈ uFin, (r + 1) := Finset.sum_congr rfl fun v _ => hreg v
          _ = uFin.card * (r + 1) := by simp
      rw [hbi_card] at h1
      exact le_trans h1 (le_trans (Finset.card_le_card hsub_all) hrhs)
    have hle := Nat.le_of_mul_le_mul_right hsum_le (by omega)
    rw [hu_card, hodd_card] at hviol
    omega
  have hextract : ∀ (M : G.Subgraph), M.IsMatching → 2 * (Fintype.card V / 2) ≤ M.verts.toFinset.card →
      ∃ g : Fin (Nat.choose (2 * r + 1) r / 2) × Bool → Finset (Fin (2 * r + 1)),
        Function.Injective g ∧ (∀ a, (g a).card = r) ∧ (∀ i, Disjoint (g (i, false)) (g (i, true))) := by
    intro M hM hMcard
    let eV := Fintype.equivFin V
    let E_M := (Finset.univ : Finset (V × V)).filter (fun p => eV p.1 < eV p.2 ∧ M.Adj p.1 p.2)
    have hEM_card : 2 * E_M.card = M.verts.toFinset.card := by
      let V_L := E_M.image Prod.fst
      let V_R := E_M.image Prod.snd
      have hdisj : Disjoint V_L V_R := by
        rw [Finset.disjoint_left]; intro v h1 h2
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨⟨c, d⟩, hcd, heq⟩ := Finset.mem_image.mp h2
        dsimp only at heq; subst heq
        have hab' := (Finset.mem_filter.mp hab).2
        have hcd' := (Finset.mem_filter.mp hcd).2
        have hcb : c = b := by
          obtain ⟨w, hw, huniq⟩ := hM (M.edge_vert hab'.2)
          exact (huniq c hcd'.2.symm).trans (huniq b hab'.2).symm
        subst hcb
        exact lt_asymm hab'.1 hcd'.1
      have hun : V_L ∪ V_R = M.verts.toFinset := by
        ext v
        simp only [V_L, V_R, Finset.mem_union, Finset.mem_image, Set.mem_toFinset]
        constructor
        · rintro (⟨⟨a, b⟩, hab, rfl⟩ | ⟨⟨a, b⟩, hab, rfl⟩)
          · exact M.edge_vert (Finset.mem_filter.mp hab).2.2
          · exact M.edge_vert (Finset.mem_filter.mp hab).2.2.symm
        · intro hv
          obtain ⟨w, hw, _⟩ := hM hv
          have hne : eV v ≠ eV w := fun h => G.ne_of_adj (M.adj_sub hw) (eV.injective h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · left; exact ⟨(v, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hw⟩, rfl⟩
          · right; exact ⟨(w, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hw.symm⟩, rfl⟩
      have hL : V_L.card = E_M.card := by
        refine Finset.card_image_of_injOn fun ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 hEq => ?_
        dsimp only at hEq; subst hEq
        have h1' := (Finset.mem_filter.mp h1).2.2
        have h2' := (Finset.mem_filter.mp h2).2.2
        obtain ⟨w, _, huniq⟩ := hM (M.edge_vert h1')
        have hb : b1 = b2 := (huniq b1 h1').trans (huniq b2 h2').symm
        subst hb; rfl
      have hR : V_R.card = E_M.card := by
        refine Finset.card_image_of_injOn fun ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 hEq => ?_
        dsimp only at hEq; subst hEq
        have h1' := (Finset.mem_filter.mp h1).2.2
        have h2' := (Finset.mem_filter.mp h2).2.2
        obtain ⟨w, _, huniq⟩ := hM (M.edge_vert h1'.symm)
        have ha : a1 = a2 := (huniq a1 h1'.symm).trans (huniq a2 h2'.symm).symm
        subst ha; rfl
      rw [← hun, Finset.card_union_of_disjoint hdisj, hL, hR]; omega
    have hge : Nat.choose (2 * r + 1) r / 2 ≤ E_M.card := by rw [← hVcard]; omega
    let enum := E_M.equivFin.symm
    let g : Fin (Nat.choose (2 * r + 1) r / 2) × Bool → Finset (Fin (2 * r + 1)) :=
      fun ⟨i, b⟩ =>
        let p := (enum (Fin.castLE hge i)).1
        if b then p.2.1 else p.1.1
    refine ⟨g, ?_, ?_, ?_⟩
    · intro ⟨i1, b1⟩ ⟨i2, b2⟩ hEq
      set p1 := enum (Fin.castLE hge i1)
      set p2 := enum (Fin.castLE hge i2)
      have hp1 := (Finset.mem_filter.mp p1.2).2
      have hp2 := (Finset.mem_filter.mp p2.2).2
      cases b1 <;> cases b2
      · simp only [g, Bool.false_eq_true, ↓reduceIte] at hEq
        have h1eq : p1.1.1 = p2.1.1 := Subtype.ext hEq
        obtain ⟨_, _, huniq⟩ := hM (M.edge_vert hp1.2)
        have h2eq : p1.1.2 = p2.1.2 := (huniq _ hp1.2).trans (huniq _ (h1eq ▸ hp2.2)).symm
        have hp_eq : p1 = p2 := Subtype.ext (Prod.ext h1eq h2eq)
        have hi_eq := Fin.castLE_injective hge (enum.injective hp_eq)
        rw [hi_eq]
      · simp only [g, Bool.false_eq_true, ↓reduceIte] at hEq
        have h12 : p1.1.1 = p2.1.2 := Subtype.ext hEq
        obtain ⟨_, _, huniq⟩ := hM (M.edge_vert hp1.2)
        have hba : p1.1.2 = p2.1.1 := (huniq _ hp1.2).trans (huniq _ (h12 ▸ hp2.2.symm)).symm
        rw [h12, hba] at hp1
        exact absurd hp1.1 (lt_asymm hp2.1)
      · simp only [g, Bool.false_eq_true, ↓reduceIte] at hEq
        have h12 : p1.1.2 = p2.1.1 := Subtype.ext hEq
        obtain ⟨_, _, huniq⟩ := hM (M.edge_vert hp2.2)
        have hba : p2.1.2 = p1.1.1 := (huniq _ hp2.2).trans (huniq _ (h12.symm ▸ hp1.2.symm)).symm
        rw [h12, ← hba] at hp1
        exact absurd hp1.1 (lt_asymm hp2.1)
      · simp only [g, ↓reduceIte] at hEq
        have h2eq : p1.1.2 = p2.1.2 := Subtype.ext hEq
        obtain ⟨_, _, huniq⟩ := hM (M.edge_vert hp1.2.symm)
        have h1eq : p1.1.1 = p2.1.1 := (huniq _ hp1.2.symm).trans (huniq _ (h2eq ▸ hp2.2.symm)).symm
        have hp_eq : p1 = p2 := Subtype.ext (Prod.ext h1eq h2eq)
        have hi_eq := Fin.castLE_injective hge (enum.injective hp_eq)
        rw [hi_eq]
    · intro ⟨i, b⟩
      cases b <;> simp [g, (enum (Fin.castLE hge i)).1.1.2, (enum (Fin.castLE hge i)).1.2.2]
    · intro i
      have hp := (Finset.mem_filter.mp (enum (Fin.castLE hge i)).2).2.2
      exact M.adj_sub hp
  by_cases heven : Even (Fintype.card V)
  · have hno_viol : ∀ u : Set V, ¬ G.IsTutteViolator u := by
      intro u
      by_cases hu : u.Nonempty
      · exact hG_not_viol u hu
      · rw [Set.not_nonempty_iff_eq_empty] at hu; subst hu
        intro hviol
        rw [SimpleGraph.IsTutteViolator, Set.ncard_empty] at hviol
        have hodd_empty : ((⊤ : G.Subgraph).deleteVerts ∅).coe.oddComponents = ∅ := by
          ext K
          simp only [Set.mem_empty_iff_false, iff_false, SimpleGraph.oddComponents, Set.mem_setOf_eq]
          intro hodd
          have hsupp_eq : K.supp = Set.univ := by
            ext x
            simp only [Set.mem_univ, iff_true, SimpleGraph.ConnectedComponent.mem_supp_iff]
            obtain ⟨y, hy⟩ := K.exists_rep
            rw [← hy]
            change ((⊤ : G.Subgraph).deleteVerts ∅).coe.connectedComponentMk x = ((⊤ : G.Subgraph).deleteVerts ∅).coe.connectedComponentMk y
            rw [SimpleGraph.ConnectedComponent.eq]
            obtain ⟨p⟩ := hconn x.1 y.1
            have hwalk : ∀ {a b : V} (q : G.Walk a b),
                ∀ (ha : a ∈ ((⊤ : G.Subgraph).deleteVerts ∅).verts)
                  (hb : b ∈ ((⊤ : G.Subgraph).deleteVerts ∅).verts),
                ((⊤ : G.Subgraph).deleteVerts ∅).coe.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
              intro a b q
              induction q with
              | nil => intro _ _; rfl
              | @cons a mid _ hadj q' ih =>
                intro ha hb
                have hmid : mid ∈ ((⊤ : G.Subgraph).deleteVerts ∅).verts := ⟨trivial, Set.notMem_empty _⟩
                have hstep : ((⊤ : G.Subgraph).deleteVerts ∅).coe.Adj ⟨a, ha⟩ ⟨mid, hmid⟩ :=
                  ⟨ha, hmid, hadj⟩
                exact hstep.reachable.trans (ih hmid hb)
            exact hwalk p x.2 y.2
          rw [hsupp_eq, Set.ncard_univ] at hodd
          have hcard_coe : Nat.card ((⊤ : G.Subgraph).deleteVerts ∅).verts = Fintype.card V := by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
            have : (Finset.univ.filter (fun v : V => v ∈ ((⊤ : G.Subgraph).deleteVerts ∅).verts)) = Finset.univ := by
              ext v; simp [SimpleGraph.Subgraph.deleteVerts]
            rw [this, Finset.card_univ]
          rw [hcard_coe] at hodd
          exact (Nat.not_odd_iff_even.mpr heven) hodd
        rw [hodd_empty, Set.ncard_empty] at hviol; omega
    obtain ⟨M, hM⟩ := SimpleGraph.tutte.mpr hno_viol
    refine hextract M hM.1 ?_
    have hMv : M.verts.toFinset = Finset.univ := by
      ext v; simp [hM.2 v]
    rw [hMv, Finset.card_univ]; omega
  ·
    let G' : SimpleGraph (Option V) :=
      { Adj := fun a b =>
          match a, b with
          | none, none => False
          | none, some _ => True
          | some _, none => True
          | some u, some v => G.Adj u v
        symm := ⟨fun a b h => by cases a <;> cases b <;> first | exact h | exact h.symm⟩
        loopless := ⟨fun a h => by cases a <;> [exact h; exact G.loopless.irrefl _ h]⟩ }
    have hno_viol' : ∀ u : Set (Option V), ¬ G'.IsTutteViolator u := by
      intro u hviol
      rw [SimpleGraph.IsTutteViolator] at hviol
      set H' := (⊤ : G'.Subgraph).deleteVerts u
      by_cases hnone : (none : Option V) ∈ u
      ·
        let u0 : Set V := {v : V | some v ∈ u}
        have hu_card : u.ncard = u0.ncard + 1 := by
          have heq : u = insert none (some '' u0) := by
            ext x; cases x
            · simp [hnone]
            · simp [u0]
          rw [heq, Set.ncard_insert_of_notMem (by simp), Set.ncard_image_of_injective _ (Option.some_injective V)]
        set H0 := (⊤ : G.Subgraph).deleteVerts u0
        let eVert : H0.verts ≃ H'.verts :=
          { toFun := fun ⟨v, hv⟩ => ⟨some v, ⟨trivial, fun hm => hv.2 hm⟩⟩
            invFun := fun ⟨x, hx⟩ =>
              match x, hx with
              | none, hx => False.elim (hx.2 hnone)
              | some v, hx => ⟨v, ⟨trivial, fun hm => hx.2 hm⟩⟩
            left_inv := fun ⟨v, _⟩ => rfl
            right_inv := fun ⟨x, hx⟩ => by cases x with | none => exact False.elim (hx.2 hnone) | some v => rfl }
        let iso : H0.coe ≃g H'.coe :=
          { toEquiv := eVert
            map_rel_iff' := by
              intro ⟨v1, hv1⟩ ⟨v2, hv2⟩
              change H'.Adj (some v1) (some v2) ↔ H0.Adj v1 v2
              constructor
              · intro h; exact ⟨hv1, hv2, h.2.2⟩
              · intro h; exact ⟨⟨trivial, fun hm => hv1.2 hm⟩, ⟨trivial, fun hm => hv2.2 hm⟩, h.2.2⟩ }
        have hodd_eq : H'.coe.oddComponents.ncard = H0.coe.oddComponents.ncard := by
          let eComp : H0.coe.ConnectedComponent ≃ H'.coe.ConnectedComponent :=
            { toFun := SimpleGraph.ConnectedComponent.map iso.toHom
              invFun := SimpleGraph.ConnectedComponent.map iso.symm.toHom
              left_inv := fun K => by
                obtain ⟨v, hv⟩ := K.exists_rep
                rw [← hv]
                change H0.coe.connectedComponentMk (iso.symm (iso v)) = H0.coe.connectedComponentMk v
                rw [iso.symm_apply_apply]
              right_inv := fun K => by
                obtain ⟨v, hv⟩ := K.exists_rep
                rw [← hv]
                change H'.coe.connectedComponentMk (iso (iso.symm v)) = H'.coe.connectedComponentMk v
                rw [iso.apply_symm_apply] }
          have himg : eComp '' H0.coe.oddComponents = H'.coe.oddComponents := by
            ext K'
            constructor
            · rintro ⟨K, hK, rfl⟩
              change Odd (eComp K).supp.ncard
              have hsupp : (eComp K).supp = iso '' K.supp := by
                ext y
                simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_image]
                obtain ⟨x, hx⟩ := K.exists_rep
                rw [← hx]
                change H'.coe.connectedComponentMk y = H'.coe.connectedComponentMk (iso x) ↔
                  ∃ z, H0.coe.connectedComponentMk z = H0.coe.connectedComponentMk x ∧ iso z = y
                simp only [SimpleGraph.ConnectedComponent.eq]
                constructor
                · intro hy
                  refine ⟨iso.symm y, ?_, iso.apply_symm_apply y⟩
                  simpa [iso.symm_apply_apply] using hy.map iso.symm.toHom
                · rintro ⟨z, hz, rfl⟩
                  exact hz.map iso.toHom
              rw [hsupp, Set.ncard_image_of_injective _ iso.injective]
              exact hK
            · intro hK'
              refine ⟨eComp.symm K', ?_, eComp.apply_symm_apply K'⟩
              change Odd (eComp.symm K').supp.ncard
              have hsupp : (eComp.symm K').supp = iso.symm '' K'.supp := by
                ext y
                simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_image]
                obtain ⟨x, hx⟩ := K'.exists_rep
                rw [← hx]
                change H0.coe.connectedComponentMk y = H0.coe.connectedComponentMk (iso.symm x) ↔
                  ∃ z, H'.coe.connectedComponentMk z = H'.coe.connectedComponentMk x ∧ iso.symm z = y
                simp only [SimpleGraph.ConnectedComponent.eq]
                constructor
                · intro hy
                  refine ⟨iso y, ?_, iso.symm_apply_apply y⟩
                  simpa [iso.apply_symm_apply] using hy.map iso.toHom
                · rintro ⟨z, hz, rfl⟩
                  exact hz.map iso.symm.toHom
              rw [hsupp, Set.ncard_image_of_injective _ iso.symm.injective]
              exact hK'
          rw [← himg, Set.ncard_image_of_injective _ eComp.injective]
        rw [hu_card, hodd_eq] at hviol
        dsimp only [H0] at hviol
        by_cases hu0 : u0.Nonempty
        · have hnv := hG_not_viol u0 hu0
          rw [SimpleGraph.IsTutteViolator] at hnv
          omega
        · rw [Set.not_nonempty_iff_eq_empty] at hu0
          have hcard1 : H0.coe.oddComponents.ncard ≤ 1 := by
            have hconn0 : ∀ x y : H0.verts, H0.coe.Reachable x y := by
              intro ⟨a, ha⟩ ⟨b, hb⟩
              obtain ⟨p⟩ := hconn a b
              have hwalk : ∀ {x y : V} (q : G.Walk x y),
                  ∀ (hx : x ∈ H0.verts) (hy : y ∈ H0.verts), H0.coe.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
                intro x y q
                induction q with
                | nil => intro _ _; rfl
                | @cons x mid _ hadj q' ih =>
                  intro hx hy
                  have hmid : mid ∈ H0.verts := ⟨trivial, by rw [hu0]; exact Set.notMem_empty _⟩
                  have hstep : H0.coe.Adj ⟨x, hx⟩ ⟨mid, hmid⟩ := ⟨hx, hmid, hadj⟩
                  exact hstep.reachable.trans (ih hmid hy)
              exact hwalk p ha hb
            rw [Set.ncard_le_one_iff_eq]
            by_cases hem : H0.coe.oddComponents = ∅
            · exact Or.inl hem
            · right
              obtain ⟨K0, hK0⟩ := Set.nonempty_iff_ne_empty.mpr hem
              refine ⟨K0, ?_⟩
              ext K
              simp only [Set.mem_singleton_iff]
              constructor
              · intro _
                obtain ⟨x, rfl⟩ := K.exists_rep
                obtain ⟨y, rfl⟩ := K0.exists_rep
                exact SimpleGraph.ConnectedComponent.eq.mpr (hconn0 x y)
              · rintro rfl; exact hK0
          dsimp only [H0] at hcard1; omega
      ·
        have hnone_v : (none : Option V) ∈ H'.verts := ⟨trivial, hnone⟩
        have hconn' : ∀ x y : H'.verts, H'.coe.Reachable x y := by
          have hto_none : ∀ x : H'.verts, H'.coe.Reachable ⟨none, hnone_v⟩ x := by
            intro ⟨x, hx⟩
            cases x with
            | none => rfl
            | some v =>
              have hadj : H'.coe.Adj ⟨none, hnone_v⟩ ⟨some v, hx⟩ := ⟨hnone_v, hx, trivial⟩
              exact hadj.reachable
          intro x y; exact (hto_none x).symm.trans (hto_none y)
        by_cases hu_ne : u.Nonempty
        · have hu1 : 1 ≤ u.ncard := (Set.ncard_pos (Set.toFinite u)).mpr hu_ne
          have hcard1 : H'.coe.oddComponents.ncard ≤ 1 := by
            rw [Set.ncard_le_one_iff_eq]
            by_cases hem : H'.coe.oddComponents = ∅
            · exact Or.inl hem
            · right
              obtain ⟨K0, hK0⟩ := Set.nonempty_iff_ne_empty.mpr hem
              refine ⟨K0, ?_⟩
              ext K; simp only [Set.mem_singleton_iff]
              constructor
              · intro _
                obtain ⟨x, rfl⟩ := K.exists_rep
                obtain ⟨y, rfl⟩ := K0.exists_rep
                exact SimpleGraph.ConnectedComponent.eq.mpr (hconn' x y)
              · rintro rfl; exact hK0
          omega
        · rw [Set.not_nonempty_iff_eq_empty] at hu_ne; subst hu_ne
          rw [Set.ncard_empty] at hviol
          have hodd_empty : H'.coe.oddComponents = ∅ := by
            ext K
            simp only [Set.mem_empty_iff_false, iff_false, SimpleGraph.oddComponents, Set.mem_setOf_eq]
            intro hodd
            have hsupp : K.supp = Set.univ := by
              ext x; simp only [Set.mem_univ, iff_true, SimpleGraph.ConnectedComponent.mem_supp_iff]
              obtain ⟨y, rfl⟩ := K.exists_rep
              exact SimpleGraph.ConnectedComponent.eq.mpr (hconn' x y)
            rw [hsupp, Set.ncard_univ] at hodd
            have hcard_e : Nat.card H'.verts = Fintype.card V + 1 := by
              rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
              have : (Finset.univ.filter (fun x : Option V => x ∈ H'.verts)) = Finset.univ := by
                ext x; simp [H', SimpleGraph.Subgraph.deleteVerts]
              rw [this, Finset.card_univ, Fintype.card_option]
            rw [hcard_e] at hodd
            have hvOdd : Odd (Fintype.card V) := Nat.not_even_iff_odd.mp heven
            obtain ⟨k, hk⟩ := hvOdd
            rw [hk] at hodd
            obtain ⟨j, hj⟩ := hodd
            omega
          rw [hodd_empty, Set.ncard_empty] at hviol; omega
    obtain ⟨M', hM'⟩ := SimpleGraph.tutte.mpr hno_viol'
    obtain ⟨w0, hw0, _⟩ := hM'.1 (hM'.2 none)
    cases hw0_cases : w0 with
    | none => exact absurd (hw0_cases ▸ hw0) (M'.loopless.irrefl none)
    | some v0 =>
      rw [hw0_cases] at hw0
      let M : G.Subgraph :=
        { verts := {v : V | v ≠ v0}
          Adj := fun a b => M'.Adj (some a) (some b)
          adj_sub := fun h => M'.adj_sub h
          edge_vert := by
            intro a b h heq; subst a
            obtain ⟨w, _, huniq⟩ := hM'.1 (hM'.2 (some v0))
            have h1 : none = w := huniq none hw0.symm
            have h2 : some b = w := huniq (some b) h
            rw [← h1] at h2; cases h2
          symm := ⟨fun _ _ h => M'.symm.symm _ _ h⟩ }
      have hM_match : M.IsMatching := by
        intro v hv
        obtain ⟨w, hw, huniq⟩ := hM'.1 (hM'.2 (some v))
        cases hw_c : w with
        | none =>
          rw [hw_c] at hw
          obtain ⟨w', _, huniq0⟩ := hM'.1 (hM'.2 none)
          have : some v = some v0 := (huniq0 (some v) hw.symm).trans (huniq0 (some v0) hw0).symm
          exact absurd (Option.some.inj this) hv
        | some u =>
          rw [hw_c] at hw
          refine ⟨u, hw, fun u' hu' => ?_⟩
          have : some u' = some u := (huniq (some u') hu').trans (huniq (some u) hw).symm
          exact Option.some.inj this
      refine hextract M hM_match ?_
      have hle : 2 * (Fintype.card V / 2) ≤ (Finset.univ.erase v0).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ]
        have hvOdd : Odd (Fintype.card V) := Nat.not_even_iff_odd.mp heven
        obtain ⟨k, hk⟩ := hvOdd
        omega
      refine le_trans hle (le_of_eq ?_)
      congr 1; ext v; simp [M]

private lemma shrink_pairs {t m M : Nat} (hle : m ≤ M)
    (h : ∃ f : Fin M × Bool → Finset (Fin t),
      Function.Injective f ∧ (∀ a, (f a).Nonempty) ∧
      (∀ i, Disjoint (f (i, false)) (f (i, true)) ∧ f (i, false) ∪ f (i, true) ≠ Finset.univ) ∧
      ∀ a i, let u := f (i, false) ∪ f (i, true); f a ≠ u ∧ f a ≠ Finset.univ \ u) :
    ∃ f : Fin m × Bool → Finset (Fin t),
      Function.Injective f ∧ (∀ a, (f a).Nonempty) ∧
      (∀ i, Disjoint (f (i, false)) (f (i, true)) ∧ f (i, false) ∪ f (i, true) ≠ Finset.univ) ∧
      ∀ a i, let u := f (i, false) ∪ f (i, true); f a ≠ u ∧ f a ≠ Finset.univ \ u := by
  obtain ⟨f, hinj, hne, hpair, hexcl⟩ := h
  refine ⟨fun ⟨i, b⟩ => f (Fin.castLE hle i, b), ?_, ?_, ?_, ?_⟩
  · intro ⟨i1, b1⟩ ⟨i2, b2⟩ hEq
    have := hinj hEq
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (Fin.castLE_injective hle this.1) this.2
  · intro ⟨i, b⟩; exact hne (Fin.castLE hle i, b)
  · intro i; exact hpair (Fin.castLE hle i)
  · intro ⟨j, b⟩ i; exact hexcl (Fin.castLE hle j, b) (Fin.castLE hle i)

private lemma lower_bound_small (t m : Nat) (ht : 3 ≤ t) (hm : m + 1 ≤ 2 ^ (t - 2)) :
    ∃ f : Fin m × Bool → Finset (Fin t),
      Function.Injective f ∧ (∀ a, (f a).Nonempty) ∧
      (∀ i, Disjoint (f (i, false)) (f (i, true)) ∧ f (i, false) ∪ f (i, true) ≠ Finset.univ) ∧
      ∀ a i, let u := f (i, false) ∪ f (i, true); f a ≠ u ∧ f a ≠ Finset.univ \ u := by
  classical
  apply shrink_pairs (M := 2 ^ (t - 2) - 1) (by omega)
  let x0 : Fin t := ⟨0, by omega⟩
  let x1 : Fin t := ⟨1, by omega⟩
  have hx01 : x0 ≠ x1 := by intro h; have := congrArg Fin.val h; simp [x0, x1] at this
  let U0 : Finset (Fin t) := Finset.univ.erase x0
  let R : Finset (Fin t) := U0.erase x1
  have hRcard : R.card = t - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx01.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  let P := R.powerset.erase R
  have hPcard : P.card = 2 ^ (t - 2) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_powerset.mpr le_rfl), Finset.card_powerset, hRcard]
  let enum := (P.equivFin.trans (finCongr hPcard)).symm
  let f : Fin (2 ^ (t - 2) - 1) × Bool → Finset (Fin t) := fun ⟨i, b⟩ =>
    let S := (enum i).1
    if b then U0 \ insert x1 S else insert x1 S
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro ⟨i1, b1⟩ ⟨i2, b2⟩ hEq
    set S1 := (enum i1).1
    set S2 := (enum i2).1
    have hS1R : S1 ⊆ R := Finset.mem_powerset.mp (Finset.mem_of_mem_erase (enum i1).2)
    have hS2R : S2 ⊆ R := Finset.mem_powerset.mp (Finset.mem_of_mem_erase (enum i2).2)
    have hx1_nS1 : x1 ∉ S1 := fun hm => (Finset.mem_erase.mp (hS1R hm)).1 rfl
    have hx1_nS2 : x1 ∉ S2 := fun hm => (Finset.mem_erase.mp (hS2R hm)).1 rfl
    cases b1 <;> cases b2
    · simp only [f, Bool.false_eq_true, ↓reduceIte] at hEq
      have hS_eq : S1 = S2 := by
        ext x
        by_cases hx : x = x1
        · subst hx; simp [hx1_nS1, hx1_nS2]
        · have : x ∈ insert x1 S1 ↔ x ∈ insert x1 S2 := by rw [hEq]
          simp [hx] at this; exact this
      exact Prod.ext (enum.injective (Subtype.ext hS_eq)) rfl
    · simp only [f, Bool.false_eq_true, ↓reduceIte] at hEq
      have h1 : x1 ∈ insert x1 S1 := Finset.mem_insert_self _ _
      rw [hEq] at h1
      exact absurd (Finset.mem_insert_self _ _) (Finset.mem_sdiff.mp h1).2
    · simp only [f, Bool.false_eq_true, ↓reduceIte] at hEq
      have h1 : x1 ∈ insert x1 S2 := Finset.mem_insert_self _ _
      rw [← hEq] at h1
      exact absurd (Finset.mem_insert_self _ _) (Finset.mem_sdiff.mp h1).2
    · simp only [f, ↓reduceIte] at hEq
      have hsub1 : insert x1 S1 ⊆ U0 := Finset.insert_subset_iff.mpr
        ⟨Finset.mem_erase.mpr ⟨hx01.symm, Finset.mem_univ _⟩, hS1R.trans (Finset.erase_subset _ _)⟩
      have hsub2 : insert x1 S2 ⊆ U0 := Finset.insert_subset_iff.mpr
        ⟨Finset.mem_erase.mpr ⟨hx01.symm, Finset.mem_univ _⟩, hS2R.trans (Finset.erase_subset _ _)⟩
      have hins : insert x1 S1 = insert x1 S2 := by
        ext x
        by_cases hxU : x ∈ U0
        · have : x ∈ U0 \ insert x1 S1 ↔ x ∈ U0 \ insert x1 S2 := by rw [hEq]
          simp only [Finset.mem_sdiff, hxU, true_and] at this; tauto
        · exact ⟨fun h => absurd (hsub1 h) hxU, fun h => absurd (hsub2 h) hxU⟩
      have hS_eq : S1 = S2 := by
        ext x
        by_cases hx : x = x1
        · subst hx; simp [hx1_nS1, hx1_nS2]
        · have : x ∈ insert x1 S1 ↔ x ∈ insert x1 S2 := by rw [hins]
          simp [hx] at this; exact this
      exact Prod.ext (enum.injective (Subtype.ext hS_eq)) rfl
  · intro ⟨i, b⟩
    set S := (enum i).1
    have hSR : S ⊆ R := Finset.mem_powerset.mp (Finset.mem_of_mem_erase (enum i).2)
    have hSne : S ≠ R := Finset.ne_of_mem_erase (enum i).2
    cases b
    · simp only [f, Bool.false_eq_true, ↓reduceIte]; exact ⟨x1, Finset.mem_insert_self _ _⟩
    · simp only [f, ↓reduceIte]
      have hne : (R \ S).Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
        exact hSne (Finset.Subset.antisymm hSR hem)
      obtain ⟨y, hy⟩ := hne
      refine ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hy).1, ?_⟩⟩
      simp only [Finset.mem_insert, not_or]
      exact ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).1, (Finset.mem_sdiff.mp hy).2⟩
  · intro i
    set S := (enum i).1
    have hSR : S ⊆ R := Finset.mem_powerset.mp (Finset.mem_of_mem_erase (enum i).2)
    have hsub : insert x1 S ⊆ U0 := Finset.insert_subset_iff.mpr
      ⟨Finset.mem_erase.mpr ⟨hx01.symm, Finset.mem_univ _⟩, hSR.trans (Finset.erase_subset _ _)⟩
    simp only [f, Bool.false_eq_true, ↓reduceIte]
    refine ⟨Finset.disjoint_sdiff, ?_⟩
    rw [Finset.union_sdiff_of_subset hsub]
    intro heq
    have : x0 ∈ U0 := heq ▸ Finset.mem_univ x0
    exact (Finset.mem_erase.mp this).1 rfl
  · intro ⟨j, b⟩ i
    set Si := (enum i).1
    have hSiR : Si ⊆ R := Finset.mem_powerset.mp (Finset.mem_of_mem_erase (enum i).2)
    have hsubi : insert x1 Si ⊆ U0 := Finset.insert_subset_iff.mpr
      ⟨Finset.mem_erase.mpr ⟨hx01.symm, Finset.mem_univ _⟩, hSiR.trans (Finset.erase_subset _ _)⟩
    have hu : f (i, false) ∪ f (i, true) = U0 := by
      simp only [f, Bool.false_eq_true, ↓reduceIte]
      exact Finset.union_sdiff_of_subset hsubi
    have hcomp : Finset.univ \ U0 = {x0} := by
      ext x; simp [U0]
    dsimp only
    rw [hu, hcomp]
    set Sj := (enum j).1
    have hSjR : Sj ⊆ R := Finset.mem_powerset.mp (Finset.mem_of_mem_erase (enum j).2)
    have hSjne : Sj ≠ R := Finset.ne_of_mem_erase (enum j).2
    have hsubj : insert x1 Sj ⊆ U0 := Finset.insert_subset_iff.mpr
      ⟨Finset.mem_erase.mpr ⟨hx01.symm, Finset.mem_univ _⟩, hSjR.trans (Finset.erase_subset _ _)⟩
    cases b
    · simp only [f, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · intro heq
        apply hSjne
        apply Finset.Subset.antisymm hSjR
        intro y hyR
        have hyU : y ∈ U0 := Finset.mem_of_mem_erase hyR
        rw [← heq] at hyU
        rcases Finset.mem_insert.mp hyU with rfl | hm
        · exact absurd rfl (Finset.mem_erase.mp hyR).1
        · exact hm
      · intro heq
        have : x0 ∈ insert x1 Sj := heq ▸ Finset.mem_singleton_self x0
        exact (Finset.mem_erase.mp (hsubj this)).1 rfl
    · simp only [f, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · intro heq
        have hx1U : x1 ∈ U0 := Finset.mem_erase.mpr ⟨hx01.symm, Finset.mem_univ _⟩
        have : x1 ∈ U0 \ insert x1 Sj := by rw [heq]; exact hx1U
        exact (Finset.mem_sdiff.mp this).2 (Finset.mem_insert_self _ _)
      · intro heq
        have : x0 ∈ U0 \ insert x1 Sj := heq ▸ Finset.mem_singleton_self x0
        exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp this).1).1 rfl

private lemma lower_bound_even (r m : Nat) (hr : 3 ≤ r)
    (hm : 2 * m + Nat.choose (2 * r) r + 2 * (2 * r) + 2 ≤ 2 ^ (2 * r) + 2) :
    ∃ f : Fin m × Bool → Finset (Fin (2 * r)),
      Function.Injective f ∧ (∀ a, (f a).Nonempty) ∧
      (∀ i, Disjoint (f (i, false)) (f (i, true)) ∧ f (i, false) ∪ f (i, true) ≠ Finset.univ) ∧
      ∀ a i, let u := f (i, false) ∪ f (i, true); f a ≠ u ∧ f a ≠ Finset.univ \ u := by
  classical
  let Small : Finset (Finset (Fin (2 * r))) :=
    (Finset.univ : Finset (Finset (Fin (2 * r)))).filter (fun A => 2 ≤ A.card ∧ A.card ≤ r - 1)
  have hSmall_card : Small.card = ∑ k ∈ Finset.range r, Nat.choose (2 * r) k - (1 + 2 * r) := by
    have hsp : Small = ((Finset.range r).biUnion (fun k => Finset.univ.powersetCard k)) \
        (insert ∅ (Finset.univ.powersetCard 1)) := by
      ext A
      simp only [Small, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ,
        Finset.mem_insert]
      constructor
      · intro ⟨h2, hr1⟩
        refine ⟨⟨A.card, by omega, rfl⟩, ?_⟩
        rintro (rfl | h1)
        · simp at h2
        · omega
      · rintro ⟨⟨k, hk, hAk⟩, hnot⟩
        push_neg at hnot
        have hpos : 0 < A.card := Finset.card_pos.mpr hnot.1
        omega
    have hsub : insert (∅ : Finset (Fin (2 * r))) (Finset.univ.powersetCard 1) ⊆
        (Finset.range r).biUnion (fun k => (Finset.univ.powersetCard k : Finset (Finset (Fin (2 * r))))) := by
      intro A hA
      rw [Finset.mem_biUnion]
      rcases Finset.mem_insert.mp hA with rfl | h1
      · exact ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
      · exact ⟨1, Finset.mem_range.mpr (by omega), h1⟩
    rw [hsp, Finset.card_sdiff_of_subset hsub]
    have hbi : ((Finset.range r).biUnion (fun k =>
        (Finset.univ.powersetCard k : Finset (Finset (Fin (2 * r)))))).card =
        ∑ k ∈ Finset.range r, Nat.choose (2 * r) k := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      · intro k1 _ k2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro A h1 h2
        rw [Finset.mem_powersetCard] at h1 h2; omega
    have h1 : (insert (∅ : Finset (Fin (2 * r))) ((Finset.univ : Finset (Fin (2 * r))).powersetCard 1)).card = 1 + 2 * r := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin, Nat.choose_one_right]; omega
    rw [hbi, h1]
  have hm_le : m ≤ Small.card + 1 := by
    have hsum := sum_choose_lt_half (2 * r)
    have hdiv : (2 * r) / 2 = r := by omega
    have hmod : (2 * r) % 2 = 0 := by omega
    rw [if_pos hmod, hdiv] at hsum
    have hge1 : 1 + 2 * r ≤ ∑ k ∈ Finset.range r, Nat.choose (2 * r) k := by
      have h01 : Finset.range 2 ⊆ Finset.range r := Finset.range_mono (by omega)
      have := Finset.sum_le_sum_of_subset (f := fun k => Nat.choose (2 * r) k) h01
      rw [Finset.sum_range_succ, Finset.sum_range_one] at this
      simp at this; omega
    omega
  apply shrink_pairs (M := Small.card + 1) hm_le
  have hphi_ex : ∀ k : Nat, 2 * k < 2 * r - 1 →
      ∃ φ : {A : Finset (Fin (2 * r - 1)) // A.card = k} →
            {B : Finset (Fin (2 * r - 1)) // B.card = k + 1},
        Function.Injective φ ∧ ∀ A, A.1 ⊆ (φ A).1 :=
    fun k hk => exists_step_up (2 * r - 1) k hk
  choose phi hphi_inj hphi_sub using hphi_ex
  let x0 : Fin (2 * r) := ⟨0, by omega⟩
  let shift : Fin (2 * r - 1) ↪ Fin (2 * r) :=
    ⟨fun i => ⟨i.1 + 1, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let drop0 : Finset (Fin (2 * r)) → Finset (Fin (2 * r - 1)) := fun A =>
    Finset.univ.filter (fun i => shift i ∈ A)
  have hdrop_card : ∀ A : Finset (Fin (2 * r)), (drop0 A).card ≤ A.card := by
    intro A
    have h1 : ((drop0 A).map shift) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_filter.mp hi).2
    rw [← Finset.card_map shift]
    exact Finset.card_le_card h1
  have hdrop_reconstruct : ∀ A : Finset (Fin (2 * r)),
      A = (if x0 ∈ A then insert x0 ((drop0 A).map shift) else (drop0 A).map shift) := by
    intro A
    ext x
    by_cases hx0 : x = x0
    · subst hx0
      split_ifs with h0
      · simp [h0]
      · simp only [Finset.mem_map, not_exists, not_and]
        refine ⟨fun hm => absurd hm h0, fun hm => ?_⟩
        obtain ⟨i, _, hi⟩ := hm
        have := congrArg Fin.val hi; simp [shift, x0] at this
    · have hpos : 0 < x.1 := by
        by_contra h; have : x = x0 := Fin.ext (by simp [x0]; omega); exact hx0 this
      let i : Fin (2 * r - 1) := ⟨x.1 - 1, by omega⟩
      have hsi : shift i = x := Fin.ext (by change x.1 - 1 + 1 = x.1; omega)
      split_ifs with h0
      · simp only [Finset.mem_insert, hx0, false_or, Finset.mem_map, drop0, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨fun hxA => ⟨i, hsi ▸ hxA, hsi⟩, fun ⟨j, hj, hje⟩ => hje ▸ hj⟩
      · simp only [Finset.mem_map, drop0, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hxA => ⟨i, hsi ▸ hxA, hsi⟩, fun ⟨j, hj, hje⟩ => hje ▸ hj⟩
  let psi : ∀ A : Finset (Fin (2 * r)), A ∈ Small → Finset (Fin (2 * r)) := fun A hA =>
    let k := (drop0 A).card
    have hk : 2 * k < 2 * r - 1 := by
      have h1 := hdrop_card A
      have h2 := (Finset.mem_filter.mp hA).2.2
      have h1 := hdrop_card A
      omega
    let B' := (phi k hk ⟨drop0 A, rfl⟩).1
    if x0 ∈ A then insert x0 (B'.map shift) else B'.map shift
  have hpsi_props : ∀ (A : Finset (Fin (2 * r))) (hA : A ∈ Small),
      A ⊆ psi A hA ∧ (psi A hA).card = A.card + 1 ∧ (x0 ∈ psi A hA ↔ x0 ∈ A) := by
    intro A hA
    let k := (drop0 A).card
    have hk : 2 * k < 2 * r - 1 := by
      have h1 := hdrop_card A; have h2 := (Finset.mem_filter.mp hA).2.2; omega
    let B' := (phi k hk ⟨drop0 A, rfl⟩).1
    have hB'card : B'.card = k + 1 := (phi k hk ⟨drop0 A, rfl⟩).2
    have hB'sub : drop0 A ⊆ B' := hphi_sub k hk ⟨drop0 A, rfl⟩
    have hx0_nshift : ∀ S : Finset (Fin (2 * r - 1)), x0 ∉ S.map shift := by
      intro S hm; obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hm
      have := congrArg Fin.val hi; simp [shift, x0] at this
    have hA_rec := hdrop_reconstruct A
    have hA_card : A.card = (if x0 ∈ A then k + 1 else k) := by
      conv_lhs => rw [hA_rec]
      split_ifs with h0
      · rw [Finset.card_insert_of_notMem (hx0_nshift _), Finset.card_map]
      · rw [Finset.card_map]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [hA_rec] at hx
      dsimp only [psi]
      split_ifs at hx ⊢ with h0
      · rcases Finset.mem_insert.mp hx with rfl | hm
        · exact Finset.mem_insert_self _ _
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hm
          exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (hB'sub hi))
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_map_of_mem _ (hB'sub hi)
    · dsimp only [psi]
      split_ifs with h0
      · rw [Finset.card_insert_of_notMem (hx0_nshift _), Finset.card_map, hB'card]
        rw [if_pos h0] at hA_card; omega
      · rw [Finset.card_map, hB'card]
        rw [if_neg h0] at hA_card; omega
    · dsimp only [psi]
      split_ifs with h0
      · simp [h0]
      · simp [h0, hx0_nshift]
  have hpsi_inj : ∀ (A1 : Finset (Fin (2 * r))) (h1 : A1 ∈ Small)
      (A2 : Finset (Fin (2 * r))) (h2 : A2 ∈ Small), psi A1 h1 = psi A2 h2 → A1 = A2 := by
    intro A1 h1 A2 h2 hEq
    have hx0_iff : x0 ∈ A1 ↔ x0 ∈ A2 := by
      rw [← (hpsi_props A1 h1).2.2, ← (hpsi_props A2 h2).2.2, hEq]
    have hdrop_psi : ∀ (A : Finset (Fin (2 * r))) (hA : A ∈ Small),
        drop0 (psi A hA) = (phi (drop0 A).card (by have := hdrop_card A; have := (Finset.mem_filter.mp hA).2.2; omega) ⟨drop0 A, rfl⟩).1 := by
      intro A hA
      ext i
      simp only [drop0, Finset.mem_filter, Finset.mem_univ, true_and, psi]
      split_ifs with h0
      · simp only [Finset.mem_insert, Finset.mem_map]
        constructor
        · rintro (hsi0 | ⟨j, hj, hje⟩)
          · have := congrArg Fin.val hsi0; simp [shift, x0] at this
          · exact shift.injective hje ▸ hj
        · intro hi; exact Or.inr ⟨i, hi, rfl⟩
      · simp only [Finset.mem_map]
        exact ⟨fun ⟨j, hj, hje⟩ => shift.injective hje ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
    have hd_eq : drop0 (psi A1 h1) = drop0 (psi A2 h2) := by rw [hEq]
    rw [hdrop_psi A1 h1, hdrop_psi A2 h2] at hd_eq
    have hk_eq : (drop0 A1).card = (drop0 A2).card := by
      have hc1 := (phi (drop0 A1).card (by have := hdrop_card A1; have := (Finset.mem_filter.mp h1).2.2; omega) ⟨drop0 A1, rfl⟩).2
      have hc2 := (phi (drop0 A2).card (by have := hdrop_card A2; have := (Finset.mem_filter.mp h2).2.2; omega) ⟨drop0 A2, rfl⟩).2
      rw [hd_eq] at hc1; omega
    have hdrop_eq : drop0 A1 = drop0 A2 := by
      have hgen : ∀ (k1 k2 : Nat) (hk1 : 2 * k1 < 2 * r - 1) (hk2 : 2 * k2 < 2 * r - 1)
          (X1 : {A : Finset (Fin (2 * r - 1)) // A.card = k1})
          (X2 : {A : Finset (Fin (2 * r - 1)) // A.card = k2}),
          (phi k1 hk1 X1).1 = (phi k2 hk2 X2).1 → X1.1 = X2.1 := by
        intro k1 k2 hk1 hk2 X1 X2 hpeq
        have hkeq : k1 = k2 := by
          have c1 := (phi k1 hk1 X1).2; have c2 := (phi k2 hk2 X2).2; rw [hpeq] at c1; omega
        subst hkeq
        exact congrArg Subtype.val (hphi_inj k1 hk1 (Subtype.ext hpeq))
      exact hgen _ _ _ _ ⟨drop0 A1, rfl⟩ ⟨drop0 A2, rfl⟩ hd_eq
    rw [hdrop_reconstruct A1, hdrop_reconstruct A2, hdrop_eq]
    by_cases h0 : x0 ∈ A1
    · rw [if_pos h0, if_pos (hx0_iff.mp h0)]
    · rw [if_neg h0, if_neg (fun h => h0 (hx0_iff.mpr h))]
  let xlast : Fin (2 * r) := ⟨2 * r - 1, by omega⟩
  have hx0last : x0 ≠ xlast := by intro h; have := congrArg Fin.val h; simp [x0, xlast] at this; omega
  let Blast : Finset (Fin (2 * r)) := (Finset.univ.erase x0).erase xlast
  have hBlast_card : Blast.card = 2 * r - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx0last.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  let enum := Small.equivFin.symm
  let f : Fin (Small.card + 1) × Bool → Finset (Fin (2 * r)) := fun ⟨i, b⟩ =>
    if hi : i.1 < Small.card then
      let A := (enum ⟨i.1, hi⟩).1
      let hA := (enum ⟨i.1, hi⟩).2
      if b then Finset.univ \ psi A hA else A
    else
      if b then Blast else {x0}
  have hf_card_lt : ∀ (i : Fin (Small.card + 1)) (hi : i.1 < Small.card),
      let A := (enum ⟨i.1, hi⟩).1
      let hA := (enum ⟨i.1, hi⟩).2
      2 ≤ A.card ∧ A.card ≤ r - 1 ∧ r ≤ (Finset.univ \ psi A hA).card ∧
      (Finset.univ \ psi A hA).card ≤ 2 * r - 3 := by
    intro i hi
    set A := (enum ⟨i.1, hi⟩).1
    have hA : A ∈ Small := (enum ⟨i.1, hi⟩).2
    have h2 : 2 ≤ A.card := (Finset.mem_filter.mp hA).2.1
    have hr1 : A.card ≤ r - 1 := (Finset.mem_filter.mp hA).2.2
    have hpc := (hpsi_props A hA).2.1
    have hcc : (Finset.univ \ psi A hA).card = 2 * r - (A.card + 1) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hpc]
    dsimp only
    refine ⟨h2, hr1, by rw [hcc]; omega, by rw [hcc]; omega⟩
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro ⟨i1, b1⟩ ⟨i2, b2⟩ hEq
    by_cases h1 : i1.1 < Small.card <;> by_cases h2 : i2.1 < Small.card
    · have hc1 := hf_card_lt i1 h1
      have hc2 := hf_card_lt i2 h2
      cases b1 <;> cases b2
      · simp only [f, h1, h2, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at hEq
        have heq_idx : (⟨i1.1, h1⟩ : Fin Small.card) = ⟨i2.1, h2⟩ := enum.injective (Subtype.ext hEq)
        have hi : i1 = i2 := Fin.ext (congrArg (Fin.val : Fin Small.card → Nat) heq_idx)
        subst hi; rfl
      · simp only [f, h1, h2, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at hEq
        have := congrArg Finset.card hEq; omega
      · simp only [f, h1, h2, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at hEq
        have := congrArg Finset.card hEq; omega
      · simp only [f, h1, h2, ↓reduceDIte, ↓reduceIte] at hEq
        have hpsi_eq : psi (enum ⟨i1.1, h1⟩).1 (enum ⟨i1.1, h1⟩).2 =
            psi (enum ⟨i2.1, h2⟩).1 (enum ⟨i2.1, h2⟩).2 := by
          ext x
          have : x ∈ Finset.univ \ psi (enum ⟨i1.1, h1⟩).1 (enum ⟨i1.1, h1⟩).2 ↔
                 x ∈ Finset.univ \ psi (enum ⟨i2.1, h2⟩).1 (enum ⟨i2.1, h2⟩).2 := by rw [hEq]
          simp at this; exact not_iff_not.mp this
        have hA_eq := hpsi_inj _ (enum ⟨i1.1, h1⟩).2 _ (enum ⟨i2.1, h2⟩).2 hpsi_eq
        have heq_idx : (⟨i1.1, h1⟩ : Fin Small.card) = ⟨i2.1, h2⟩ := enum.injective (Subtype.ext hA_eq)
        have hi : i1 = i2 := Fin.ext (congrArg (Fin.val : Fin Small.card → Nat) heq_idx)
        subst hi; rfl
    · have hc1 := hf_card_lt i1 h1
      cases b1 <;> cases b2 <;> simp only [f, h1, h2, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at hEq
      · have := congrArg Finset.card hEq; simp at this; omega
      · have := congrArg Finset.card hEq; rw [hBlast_card] at this; omega
      · have := congrArg Finset.card hEq; simp at this; omega
      · have := congrArg Finset.card hEq; rw [hBlast_card] at this; omega
    · have hc2 := hf_card_lt i2 h2
      cases b1 <;> cases b2 <;> simp only [f, h1, h2, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at hEq
      · have := congrArg Finset.card hEq; simp at this; omega
      · have := congrArg Finset.card hEq; simp at this; omega
      · have := congrArg Finset.card hEq; rw [hBlast_card] at this; omega
      · have := congrArg Finset.card hEq; rw [hBlast_card] at this; omega
    · have hi_eq : i1 = i2 := Fin.ext (by omega)
      subst hi_eq
      cases b1 <;> cases b2
      · rfl
      · simp only [f, h1, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at hEq
        have := congrArg Finset.card hEq; rw [hBlast_card] at this; simp at this; omega
      · simp only [f, h1, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at hEq
        have := congrArg Finset.card hEq; rw [hBlast_card] at this; simp at this; omega
      · rfl
  · intro ⟨i, b⟩
    by_cases hi : i.1 < Small.card
    · have hc := hf_card_lt i hi
      cases b <;> simp only [f, hi, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      · exact Finset.card_pos.mp (by omega)
      · exact Finset.card_pos.mp (by omega)
    · cases b <;> simp only [f, hi, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      · exact Finset.singleton_nonempty x0
      · exact Finset.card_pos.mp (by rw [hBlast_card]; omega)
  · intro i
    by_cases hi : i.1 < Small.card
    · set A := (enum ⟨i.1, hi⟩).1
      have hA : A ∈ Small := (enum ⟨i.1, hi⟩).2
      have hsub := (hpsi_props A hA).1
      have hpc := (hpsi_props A hA).2.1
      simp only [f, hi, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      have hdisj : Disjoint A (Finset.univ \ psi A hA) :=
        Disjoint.mono_left hsub Finset.disjoint_sdiff
      refine ⟨hdisj, ?_⟩
      intro heq
      have hcard := congrArg Finset.card heq
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, hpc] at hcard
      have h2 := (Finset.mem_filter.mp hA).2.2
      omega
    · simp only [f, hi, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      have hdisj : Disjoint ({x0} : Finset (Fin (2 * r))) Blast := by
        rw [Finset.disjoint_singleton_left]
        intro hm; exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1 rfl
      refine ⟨hdisj, ?_⟩
      intro heq
      have hmem : xlast ∈ ({x0} : Finset (Fin (2 * r))) ∪ Blast := heq ▸ Finset.mem_univ xlast
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact hx0last (Finset.mem_singleton.mp h1).symm
      · exact (Finset.mem_erase.mp h2).1 rfl
  · intro ⟨j, b⟩ i
    dsimp only
    have hu_card : (f (i, false) ∪ f (i, true)).card = 2 * r - 1 ∧
        x0 ∈ f (i, false) ∪ f (i, true) := by
      by_cases hi : i.1 < Small.card
      · set A := (enum ⟨i.1, hi⟩).1
        have hA : A ∈ Small := (enum ⟨i.1, hi⟩).2
        have hsub := (hpsi_props A hA).1
        have hpc := (hpsi_props A hA).2.1
        have hx0_iff := (hpsi_props A hA).2.2
        simp only [f, hi, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        have hdisj : Disjoint A (Finset.univ \ psi A hA) :=
          Disjoint.mono_left hsub Finset.disjoint_sdiff
        refine ⟨?_, ?_⟩
        · rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset (Finset.subset_univ _),
              Finset.card_univ, Fintype.card_fin, hpc]
          have := (Finset.mem_filter.mp hA).2.2; omega
        · by_cases h0 : x0 ∈ A
          · exact Finset.mem_union_left _ h0
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => h0 (hx0_iff.mp hm)⟩)
      · simp only [f, hi, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        have hdisj : Disjoint ({x0} : Finset (Fin (2 * r))) Blast := by
          rw [Finset.disjoint_singleton_left]
          intro hm; exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1 rfl
        refine ⟨?_, Finset.mem_union_left _ (Finset.mem_singleton_self x0)⟩
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, hBlast_card]; omega
    have hcomp_card : (Finset.univ \ (f (i, false) ∪ f (i, true))).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hu_card.1]; omega
    have hx0_ncomp : x0 ∉ Finset.univ \ (f (i, false) ∪ f (i, true)) := fun hm =>
      (Finset.mem_sdiff.mp hm).2 hu_card.2
    set u := f (i, false) ∪ f (i, true)
    by_cases hj : j.1 < Small.card
    · have hc := hf_card_lt j hj
      cases b <;> simp only [f, hj, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      · refine ⟨fun heq => by have hc' := congrArg Finset.card heq; have hu1 := hu_card.1; omega,
                fun heq => by have hc' := congrArg Finset.card heq; omega⟩
      · refine ⟨fun heq => by have hc' := congrArg Finset.card heq; have hu1 := hu_card.1; omega,
                fun heq => by have hc' := congrArg Finset.card heq; omega⟩
    · cases b <;> simp only [f, hj, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      · refine ⟨fun heq => by have hc' := congrArg Finset.card heq; have hu1 := hu_card.1; simp at hc'; omega,
                fun heq => hx0_ncomp (heq ▸ Finset.mem_singleton_self x0)⟩
      · refine ⟨fun heq => by have hc' := congrArg Finset.card heq; have hu1 := hu_card.1; rw [hBlast_card] at hc'; omega,
                fun heq => by have hc' := congrArg Finset.card heq; rw [hBlast_card] at hc'; omega⟩

private lemma lower_bound_odd (r m : Nat) (hr : 3 ≤ r)
    (hm : 2 * m + Nat.choose (2 * r + 1) r + 2 * (2 * r + 1) + 2 ≤ 2 ^ (2 * r + 1)) :
    ∃ f : Fin m × Bool → Finset (Fin (2 * r + 1)),
      Function.Injective f ∧ (∀ a, (f a).Nonempty) ∧
      (∀ i, Disjoint (f (i, false)) (f (i, true)) ∧ f (i, false) ∪ f (i, true) ≠ Finset.univ) ∧
      ∀ a i, let u := f (i, false) ∪ f (i, true); f a ≠ u ∧ f a ≠ Finset.univ \ u := by
  classical
  let Small : Finset (Finset (Fin (2 * r + 1))) :=
    (Finset.univ : Finset (Finset (Fin (2 * r + 1)))).filter (fun A => 2 ≤ A.card ∧ A.card ≤ r - 1)
  have hSmall_card : Small.card = ∑ k ∈ Finset.range r, Nat.choose (2 * r + 1) k - (1 + (2 * r + 1)) := by
    have hsp : Small = ((Finset.range r).biUnion (fun k => Finset.univ.powersetCard k)) \
        (insert ∅ (Finset.univ.powersetCard 1)) := by
      ext A
      simp only [Small, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ,
        Finset.mem_insert]
      constructor
      · intro ⟨h2, hr1⟩
        refine ⟨⟨A.card, by omega, rfl⟩, ?_⟩
        rintro (rfl | h1)
        · simp at h2
        · omega
      · rintro ⟨⟨k, hk, hAk⟩, hnot⟩
        push_neg at hnot
        have hpos : 0 < A.card := Finset.card_pos.mpr hnot.1
        omega
    have hsub : insert (∅ : Finset (Fin (2 * r + 1))) (Finset.univ.powersetCard 1) ⊆
        (Finset.range r).biUnion (fun k => (Finset.univ.powersetCard k : Finset (Finset (Fin (2 * r + 1))))) := by
      intro A hA
      rw [Finset.mem_biUnion]
      rcases Finset.mem_insert.mp hA with rfl | h1
      · exact ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
      · exact ⟨1, Finset.mem_range.mpr (by omega), h1⟩
    rw [hsp, Finset.card_sdiff_of_subset hsub]
    have hbi : ((Finset.range r).biUnion (fun k =>
        (Finset.univ.powersetCard k : Finset (Finset (Fin (2 * r + 1)))))).card =
        ∑ k ∈ Finset.range r, Nat.choose (2 * r + 1) k := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      · intro k1 _ k2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro A h1 h2
        rw [Finset.mem_powersetCard] at h1 h2; omega
    have h1 : (insert (∅ : Finset (Fin (2 * r + 1))) ((Finset.univ : Finset (Fin (2 * r + 1))).powersetCard 1)).card = 1 + (2 * r + 1) := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin, Nat.choose_one_right]; omega
    rw [hbi, h1]
  have hm_le : m ≤ Small.card + Nat.choose (2 * r + 1) r / 2 := by
    have hsum := sum_choose_lt_half (2 * r + 1)
    have hdiv : (2 * r + 1) / 2 = r := by omega
    have hmod : (2 * r + 1) % 2 ≠ 0 := by omega
    rw [if_neg hmod, hdiv] at hsum
    have hge1 : 1 + (2 * r + 1) ≤ ∑ k ∈ Finset.range r, Nat.choose (2 * r + 1) k := by
      have h01 : Finset.range 2 ⊆ Finset.range r := Finset.range_mono (by omega)
      have := Finset.sum_le_sum_of_subset (f := fun k => Nat.choose (2 * r + 1) k) h01
      rw [Finset.sum_range_succ, Finset.sum_range_one] at this
      simp at this; omega
    omega
  apply shrink_pairs (M := Small.card + Nat.choose (2 * r + 1) r / 2) hm_le
  have hphi_ex : ∀ k : Nat, 2 * k < 2 * r + 1 →
      ∃ φ : {A : Finset (Fin (2 * r + 1)) // A.card = k} →
            {B : Finset (Fin (2 * r + 1)) // B.card = k + 1},
        Function.Injective φ ∧ ∀ A, A.1 ⊆ (φ A).1 :=
    fun k hk => exists_step_up (2 * r + 1) k hk
  choose phi hphi_inj hphi_sub using hphi_ex
  obtain ⟨g, hg_inj, hg_card, hg_disj⟩ := exists_kneser_matching r (by omega)
  let enum := Small.equivFin.symm
  let psi : ∀ A : Finset (Fin (2 * r + 1)), A ∈ Small → Finset (Fin (2 * r + 1)) := fun A hA =>
    have hk : 2 * A.card < 2 * r + 1 := by have := (Finset.mem_filter.mp hA).2.2; omega
    (phi A.card hk ⟨A, rfl⟩).1
  have hpsi_card : ∀ (A : Finset (Fin (2 * r + 1))) (hA : A ∈ Small), (psi A hA).card = A.card + 1 := by
    intro A hA
    exact (phi A.card (by have := (Finset.mem_filter.mp hA).2.2; omega) ⟨A, rfl⟩).2
  have hpsi_sub : ∀ (A : Finset (Fin (2 * r + 1))) (hA : A ∈ Small), A ⊆ psi A hA := by
    intro A hA
    exact hphi_sub A.card (by have := (Finset.mem_filter.mp hA).2.2; omega) ⟨A, rfl⟩
  have hpsi_inj : ∀ (A1 : Finset (Fin (2 * r + 1))) (h1 : A1 ∈ Small)
      (A2 : Finset (Fin (2 * r + 1))) (h2 : A2 ∈ Small), psi A1 h1 = psi A2 h2 → A1 = A2 := by
    intro A1 h1 A2 h2 hEq
    have hc1 := hpsi_card A1 h1
    have hc2 := hpsi_card A2 h2
    have hceq : A1.card = A2.card := by rw [hEq] at hc1; omega
    have hgen : ∀ (k1 k2 : Nat) (hk1 : 2 * k1 < 2 * r + 1) (hk2 : 2 * k2 < 2 * r + 1)
        (X1 : {A : Finset (Fin (2 * r + 1)) // A.card = k1})
        (X2 : {A : Finset (Fin (2 * r + 1)) // A.card = k2}),
        (phi k1 hk1 X1).1 = (phi k2 hk2 X2).1 → X1.1 = X2.1 := by
      intro k1 k2 hk1 hk2 X1 X2 hpeq
      have hkeq : k1 = k2 := by
        have c1 := (phi k1 hk1 X1).2; have c2 := (phi k2 hk2 X2).2; rw [hpeq] at c1; omega
      subst hkeq
      exact congrArg Subtype.val (hphi_inj k1 hk1 (Subtype.ext hpeq))
    exact hgen _ _ _ _ ⟨A1, rfl⟩ ⟨A2, rfl⟩ hEq
  let f : Fin (Small.card + Nat.choose (2 * r + 1) r / 2) × Bool → Finset (Fin (2 * r + 1)) :=
    fun ⟨i, b⟩ =>
      if hi : i.1 < Small.card then
        let A := (enum ⟨i.1, hi⟩).1
        let hA := (enum ⟨i.1, hi⟩).2
        if b then Finset.univ \ psi A hA else A
      else
        g (⟨i.1 - Small.card, by omega⟩, b)
  have hf_card_lt : ∀ (i : Fin (Small.card + Nat.choose (2 * r + 1) r / 2)) (hi : i.1 < Small.card),
      let A := (enum ⟨i.1, hi⟩).1
      let hA := (enum ⟨i.1, hi⟩).2
      2 ≤ A.card ∧ A.card ≤ r - 1 ∧ r + 1 ≤ (Finset.univ \ psi A hA).card ∧
      (Finset.univ \ psi A hA).card ≤ 2 * r - 2 := by
    intro i hi
    set A := (enum ⟨i.1, hi⟩).1
    have hA : A ∈ Small := (enum ⟨i.1, hi⟩).2
    have h2 := (Finset.mem_filter.mp hA).2.1
    have hr1 := (Finset.mem_filter.mp hA).2.2
    have hpc := hpsi_card A hA
    have hcc : (Finset.univ \ psi A hA).card = 2 * r + 1 - (A.card + 1) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hpc]
    dsimp only
    refine ⟨h2, hr1, by rw [hcc]; omega, by rw [hcc]; omega⟩
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro ⟨i1, b1⟩ ⟨i2, b2⟩ hEq
    by_cases h1 : i1.1 < Small.card <;> by_cases h2 : i2.1 < Small.card
    · have hc1 := hf_card_lt i1 h1
      have hc2 := hf_card_lt i2 h2
      cases b1 <;> cases b2
      · simp only [f, h1, h2, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at hEq
        have heq_idx : (⟨i1.1, h1⟩ : Fin Small.card) = ⟨i2.1, h2⟩ := enum.injective (Subtype.ext hEq)
        have hi : i1 = i2 := Fin.ext (congrArg (Fin.val : Fin Small.card → Nat) heq_idx); subst hi; rfl
      · simp only [f, h1, h2, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at hEq
        have := congrArg Finset.card hEq; omega
      · simp only [f, h1, h2, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at hEq
        have := congrArg Finset.card hEq; omega
      · simp only [f, h1, h2, ↓reduceDIte, ↓reduceIte] at hEq
        have hpsi_eq : psi (enum ⟨i1.1, h1⟩).1 (enum ⟨i1.1, h1⟩).2 =
            psi (enum ⟨i2.1, h2⟩).1 (enum ⟨i2.1, h2⟩).2 := by
          ext x
          have : x ∈ Finset.univ \ psi (enum ⟨i1.1, h1⟩).1 (enum ⟨i1.1, h1⟩).2 ↔
                 x ∈ Finset.univ \ psi (enum ⟨i2.1, h2⟩).1 (enum ⟨i2.1, h2⟩).2 := by rw [hEq]
          simp at this; exact not_iff_not.mp this
        have hA_eq := hpsi_inj _ (enum ⟨i1.1, h1⟩).2 _ (enum ⟨i2.1, h2⟩).2 hpsi_eq
        have heq_idx : (⟨i1.1, h1⟩ : Fin Small.card) = ⟨i2.1, h2⟩ := enum.injective (Subtype.ext hA_eq)
        have hi : i1 = i2 := Fin.ext (congrArg (Fin.val : Fin Small.card → Nat) heq_idx); subst hi; rfl
    · have hc1 := hf_card_lt i1 h1
      cases b1 <;> simp only [f, h1, h2, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at hEq
      · have := congrArg Finset.card hEq; rw [hg_card] at this; omega
      · have := congrArg Finset.card hEq; rw [hg_card] at this; omega
    · have hc2 := hf_card_lt i2 h2
      cases b2 <;> simp only [f, h1, h2, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at hEq
      · have := congrArg Finset.card hEq; rw [hg_card] at this; omega
      · have := congrArg Finset.card hEq; rw [hg_card] at this; omega
    · simp only [f, h1, h2, ↓reduceDIte] at hEq
      have hgeq := hg_inj hEq
      simp only [Prod.mk.injEq, Fin.ext_iff] at hgeq
      have h1' : i1.1 - Small.card = i2.1 - Small.card := hgeq.1
      have hi : i1 = i2 := Fin.ext (by omega)
      exact Prod.ext hi hgeq.2
  · intro ⟨i, b⟩
    by_cases hi : i.1 < Small.card
    · have hc := hf_card_lt i hi
      cases b <;> simp only [f, hi, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      · exact Finset.card_pos.mp (by omega)
      · exact Finset.card_pos.mp (by omega)
    · simp only [f, hi, ↓reduceDIte]
      exact Finset.card_pos.mp (by rw [hg_card]; omega)
  · intro i
    by_cases hi : i.1 < Small.card
    · set A := (enum ⟨i.1, hi⟩).1
      have hA : A ∈ Small := (enum ⟨i.1, hi⟩).2
      have hsub := hpsi_sub A hA
      have hpc := hpsi_card A hA
      simp only [f, hi, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      have hdisj : Disjoint A (Finset.univ \ psi A hA) :=
        Disjoint.mono_left hsub Finset.disjoint_sdiff
      refine ⟨hdisj, ?_⟩
      intro heq
      have hcard := congrArg Finset.card heq
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, hpc] at hcard
      have := (Finset.mem_filter.mp hA).2.2; omega
    · simp only [f, hi, ↓reduceDIte]
      have hdisj := hg_disj ⟨i.1 - Small.card, by omega⟩
      refine ⟨hdisj, ?_⟩
      intro heq
      have hcard := congrArg Finset.card heq
      rw [Finset.card_union_of_disjoint hdisj, hg_card, hg_card, Finset.card_univ, Fintype.card_fin] at hcard
      omega
  · intro ⟨j, b⟩ i
    dsimp only
    have hu_card : (f (i, false) ∪ f (i, true)).card = 2 * r := by
      by_cases hi : i.1 < Small.card
      · set A := (enum ⟨i.1, hi⟩).1
        have hA : A ∈ Small := (enum ⟨i.1, hi⟩).2
        have hsub := hpsi_sub A hA
        have hpc := hpsi_card A hA
        simp only [f, hi, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        have hdisj : Disjoint A (Finset.univ \ psi A hA) :=
          Disjoint.mono_left hsub Finset.disjoint_sdiff
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin, hpc]
        have := (Finset.mem_filter.mp hA).2.2; omega
      · simp only [f, hi, ↓reduceDIte]
        rw [Finset.card_union_of_disjoint (hg_disj _), hg_card, hg_card]; omega
    have hcomp_card : (Finset.univ \ (f (i, false) ∪ f (i, true))).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hu_card]; omega
    have hfa_range : 2 ≤ (f (j, b)).card ∧ (f (j, b)).card ≤ 2 * r - 2 := by
      by_cases hj : j.1 < Small.card
      · have hc := hf_card_lt j hj
        cases b <;> simp only [f, hj, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] <;> omega
      · simp only [f, hj, ↓reduceDIte]
        rw [hg_card]; omega
    refine ⟨fun heq => by have := congrArg Finset.card heq; omega,
            fun heq => by have := congrArg Finset.card heq; omega⟩

private lemma lower_bound_all (t m : Nat)
    (h : if t < 6 then m + 1 ≤ 2 ^ (t - 2) else
         2 * m + Nat.choose t (t / 2) + 2 * t + 2 ≤ 2 ^ t + (if t % 2 = 0 then 2 else 0)) :
    ∃ f : Fin m × Bool → Finset (Fin t),
      Function.Injective f ∧ (∀ a, (f a).Nonempty) ∧
      (∀ i, Disjoint (f (i, false)) (f (i, true)) ∧ f (i, false) ∪ f (i, true) ≠ Finset.univ) ∧
      ∀ a i, let u := f (i, false) ∪ f (i, true); f a ≠ u ∧ f a ≠ Finset.univ \ u := by
  by_cases ht2 : t ≤ 2
  · rw [if_pos (by omega)] at h
    have hm0 : m = 0 := by
      have : t - 2 = 0 := by omega
      rw [this] at h; simp at h; omega
    subst hm0
    exact ⟨fun a => Fin.elim0 a.1, fun a => Fin.elim0 a.1, fun a => Fin.elim0 a.1,
           fun i => Fin.elim0 i, fun a => Fin.elim0 a.1⟩
  · by_cases ht6 : t < 6
    · rw [if_pos ht6] at h
      exact lower_bound_small t m (by omega) h
    · rw [if_neg ht6] at h
      by_cases he : t % 2 = 0
      · obtain ⟨r, rfl⟩ : ∃ r, t = 2 * r := ⟨t / 2, by omega⟩
        rw [if_pos he, show (2 * r) / 2 = r by omega] at h
        exact lower_bound_even r m (by omega) h
      · obtain ⟨r, rfl⟩ : ∃ r, t = 2 * r + 1 := ⟨t / 2, by omega⟩
        rw [if_neg he, add_zero, show (2 * r + 1) / 2 = r by omega] at h
        exact lower_bound_odd r m (by omega) h

end PEqualNP.Outside.L_lib_1484

theorem PEqualNP.Outside.L_lib_1484 :
∀ (t m : Nat),
  ((∃ f : Fin m × Bool → Finset (Fin t),
    Function.Injective f ∧ (∀ a, (f a).Nonempty) ∧
    (∀ i, Disjoint (f (i,false)) (f (i,true)) ∧
      f (i,false) ∪ f (i,true) ≠ Finset.univ) ∧
    ∀ a i, let u := f (i,false) ∪ f (i,true)
      f a ≠ u ∧ f a ≠ Finset.univ \ u) ↔
  if t < 6 then m + 1 ≤ 2^(t-2) else
  2*m + Nat.choose t (t/2) + 2*t + 2 ≤ 2^t + (if t % 2 = 0 then 2 else 0)) := by
  intro t m
  exact ⟨PEqualNP.Outside.L_lib_1484.upper_bound_all t m,
         PEqualNP.Outside.L_lib_1484.lower_bound_all t m⟩

