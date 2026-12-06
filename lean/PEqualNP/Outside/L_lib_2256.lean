import PEqualNP.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_2256

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

-- =========================================================================
-- SECTION 1: Cauchy-Schwarz & Hadamard Parseval Setup
-- =========================================================================

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (S : Finset α) (f : α → Int) :
    (∑ x ∈ S, f x) ^ 2 ≤ (S.card : Int) * ∑ x ∈ S, (f x) ^ 2 := by
  have h0 : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp : (∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2) =
      2 * ((S.card : Int) * (∑ x ∈ S, (f x) ^ 2) - (∑ x ∈ S, f x) ^ 2) := by
    have h1 : ∀ x ∈ S, (∑ y ∈ S, (f x - f y) ^ 2) =
        (S.card : Int) * (f x) ^ 2 - 2 * f x * (∑ y ∈ S, f y) + (∑ y ∈ S, (f y) ^ 2) := by
      intro x _
      have ha : ∀ y ∈ S, (f x - f y) ^ 2 = (f x) ^ 2 - 2 * f x * f y + (f y) ^ 2 := by
        intro y _; ring
      rw [Finset.sum_congr rfl ha, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : (∑ x ∈ S, 2 * f x * ∑ y ∈ S, f y) = 2 * (∑ x ∈ S, f x) ^ 2 := by
      rw [← Finset.sum_mul]
      have : (∑ x ∈ S, 2 * f x) = 2 * ∑ x ∈ S, f x := by rw [Finset.mul_sum]
      rw [this]; ring
    rw [hmid]; ring
  linarith

private lemma cauchy_schwarz_int {α : Type*} (S : Finset α) (f g : α → Int) :
    (∑ x ∈ S, f x * g x) ^ 2 ≤ (∑ x ∈ S, (f x) ^ 2) * (∑ x ∈ S, (g x) ^ 2) := by
  have h0 : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (f x * g y - f y * g x) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp : (∑ x ∈ S, ∑ y ∈ S, (f x * g y - f y * g x) ^ 2) =
      2 * ((∑ x ∈ S, (f x) ^ 2) * (∑ y ∈ S, (g y) ^ 2) - (∑ x ∈ S, f x * g x) ^ 2) := by
    have h1 : ∀ x ∈ S, (∑ y ∈ S, (f x * g y - f y * g x) ^ 2) =
        (f x) ^ 2 * (∑ y ∈ S, (g y) ^ 2) - 2 * (f x * g x) * (∑ y ∈ S, f y * g y) +
        (g x) ^ 2 * (∑ y ∈ S, (f y) ^ 2) := by
      intro x _
      have ha : ∀ y ∈ S, (f x * g y - f y * g x) ^ 2 =
          (f x) ^ 2 * (g y) ^ 2 - 2 * (f x * g x) * (f y * g y) + (g x) ^ 2 * (f y) ^ 2 := by
        intro y _; ring
      rw [Finset.sum_congr rfl ha, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
    have hmid : (∑ x ∈ S, 2 * (f x * g x)) = 2 * ∑ x ∈ S, f x * g x := by rw [Finset.mul_sum]
    rw [hmid]; ring
  linarith

private def bSign (b : Bool) : Int := if b then -1 else 1

private lemma bSign_sq (b : Bool) : (bSign b) ^ 2 = 1 := by
  cases b <;> decide

private lemma bSign_xor (a b : Bool) : bSign (Bool.xor a b) = bSign a * bSign b := by
  cases a <;> cases b <;> decide

private lemma bSign_mul_eq (a b : Bool) :
    bSign a * bSign b = if a = b then 1 else -1 := by
  cases a <;> cases b <;> decide

private lemma sum_pm_eq_card {N : Nat} (P : Fin N → Bool) (Q : Fin N → Bool) :
    (∑ i : Fin N, bSign (P i) * bSign (Q i)) =
    2 * ((Finset.univ.filter (fun i : Fin N => P i = Q i)).card : Int) - (N : Int) := by
  have h1 : ∀ i : Fin N, bSign (P i) * bSign (Q i) = (if P i = Q i then (2 : Int) else 0) - 1 := by
    intro i; rw [bSign_mul_eq]; split_ifs <;> omega
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
           nsmul_eq_mul, mul_one]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

private lemma sum_pm_neq_card {N : Nat} (P : Fin N → Bool) (Q : Fin N → Bool) :
    (∑ i : Fin N, bSign (P i) * bSign (Q i)) =
    (N : Int) - 2 * ((Finset.univ.filter (fun i : Fin N => P i ≠ Q i)).card : Int) := by
  have h1 : ∀ i : Fin N, bSign (P i) * bSign (Q i) = 1 - (if P i ≠ Q i then (2 : Int) else 0) := by
    intro i; cases P i <;> cases Q i <;> decide
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
           nsmul_eq_mul, mul_one]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

private lemma hadamard_parseval {N : Nat} (H : Fin N → Fin N → Bool)
    (hrow : ∀ i j, i ≠ j → 2 * (Finset.univ.filter (fun c : Fin N => H i c ≠ H j c)).card = N)
    (x y : Fin N → Int) :
    (∑ c : Fin N, (∑ i : Fin N, x i * bSign (H i c)) * (∑ j : Fin N, y j * bSign (H j c))) =
    (N : Int) * ∑ i : Fin N, x i * y i := by
  have horth : ∀ i j : Fin N, (∑ c : Fin N, bSign (H i c) * bSign (H j c)) = if i = j then (N : Int) else 0 := by
    intro i j
    rw [sum_pm_neq_card]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij]
      have hcard := hrow i j hij
      omega
  have hexp : ∀ c : Fin N,
      (∑ i : Fin N, x i * bSign (H i c)) * (∑ j : Fin N, y j * bSign (H j c)) =
      ∑ i : Fin N, ∑ j : Fin N, x i * y j * (bSign (H i c) * bSign (H j c)) := by
    intro c
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin N,
      (∑ c : Fin N, ∑ j : Fin N, x i * y j * (bSign (H i c) * bSign (H j c))) =
      (N : Int) * (x i * y i) := by
    intro i
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin N,
        (∑ c : Fin N, x i * y j * (bSign (H i c) * bSign (H j c))) =
        if j = i then (N : Int) * (x i * y i) else 0 := by
      intro j
      rw [← Finset.mul_sum, horth i j]
      by_cases hji : j = i
      · subst hji; simp [mul_comm]
      · have hij : i ≠ j := Ne.symm hji
        simp [hji, hij]
    simp_rw [hterm, Finset.sum_ite_eq']
    simp
  simp_rw [hinner, ← Finset.mul_sum]

private lemma hadamard_col_sum {N : Nat} (H : Fin N → Fin N → Bool)
    (hrow : ∀ i j, i ≠ j → 2 * (Finset.univ.filter (fun c : Fin N => H i c ≠ H j c)).card = N)
    (i0 : Fin N) (hi0 : ∀ c, H i0 c = false) (x : Fin N → Int) :
    (∑ c : Fin N, ∑ i : Fin N, x i * bSign (H i c)) = (N : Int) * x i0 := by
  rw [Finset.sum_comm]
  have hterm : ∀ i : Fin N, (∑ c : Fin N, x i * bSign (H i c)) = if i = i0 then (N : Int) * x i0 else 0 := by
    intro i
    rw [← Finset.mul_sum]
    have h1 : (∑ c : Fin N, bSign (H i c)) = ∑ c : Fin N, bSign (H i c) * bSign (H i0 c) := by
      refine Finset.sum_congr rfl (fun c _ => by simp [hi0 c, bSign])
    rw [h1, sum_pm_neq_card]
    by_cases hii : i = i0
    · subst hii; simp [mul_comm]
    · rw [if_neg hii]
      have hc := hrow i i0 hii
      have hz : (N : Int) - 2 * ((Finset.univ.filter (fun c : Fin N => H i c ≠ H i0 c)).card : Int) = 0 := by omega
      rw [hz, mul_zero]
  simp_rw [hterm, Finset.sum_ite_eq']
  simp

private lemma ip_mod4_const {s : Nat} (hs_even : s % 2 = 0)
    (H : Fin (2 * s ^ 2) → Fin (2 * s ^ 2) → Bool)
    (hcol : ∀ c k, c ≠ k → 2 * (Finset.univ.filter (fun i : Fin (2 * s ^ 2) => H i c ≠ H i k)).card = 2 * s ^ 2)
    (c0 : Fin (2 * s ^ 2)) (hc0 : ∀ i, H i c0 = false)
    (r : Fin (2 * s ^ 2) → Bool) (c : Fin (2 * s ^ 2)) :
    (∑ i : Fin (2 * s ^ 2), bSign (r i) * bSign (H i c)) % 4 =
    (∑ i : Fin (2 * s ^ 2), bSign (r i) * bSign (H i c0)) % 4 := by
  have hdiff : (∑ i : Fin (2 * s ^ 2), bSign (r i) * bSign (H i c0)) -
      (∑ i : Fin (2 * s ^ 2), bSign (r i) * bSign (H i c)) =
      2 * ((Finset.univ.filter (fun i : Fin (2 * s ^ 2) => H i c = true ∧ r i = false)).card : Int) -
      2 * ((Finset.univ.filter (fun i : Fin (2 * s ^ 2) => H i c = true ∧ r i = true)).card : Int) := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ i : Fin (2 * s ^ 2),
        bSign (r i) * bSign (H i c0) - bSign (r i) * bSign (H i c) =
        (if H i c = true ∧ r i = false then (2 : Int) else 0) -
        (if H i c = true ∧ r i = true then (2 : Int) else 0) := by
      intro i
      rw [hc0 i]
      cases H i c <;> cases r i <;> decide
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  have hcard_sum :
      (Finset.univ.filter (fun i : Fin (2 * s ^ 2) => H i c = true ∧ r i = false)).card +
      (Finset.univ.filter (fun i : Fin (2 * s ^ 2) => H i c = true ∧ r i = true)).card =
      (Finset.univ.filter (fun i : Fin (2 * s ^ 2) => H i c = true)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases r i <;> simp
    · rw [Finset.disjoint_left]; intro i h1 h2
      rw [Finset.mem_filter] at h1 h2; simp_all
  have hwt_even : (Finset.univ.filter (fun i : Fin (2 * s ^ 2) => H i c = true)).card % 2 = 0 := by
    by_cases hcc : c = c0
    · subst hcc
      have hemp : Finset.univ.filter (fun i : Fin (2 * s ^ 2) => H i c = true) = ∅ := by
        ext i; simp [hc0 i]
      rw [hemp]; simp
    · have hc := hcol c c0 hcc
      have heq : Finset.univ.filter (fun i : Fin (2 * s ^ 2) => H i c = true) =
          Finset.univ.filter (fun i : Fin (2 * s ^ 2) => H i c ≠ H i c0) := by
        ext i; simp [hc0 i]
      rw [heq]
      have hsq : (s ^ 2) % 2 = 0 := by
        have : s = 2 * (s / 2) := by omega
        rw [this]; ring_nf; omega
      omega
  omega

-- =========================================================================
-- SECTION 2: Parts 1 & 2 (Row Surjectivity & Asked Cardinality)
-- =========================================================================

private abbrev fitKept {N : Nat} (e : Fin N) : Finset (Fin N) := Finset.univ.erase e
private abbrev fitK {N : Nat} (e : Fin N) (owner : Fin N → Fin 2) (a : Fin 2) : Finset (Fin N) :=
  (fitKept e).filter (fun c => owner c = a)
private abbrev fitIP {N : Nat} (H : Fin N → Fin N → Bool) (row : Fin 2 → Fin N → Bool) (a : Fin 2) (c : Fin N) : Int :=
  ∑ i : Fin N, bSign (row a i) * bSign (H i c)
private abbrev fitQ {s : Nat} (H : Fin (2 * s ^ 2) → Fin (2 * s ^ 2) → Bool) (e : Fin (2 * s ^ 2))
    (owner : Fin (2 * s ^ 2) → Fin 2) (pol : Fin (2 * s ^ 2) → Bool)
    (row : Fin 2 → Fin (2 * s ^ 2) → Bool) (a : Fin 2) : Int :=
  ∑ c ∈ fitK e owner a, (bSign (pol c) * fitIP H row a c - 2 * (s : Int)) ^ 2
private abbrev fitD {s : Nat} (H : Fin (2 * s ^ 2) → Fin (2 * s ^ 2) → Bool) (e : Fin (2 * s ^ 2))
    (owner : Fin (2 * s ^ 2) → Fin 2) (pol : Fin (2 * s ^ 2) → Bool)
    (row : Fin 2 → Fin (2 * s ^ 2) → Bool) (a : Fin 2) : Int :=
  ∑ c ∈ fitK e owner a, (bSign (pol c) * fitIP H row a c - 2 * (s : Int))
private abbrev fitB {N : Nat} (H : Fin N → Fin N → Bool) (e : Fin N)
    (owner : Fin N → Fin 2) (row : Fin 2 → Fin N → Bool) (a b : Fin 2) : Int :=
  ∑ c ∈ fitK e owner a, (fitIP H row b c) ^ 2

private lemma hadamard_fit_master {s : Nat} (hs : 2 ≤ s) (hs_even : s % 2 = 0)
    (H : Fin (2 * s ^ 2) → Fin (2 * s ^ 2) → Bool)
    (hcol : ∀ c k, c ≠ k → 2 * (Finset.univ.filter (fun i : Fin (2 * s ^ 2) => H i c ≠ H i k)).card = 2 * s ^ 2)
    (hrow : ∀ i j, i ≠ j → 2 * (Finset.univ.filter (fun c : Fin (2 * s ^ 2) => H i c ≠ H j c)).card = 2 * s ^ 2)
    (hi0_ex : ∃ i, ∀ c, H i c = false) (hc0_ex : ∃ c, ∀ i, H i c = false)
    (e : Fin (2 * s ^ 2)) (owner : Fin (2 * s ^ 2) → Fin 2)
    (pol : Fin (2 * s ^ 2) → Bool) (row : Fin 2 → Fin (2 * s ^ 2) → Bool)
    (hfit : 2 * ((Finset.univ.erase e).sum (fun c =>
      (Finset.univ.filter (fun i : Fin (2 * s ^ 2) => Bool.xor (row (owner c) i) (pol c) = H i c)).card)) =
      (2 * s ^ 2 - 1) * (2 * s ^ 2 + 2 * s)) :
    (∑ c : Fin (2 * s ^ 2), (fitIP H row 0 c) ^ 2) = ((2 * s ^ 2 : Nat) : Int) ^ 2 ∧
    (∑ c : Fin (2 * s ^ 2), (fitIP H row 1 c) ^ 2) = ((2 * s ^ 2 : Nat) : Int) ^ 2 ∧
    fitD H e owner pol row 0 + fitD H e owner pol row 1 = 0 ∧
    fitQ H e owner pol row 0 + 4 * (s : Int) * fitD H e owner pol row 0 +
      2 * ((2 * s ^ 2 : Nat) : Int) * ((fitK e owner 0).card : Int) +
      fitB H e owner row 1 0 + (fitIP H row 0 e) ^ 2 = ((2 * s ^ 2 : Nat) : Int) ^ 2 ∧
    fitQ H e owner pol row 1 + 4 * (s : Int) * fitD H e owner pol row 1 +
      2 * ((2 * s ^ 2 : Nat) : Int) * ((fitK e owner 1).card : Int) +
      fitB H e owner row 0 1 + (fitIP H row 1 e) ^ 2 = ((2 * s ^ 2 : Nat) : Int) ^ 2 ∧
    fitQ H e owner pol row 0 + fitQ H e owner pol row 1 +
      fitB H e owner row 0 1 + fitB H e owner row 1 0 +
      (fitIP H row 0 e) ^ 2 + (fitIP H row 1 e) ^ 2 = 2 * ((2 * s ^ 2 : Nat) : Int) ∧
    (∀ (a : Fin 2) (c : Fin (2 * s ^ 2)), fitIP H row a c % 4 = 0) := by
  let N := 2 * s ^ 2
  have hN_def : N = 2 * s ^ 2 := rfl
  have hN_pos : 0 < N := by dsimp only [N]; nlinarith
  rcases hi0_ex with ⟨i0, hi0⟩
  rcases hc0_ex with ⟨c0, hc0⟩
  let kept : Finset (Fin N) := Finset.univ.erase e
  let K0 : Finset (Fin N) := kept.filter (fun c => owner c = 0)
  let K1 : Finset (Fin N) := kept.filter (fun c => owner c = 1)
  let ip : Fin 2 → Fin N → Int := fun a c => ∑ i : Fin N, bSign (row a i) * bSign (H i c)
  let eps : Fin N → Int := fun c => bSign (pol c)
  have hK_disj : Disjoint K0 K1 := by
    rw [Finset.disjoint_left]; intro c h0 h1
    rw [Finset.mem_filter] at h0 h1; exact absurd (h0.2.symm.trans h1.2) (by decide)
  have hK_union : K0 ∪ K1 = kept := by
    ext c; simp only [K0, K1, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have ho : owner c = 0 ∨ owner c = 1 := by omega
      rcases ho with ho | ho <;> simp [h, ho]
  have hkept_card : kept.card = N - 1 := by
    simp [kept, Finset.card_erase_of_mem]
  have hm_sum : K0.card + K1.card = N - 1 := by
    rw [← Finset.card_union_of_disjoint hK_disj, hK_union, hkept_card]
  have hsum_all_split : ∀ g : Fin N → Int,
      (∑ c : Fin N, g c) = (∑ c ∈ K0, g c) + (∑ c ∈ K1, g c) + g e := by
    intro g
    have h1 : (∑ c : Fin N, g c) = g e + ∑ c ∈ kept, g c :=
      (Finset.add_sum_erase Finset.univ g (Finset.mem_univ e)).symm
    rw [h1, ← hK_union, Finset.sum_union hK_disj]; ring
  -- Parseval for r0 and r1
  have hP0 : (∑ c : Fin N, (ip 0 c) ^ 2) = (N : Int) ^ 2 := by
    have h := hadamard_parseval H hrow (fun i => bSign (row 0 i)) (fun i => bSign (row 0 i))
    have hsq : ∀ i : Fin N, bSign (row 0 i) * bSign (row 0 i) = 1 := fun i => by
      have := bSign_sq (row 0 i); linarith
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    have hsq2 : ∀ c : Fin N, (ip 0 c) ^ 2 = (∑ i : Fin N, bSign (row 0 i) * bSign (H i c)) *
        (∑ j : Fin N, bSign (row 0 j) * bSign (H j c)) := fun c => sq _
    simp_rw [hsq2]; rw [h]; ring
  have hP1 : (∑ c : Fin N, (ip 1 c) ^ 2) = (N : Int) ^ 2 := by
    have h := hadamard_parseval H hrow (fun i => bSign (row 1 i)) (fun i => bSign (row 1 i))
    have hsq : ∀ i : Fin N, bSign (row 1 i) * bSign (row 1 i) = 1 := fun i => by
      have := bSign_sq (row 1 i); linarith
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    have hsq2 : ∀ c : Fin N, (ip 1 c) ^ 2 = (∑ i : Fin N, bSign (row 1 i) * bSign (H i c)) *
        (∑ j : Fin N, bSign (row 1 j) * bSign (H j c)) := fun c => sq _
    simp_rw [hsq2]; rw [h]; ring
  -- Linear fit sum
  have hlin : (∑ c ∈ K0, eps c * ip 0 c) + (∑ c ∈ K1, eps c * ip 1 c) = ((N - 1 : Nat) : Int) * (2 * (s : Int)) := by
    have hpt : ∀ c : Fin N,
        eps c * ip (owner c) c =
        2 * ((Finset.univ.filter (fun i : Fin N => Bool.xor (row (owner c) i) (pol c) = H i c)).card : Int) - (N : Int) := by
      intro c
      rw [← sum_pm_eq_card]
      dsimp only [eps, ip]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by rw [bSign_xor]; ring)
    have hsum_kept : (∑ c ∈ kept, eps c * ip (owner c) c) = ((N - 1 : Nat) : Int) * (2 * (s : Int)) := by
      rw [Finset.sum_congr rfl (fun c _ => hpt c), Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, hkept_card, nsmul_eq_mul]
      have hfitZ : 2 * (∑ c ∈ kept, ((Finset.univ.filter (fun i : Fin N =>
          Bool.xor (row (owner c) i) (pol c) = H i c)).card : Int)) =
          ((N - 1 : Nat) : Int) * ((N : Int) + 2 * (s : Int)) := by
        have hcast := congrArg (Nat.cast (R := Int)) hfit
        push_cast at hcast
        exact hcast
      linarith
    rw [← hK_union, Finset.sum_union hK_disj] at hsum_kept
    have h0 : (∑ c ∈ K0, eps c * ip (owner c) c) = ∑ c ∈ K0, eps c * ip 0 c :=
      Finset.sum_congr rfl (fun c hc => by rw [(Finset.mem_filter.mp hc).2])
    have h1 : (∑ c ∈ K1, eps c * ip (owner c) c) = ∑ c ∈ K1, eps c * ip 1 c :=
      Finset.sum_congr rfl (fun c hc => by rw [(Finset.mem_filter.mp hc).2])
    rw [h0, h1] at hsum_kept
    exact hsum_kept
  -- Master identity
  let Q0 : Int := ∑ c ∈ K0, (eps c * ip 0 c - 2 * (s : Int)) ^ 2
  let Q1 : Int := ∑ c ∈ K1, (eps c * ip 1 c - 2 * (s : Int)) ^ 2
  let B1 : Int := ∑ c ∈ K1, (ip 0 c) ^ 2
  let B0 : Int := ∑ c ∈ K0, (ip 1 c) ^ 2
  let u : Int := ip 0 e
  let v : Int := ip 1 e
  let D0 : Int := ∑ c ∈ K0, (eps c * ip 0 c - 2 * (s : Int))
  let D1 : Int := ∑ c ∈ K1, (eps c * ip 1 c - 2 * (s : Int))
  have hQ0_nn : 0 ≤ Q0 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hQ1_nn : 0 ≤ Q1 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB0_nn : 0 ≤ B0 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB1_nn : 0 ≤ B1 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hD_sum : D0 + D1 = 0 := by
    dsimp only [D0, D1]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcardZ : (K0.card : Int) + (K1.card : Int) = ((N - 1 : Nat) : Int) := by exact_mod_cast hm_sum
    have hmul : ((K0.card : Int) + (K1.card : Int)) * (2 * (s : Int)) = ((N - 1 : Nat) : Int) * (2 * (s : Int)) := by
      rw [hcardZ]
    linarith
  have hN2s : (N : Int) = 2 * (s : Int) ^ 2 := by dsimp only [N]; push_cast; ring
  have hEq1 : Q0 + 4 * (s : Int) * D0 + 2 * (N : Int) * (K0.card : Int) + B1 + u ^ 2 = (N : Int) ^ 2 := by
    have hsp := hsum_all_split (fun c => (ip 0 c) ^ 2)
    rw [hP0] at hsp
    have hK0_exp : (∑ c ∈ K0, (ip 0 c) ^ 2) = Q0 + 4 * (s : Int) * D0 + 4 * (s : Int) ^ 2 * (K0.card : Int) := by
      dsimp only [Q0, D0]
      have hterm : ∀ c ∈ K0, (ip 0 c) ^ 2 =
          (eps c * ip 0 c - 2 * (s : Int)) ^ 2 + 4 * (s : Int) * (eps c * ip 0 c - 2 * (s : Int)) + 4 * (s : Int) ^ 2 := by
        intro c _
        have heps2 : (eps c) ^ 2 = 1 := bSign_sq (pol c)
        have hsq : (eps c * ip 0 c) ^ 2 = (ip 0 c) ^ 2 := by rw [mul_pow, heps2, one_mul]
        linarith
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    have h2NK : 2 * (N : Int) * (K0.card : Int) = 4 * (s : Int) ^ 2 * (K0.card : Int) := by rw [hN2s]; ring
    change (N : Int) ^ 2 = (∑ c ∈ K0, (ip 0 c) ^ 2) + B1 + u ^ 2 at hsp
    linarith
  have hEq2 : Q1 + 4 * (s : Int) * D1 + 2 * (N : Int) * (K1.card : Int) + B0 + v ^ 2 = (N : Int) ^ 2 := by
    have hsp := hsum_all_split (fun c => (ip 1 c) ^ 2)
    rw [hP1] at hsp
    have hK1_exp : (∑ c ∈ K1, (ip 1 c) ^ 2) = Q1 + 4 * (s : Int) * D1 + 4 * (s : Int) ^ 2 * (K1.card : Int) := by
      dsimp only [Q1, D1]
      have hterm : ∀ c ∈ K1, (ip 1 c) ^ 2 =
          (eps c * ip 1 c - 2 * (s : Int)) ^ 2 + 4 * (s : Int) * (eps c * ip 1 c - 2 * (s : Int)) + 4 * (s : Int) ^ 2 := by
        intro c _
        have heps2 : (eps c) ^ 2 = 1 := bSign_sq (pol c)
        have hsq : (eps c * ip 1 c) ^ 2 = (ip 1 c) ^ 2 := by rw [mul_pow, heps2, one_mul]
        linarith
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    have h2NK : 2 * (N : Int) * (K1.card : Int) = 4 * (s : Int) ^ 2 * (K1.card : Int) := by rw [hN2s]; ring
    change (N : Int) ^ 2 = B0 + (∑ c ∈ K1, (ip 1 c) ^ 2) + v ^ 2 at hsp
    linarith
  have hMaster : Q0 + Q1 + B0 + B1 + u ^ 2 + v ^ 2 = 2 * (N : Int) := by
    have hcardZ : (K0.card : Int) + (K1.card : Int) = (N : Int) - 1 := by
      have : K0.card + K1.card + 1 = N := by omega
      omega
    have h1 : 4 * (s : Int) * D0 + 4 * (s : Int) * D1 = 0 := by
      have : 4 * (s : Int) * (D0 + D1) = 0 := by rw [hD_sum, mul_zero]
      linarith
    have h2 : 2 * (N : Int) * (K0.card : Int) + 2 * (N : Int) * (K1.card : Int) = 2 * (N : Int) ^ 2 - 2 * (N : Int) := by
      calc 2 * (N : Int) * (K0.card : Int) + 2 * (N : Int) * (K1.card : Int)
          = 2 * (N : Int) * ((K0.card : Int) + (K1.card : Int)) := by ring
        _ = 2 * (N : Int) * ((N : Int) - 1) := by rw [hcardZ]
        _ = 2 * (N : Int) ^ 2 - 2 * (N : Int) := by ring
    linarith
  -- Mod-4 miracle: EVERY ip a c is divisible by 4!
  have hip_mod4 : ∀ (a : Fin 2) (c : Fin N), ip a c % 4 = 0 := by
    intro a c
    have hsame : ∀ k : Fin N, ip a k % 4 = ip a c0 % 4 := fun k => ip_mod4_const hs_even H hcol c0 hc0 (row a) k
    have heven : ip a c0 % 2 = 0 := by
      have h1 : ip a c0 = 2 * ((Finset.univ.filter (fun i : Fin N => row a i = H i c0)).card : Int) - (N : Int) :=
        sum_pm_eq_card (row a) (fun i => H i c0)
      have hN_even : (N : Int) % 2 = 0 := by dsimp only [N]; push_cast; omega
      omega
    by_contra hne0
    have hmod2 : ∀ k : Fin N, ip a k % 4 = 2 := by
      intro k; have := hsame k; have := hsame c; omega
    have h2s_mod4 : (2 * (s : Int)) % 4 = 0 := by omega
    have hge4 : ∀ x : Int, x % 4 = 2 → 4 ≤ x ^ 2 := by
      intro x hx
      have hne : x ≠ 0 := by omega
      have hge2 : 2 ≤ x ∨ x ≤ -2 := by omega
      rcases hge2 with h1 | h1 <;> nlinarith
    have ha_cases : a = 0 ∨ a = 1 := by omega
    rcases ha_cases with rfl | rfl
    · have hQ0_ge : 4 * (K0.card : Int) ≤ Q0 := by
        have : ∀ k ∈ K0, (4 : Int) ≤ (eps k * ip 0 k - 2 * (s : Int)) ^ 2 := by
          intro k _
          have hk2 : ip 0 k % 4 = 2 := hmod2 k
          have heps1 : eps k = 1 ∨ eps k = -1 := by dsimp only [eps, bSign]; cases pol k <;> omega
          apply hge4; rcases heps1 with h1 | h1 <;> rw [h1] <;> omega
        have := Finset.sum_le_sum this
        simpa [Q0, Finset.sum_const, nsmul_eq_mul, mul_comm] using this
      have hB1_ge : 4 * (K1.card : Int) ≤ B1 := by
        have := Finset.sum_le_sum (fun k (_ : k ∈ K1) => hge4 (ip 0 k) (hmod2 k))
        simpa [B1, Finset.sum_const, nsmul_eq_mul, mul_comm] using this
      have hu_ge : 4 ≤ u ^ 2 := hge4 u (hmod2 e)
      have hcardZ : (K0.card : Int) + (K1.card : Int) + 1 = (N : Int) := by omega
      linarith [sq_nonneg v]
    · have hQ1_ge : 4 * (K1.card : Int) ≤ Q1 := by
        have : ∀ k ∈ K1, (4 : Int) ≤ (eps k * ip 1 k - 2 * (s : Int)) ^ 2 := by
          intro k _
          have hk2 : ip 1 k % 4 = 2 := hmod2 k
          have heps1 : eps k = 1 ∨ eps k = -1 := by dsimp only [eps, bSign]; cases pol k <;> omega
          apply hge4; rcases heps1 with h1 | h1 <;> rw [h1] <;> omega
        have := Finset.sum_le_sum this
        simpa [Q1, Finset.sum_const, nsmul_eq_mul, mul_comm] using this
      have hB0_ge : 4 * (K0.card : Int) ≤ B0 := by
        have := Finset.sum_le_sum (fun k (_ : k ∈ K0) => hge4 (ip 1 k) (hmod2 k))
        simpa [B0, Finset.sum_const, nsmul_eq_mul, mul_comm] using this
      have hv_ge : 4 ≤ v ^ 2 := hge4 v (hmod2 e)
      have hcardZ : (K0.card : Int) + (K1.card : Int) + 1 = (N : Int) := by omega
      linarith [sq_nonneg u]
  exact ⟨hP0, hP1, hD_sum, hEq1, hEq2, hMaster, hip_mod4⟩

private lemma s2_R_cases {s : Nat} (hs : 2 ≤ s) (hs2 : s = 2) (hs_even : s % 2 = 0)
    (H : Fin (2 * s ^ 2) → Fin (2 * s ^ 2) → Bool)
    (hcol : ∀ c k, c ≠ k → 2 * (Finset.univ.filter (fun i : Fin (2 * s ^ 2) => H i c ≠ H i k)).card = 2 * s ^ 2)
    (hrow : ∀ i j, i ≠ j → 2 * (Finset.univ.filter (fun c : Fin (2 * s ^ 2) => H i c ≠ H j c)).card = 2 * s ^ 2)
    (hi0_ex : ∃ i, ∀ c, H i c = false) (hc0_ex : ∃ c, ∀ i, H i c = false)
    (e : Fin (2 * s ^ 2)) (owner : Fin (2 * s ^ 2) → Fin 2)
    (pol : Fin (2 * s ^ 2) → Bool) (row : Fin 2 → Fin (2 * s ^ 2) → Bool)
    (hfit : 2 * ((Finset.univ.erase e).sum (fun c =>
      (Finset.univ.filter (fun i : Fin (2 * s ^ 2) => Bool.xor (row (owner c) i) (pol c) = H i c)).card)) =
      (2 * s ^ 2 - 1) * (2 * s ^ 2 + 2 * s)) :
    (∑ i : Fin (2 * s ^ 2), bSign (row 0 i) * bSign (row 1 i)) = 0 ∨
    (∑ i : Fin (2 * s ^ 2), bSign (row 0 i) * bSign (row 1 i)) = 2 ∨
    (∑ i : Fin (2 * s ^ 2), bSign (row 0 i) * bSign (row 1 i)) = -2 := by
  let N := 2 * s ^ 2
  have hN_pos : 0 < N := by dsimp only [N]; nlinarith
  rcases hi0_ex with ⟨i0, hi0⟩
  rcases hc0_ex with ⟨c0, hc0⟩
  let kept : Finset (Fin N) := Finset.univ.erase e
  let K0 : Finset (Fin N) := kept.filter (fun c => owner c = 0)
  let K1 : Finset (Fin N) := kept.filter (fun c => owner c = 1)
  let ip : Fin 2 → Fin N → Int := fun a c => ∑ i : Fin N, bSign (row a i) * bSign (H i c)
  let eps : Fin N → Int := fun c => bSign (pol c)
  have hK_disj : Disjoint K0 K1 := by
    rw [Finset.disjoint_left]; intro c h0 h1
    rw [Finset.mem_filter] at h0 h1; exact absurd (h0.2.symm.trans h1.2) (by decide)
  have hK_union : K0 ∪ K1 = kept := by
    ext c; simp only [K0, K1, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; have ho : owner c = 0 ∨ owner c = 1 := by omega
      rcases ho with ho | ho <;> simp [h, ho]
  have hkept_card : kept.card = N - 1 := by simp [kept, Finset.card_erase_of_mem]
  have hm_sum : K0.card + K1.card = N - 1 := by
    rw [← Finset.card_union_of_disjoint hK_disj, hK_union, hkept_card]
  have hsum_all_split : ∀ g : Fin N → Int,
      (∑ c : Fin N, g c) = (∑ c ∈ K0, g c) + (∑ c ∈ K1, g c) + g e := by
    intro g
    have h1 : (∑ c : Fin N, g c) = g e + ∑ c ∈ kept, g c :=
      (Finset.add_sum_erase Finset.univ g (Finset.mem_univ e)).symm
    rw [h1, ← hK_union, Finset.sum_union hK_disj]; ring
  let Q0 : Int := ∑ c ∈ K0, (eps c * ip 0 c - 2 * (s : Int)) ^ 2
  let Q1 : Int := ∑ c ∈ K1, (eps c * ip 1 c - 2 * (s : Int)) ^ 2
  let B1 : Int := ∑ c ∈ K1, (ip 0 c) ^ 2
  let B0 : Int := ∑ c ∈ K0, (ip 1 c) ^ 2
  let u : Int := ip 0 e
  let v : Int := ip 1 e
  let D0 : Int := ∑ c ∈ K0, (eps c * ip 0 c - 2 * (s : Int))
  let D1 : Int := ∑ c ∈ K1, (eps c * ip 1 c - 2 * (s : Int))
  have hQ0_nn : 0 ≤ Q0 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hQ1_nn : 0 ≤ Q1 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB0_nn : 0 ≤ B0 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB1_nn : 0 ≤ B1 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rcases hadamard_fit_master hs hs_even H hcol hrow ⟨i0, hi0⟩ ⟨c0, hc0⟩ e owner pol row hfit with
    ⟨hP0, hP1, hD_sum, hEq1, hEq2, hMaster, hip_mod4⟩
  change (∑ c : Fin N, (ip 0 c) ^ 2) = (N : Int) ^ 2 at hP0
  change (∑ c : Fin N, (ip 1 c) ^ 2) = (N : Int) ^ 2 at hP1
  change D0 + D1 = 0 at hD_sum
  change Q0 + 4 * (s : Int) * D0 + 2 * (N : Int) * (K0.card : Int) + B1 + u ^ 2 = (N : Int) ^ 2 at hEq1
  change Q1 + 4 * (s : Int) * D1 + 2 * (N : Int) * (K1.card : Int) + B0 + v ^ 2 = (N : Int) ^ 2 at hEq2
  change Q0 + Q1 + B0 + B1 + u ^ 2 + v ^ 2 = 2 * (N : Int) at hMaster
  change ∀ (a : Fin 2) (c : Fin N), ip a c % 4 = 0 at hip_mod4
  let R : Int := ∑ i : Fin N, bSign (row 0 i) * bSign (row 1 i)
  have hR_parseval : (N : Int) * R = (∑ c ∈ K0, ip 0 c * ip 1 c) + (∑ c ∈ K1, ip 0 c * ip 1 c) + u * v := by
    have h := hadamard_parseval H hrow (fun i => bSign (row 0 i)) (fun i => bSign (row 1 i))
    rw [hsum_all_split (fun c => ip 0 c * ip 1 c)] at h
    exact h.symm
  have hN8 : (N : Int) = 8 := by dsimp only [N]; rw [hs2]; norm_num
  have h2s4 : 2 * (s : Int) = 4 := by omega
  have hM16 : Q0 + Q1 + B0 + B1 + u ^ 2 + v ^ 2 = 16 := by linarith
  have hdiv16_sq : ∀ x : Int, x % 4 = 0 → x ^ 2 % 16 = 0 := by
    intro x hx; have : x = 4 * (x / 4) := by omega
    rw [this]; ring_nf; omega
  have hQ0_16 : Q0 % 16 = 0 := by
    have hdvd : (16 : Int) ∣ Q0 := Finset.dvd_sum (fun c _ => by
      have hc := hip_mod4 0 c
      have heps1 : eps c = 1 ∨ eps c = -1 := by dsimp only [eps, bSign]; cases pol c <;> omega
      have hm4 : (eps c * ip 0 c - 2 * (s : Int)) % 4 = 0 := by rcases heps1 with h1 | h1 <;> rw [h1] <;> omega
      exact Int.dvd_of_emod_eq_zero (hdiv16_sq _ hm4))
    exact Int.emod_eq_zero_of_dvd hdvd
  have hQ1_16 : Q1 % 16 = 0 := by
    have hdvd : (16 : Int) ∣ Q1 := Finset.dvd_sum (fun c _ => by
      have hc := hip_mod4 1 c
      have heps1 : eps c = 1 ∨ eps c = -1 := by dsimp only [eps, bSign]; cases pol c <;> omega
      have hm4 : (eps c * ip 1 c - 2 * (s : Int)) % 4 = 0 := by rcases heps1 with h1 | h1 <;> rw [h1] <;> omega
      exact Int.dvd_of_emod_eq_zero (hdiv16_sq _ hm4))
    exact Int.emod_eq_zero_of_dvd hdvd
  have hB0_16 : B0 % 16 = 0 := Int.emod_eq_zero_of_dvd
    (Finset.dvd_sum (fun c _ => Int.dvd_of_emod_eq_zero (hdiv16_sq _ (hip_mod4 1 c))))
  have hB1_16 : B1 % 16 = 0 := Int.emod_eq_zero_of_dvd
    (Finset.dvd_sum (fun c _ => Int.dvd_of_emod_eq_zero (hdiv16_sq _ (hip_mod4 0 c))))
  have hu_16 : u ^ 2 % 16 = 0 := hdiv16_sq u (hip_mod4 0 e)
  have hv_16 : v ^ 2 % 16 = 0 := hdiv16_sq v (hip_mod4 1 e)
  have hu_nn : 0 ≤ u ^ 2 := sq_nonneg u
  have hv_nn : 0 ≤ v ^ 2 := sq_nonneg v
  -- Helper: if sum of nonnegative squares = 0, every element is 0
  have hsum_sq_zero : ∀ (S : Finset (Fin N)) (g : Fin N → Int),
      (∑ c ∈ S, (g c) ^ 2) = 0 → ∀ c ∈ S, g c = 0 := by
    intro S g h0 c hc
    have hle : (g c) ^ 2 ≤ ∑ k ∈ S, (g k) ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) hc
    have hsq0 : (g c) ^ 2 = 0 := le_antisymm (h0 ▸ hle) (sq_nonneg (g c))
    exact sq_eq_zero_iff.mp hsq0
  -- Helper: if sum of nonnegative multiples of 16 equals 16, there is a unique nonzero element!
  have hR_cases : R = 0 ∨ R = 2 ∨ R = -2 := by
    by_cases hB0_pos : B0 = 16
    · have hQ0_0 : Q0 = 0 := by omega
      have hQ1_0 : Q1 = 0 := by omega
      have hB1_0 : B1 = 0 := by omega
      have hu_0 : u = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg u, sq_nonneg v])
      have hv_0 : v = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg u, sq_nonneg v])
      have hK1_zero : ∀ c ∈ K1, ip 0 c = 0 := hsum_sq_zero K1 (ip 0) hB1_0
      have hK0_ip0 : ∀ c ∈ K0, (ip 0 c) ^ 2 = 16 := by
        intro c hc
        have h0 := hsum_sq_zero K0 (fun k => eps k * ip 0 k - 2 * (s : Int)) hQ0_0 c hc
        have heps2 : (eps c) ^ 2 = 1 := bSign_sq (pol c)
        have h1 : eps c * ip 0 c = 4 := by omega
        have h2 : (eps c * ip 0 c) ^ 2 = 16 := by rw [h1]; norm_num
        rw [mul_pow, heps2, one_mul] at h2; exact h2
      have hCS := cauchy_schwarz_int K0 (ip 0) (ip 1)
      have hsum_K0_ip0 : (∑ c ∈ K0, (ip 0 c) ^ 2) = 16 * (K0.card : Int) := by
        rw [Finset.sum_congr rfl hK0_ip0, Finset.sum_const, nsmul_eq_mul, mul_comm]
      -- Actually even sharper: exactly ONE c* in K0 has (ip 1 c*)^2 = 16!
      have hex : ∃ c1 ∈ K0, (ip 1 c1) ^ 2 = 16 ∧ ∀ c ∈ K0, c ≠ c1 → ip 1 c = 0 := by
        have hne : ∃ c1 ∈ K0, ip 1 c1 ≠ 0 := by
          by_contra hall; push Not at hall
          have : B0 = 0 := Finset.sum_eq_zero (fun c hc => by rw [hall c hc]; norm_num)
          omega
        rcases hne with ⟨c1, hc1, hne1⟩
        have hc1_ge : 16 ≤ (ip 1 c1) ^ 2 := by
          have := hip_mod4 1 c1
          have : 4 ≤ ip 1 c1 ∨ ip 1 c1 ≤ -4 := by omega
          rcases this with h1 | h1 <;> nlinarith only [h1]
        have hrest : (∑ c ∈ K0.erase c1, (ip 1 c) ^ 2) = 0 := by
          have hsp := Finset.add_sum_erase K0 (fun c => (ip 1 c) ^ 2) hc1
          have hnn : 0 ≤ ∑ c ∈ K0.erase c1, (ip 1 c) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          change (ip 1 c1) ^ 2 + ∑ c ∈ K0.erase c1, (ip 1 c) ^ 2 = B0 at hsp
          omega
        have hsp := Finset.add_sum_erase K0 (fun c => (ip 1 c) ^ 2) hc1
        change (ip 1 c1) ^ 2 + ∑ c ∈ K0.erase c1, (ip 1 c) ^ 2 = B0 at hsp
        refine ⟨c1, hc1, by omega, fun c hc hnec => ?_⟩
        exact hsum_sq_zero (K0.erase c1) (ip 1) hrest c (Finset.mem_erase.mpr ⟨hnec, hc⟩)
      rcases hex with ⟨c1, hc1, hc1_sq, hrest⟩
      have hsum0 : (∑ c ∈ K0, ip 0 c * ip 1 c) = ip 0 c1 * ip 1 c1 := by
        rw [← Finset.add_sum_erase _ _ hc1]
        have hz : (∑ c ∈ K0.erase c1, ip 0 c * ip 1 c) = 0 :=
          Finset.sum_eq_zero (fun c hc => by rw [hrest c (Finset.mem_erase.mp hc).2 (Finset.mem_erase.mp hc).1, mul_zero])
        omega
      have hsum1 : (∑ c ∈ K1, ip 0 c * ip 1 c) = 0 :=
        Finset.sum_eq_zero (fun c hc => by rw [hK1_zero c hc, zero_mul])
      rw [hsum0, hsum1, hu_0, hv_0, hN8] at hR_parseval
      have hsq_prod : (ip 0 c1 * ip 1 c1) ^ 2 = 256 := by
        have h1 := hK0_ip0 c1 hc1; rw [mul_pow, h1, hc1_sq]; norm_num
      have hpm16 : ip 0 c1 * ip 1 c1 = 16 ∨ ip 0 c1 * ip 1 c1 = -16 := by
        have : (ip 0 c1 * ip 1 c1 - 16) * (ip 0 c1 * ip 1 c1 + 16) = 0 := by linarith
        rcases mul_eq_zero.mp this with h1 | h1 <;> omega
      rcases hpm16 with h1 | h1 <;> omega
    · by_cases hB1_pos : B1 = 16
      · have hQ0_0 : Q0 = 0 := by omega
        have hQ1_0 : Q1 = 0 := by omega
        have hB0_0 : B0 = 0 := by omega
        have hu_0 : u = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg u, sq_nonneg v])
        have hv_0 : v = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg u, sq_nonneg v])
        have hK0_zero : ∀ c ∈ K0, ip 1 c = 0 := hsum_sq_zero K0 (ip 1) hB0_0
        have hK1_ip1 : ∀ c ∈ K1, (ip 1 c) ^ 2 = 16 := by
          intro c hc
          have h0 := hsum_sq_zero K1 (fun k => eps k * ip 1 k - 2 * (s : Int)) hQ1_0 c hc
          have heps2 : (eps c) ^ 2 = 1 := bSign_sq (pol c)
          have h1 : eps c * ip 1 c = 4 := by omega
          have h2 : (eps c * ip 1 c) ^ 2 = 16 := by rw [h1]; norm_num
          rw [mul_pow, heps2, one_mul] at h2; exact h2
        have hex : ∃ c1 ∈ K1, (ip 0 c1) ^ 2 = 16 ∧ ∀ c ∈ K1, c ≠ c1 → ip 0 c = 0 := by
          have hne : ∃ c1 ∈ K1, ip 0 c1 ≠ 0 := by
            by_contra hall; push Not at hall
            have : B1 = 0 := Finset.sum_eq_zero (fun c hc => by rw [hall c hc]; norm_num)
            omega
          rcases hne with ⟨c1, hc1, hne1⟩
          have hc1_ge : 16 ≤ (ip 0 c1) ^ 2 := by
            have := hip_mod4 0 c1
            have : 4 ≤ ip 0 c1 ∨ ip 0 c1 ≤ -4 := by omega
            rcases this with h1 | h1 <;> nlinarith only [h1]
          have hrest : (∑ c ∈ K1.erase c1, (ip 0 c) ^ 2) = 0 := by
            have hsp := Finset.add_sum_erase K1 (fun c => (ip 0 c) ^ 2) hc1
            have hnn : 0 ≤ ∑ c ∈ K1.erase c1, (ip 0 c) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
            change (ip 0 c1) ^ 2 + ∑ c ∈ K1.erase c1, (ip 0 c) ^ 2 = B1 at hsp
            omega
          have hsp := Finset.add_sum_erase K1 (fun c => (ip 0 c) ^ 2) hc1
          change (ip 0 c1) ^ 2 + ∑ c ∈ K1.erase c1, (ip 0 c) ^ 2 = B1 at hsp
          refine ⟨c1, hc1, by omega, fun c hc hnec => ?_⟩
          exact hsum_sq_zero (K1.erase c1) (ip 0) hrest c (Finset.mem_erase.mpr ⟨hnec, hc⟩)
        rcases hex with ⟨c1, hc1, hc1_sq, hrest⟩
        have hsum1 : (∑ c ∈ K1, ip 0 c * ip 1 c) = ip 0 c1 * ip 1 c1 := by
          rw [← Finset.add_sum_erase _ _ hc1]
          have hz : (∑ c ∈ K1.erase c1, ip 0 c * ip 1 c) = 0 :=
            Finset.sum_eq_zero (fun c hc => by rw [hrest c (Finset.mem_erase.mp hc).2 (Finset.mem_erase.mp hc).1, zero_mul])
          omega
        have hsum0 : (∑ c ∈ K0, ip 0 c * ip 1 c) = 0 :=
          Finset.sum_eq_zero (fun c hc => by rw [hK0_zero c hc, mul_zero])
        rw [hsum0, hsum1, hu_0, hv_0, hN8] at hR_parseval
        have hsq_prod : (ip 0 c1 * ip 1 c1) ^ 2 = 256 := by
          have h1 := hK1_ip1 c1 hc1; rw [mul_pow, h1, hc1_sq]; norm_num
        have hpm16 : ip 0 c1 * ip 1 c1 = 16 ∨ ip 0 c1 * ip 1 c1 = -16 := by
          have : (ip 0 c1 * ip 1 c1 - 16) * (ip 0 c1 * ip 1 c1 + 16) = 0 := by linarith
          rcases mul_eq_zero.mp this with h1 | h1 <;> omega
        rcases hpm16 with h1 | h1 <;> omega
      · left
        have hB0_0 : B0 = 0 := by omega
        have hB1_0 : B1 = 0 := by omega
        have huv0 : u * v = 0 := by
          have : u ^ 2 = 0 ∨ v ^ 2 = 0 := by omega
          rcases this with h1 | h1
          · rw [sq_eq_zero_iff.mp h1, zero_mul]
          · rw [sq_eq_zero_iff.mp h1, mul_zero]
        have hsum0 : (∑ c ∈ K0, ip 0 c * ip 1 c) = 0 :=
          Finset.sum_eq_zero (fun c hc => by rw [hsum_sq_zero K0 (ip 1) hB0_0 c hc, mul_zero])
        have hsum1 : (∑ c ∈ K1, ip 0 c * ip 1 c) = 0 :=
          Finset.sum_eq_zero (fun c hc => by rw [hsum_sq_zero K1 (ip 0) hB1_0 c hc, zero_mul])
        rw [hsum0, hsum1, huv0, hN8] at hR_parseval
        omega
  exact hR_cases

private lemma s2_ip_c0_lt_8 {s : Nat} (hs : 2 ≤ s) (hs2 : s = 2) (hs_even : s % 2 = 0)
    (H : Fin (2 * s ^ 2) → Fin (2 * s ^ 2) → Bool)
    (hcol : ∀ c k, c ≠ k → 2 * (Finset.univ.filter (fun i : Fin (2 * s ^ 2) => H i c ≠ H i k)).card = 2 * s ^ 2)
    (hrow : ∀ i j, i ≠ j → 2 * (Finset.univ.filter (fun c : Fin (2 * s ^ 2) => H i c ≠ H j c)).card = 2 * s ^ 2)
    (hi0_ex : ∃ i, ∀ c, H i c = false) (c0 : Fin (2 * s ^ 2)) (hc0 : ∀ i, H i c0 = false)
    (e : Fin (2 * s ^ 2)) (owner : Fin (2 * s ^ 2) → Fin 2)
    (pol : Fin (2 * s ^ 2) → Bool) (row : Fin 2 → Fin (2 * s ^ 2) → Bool)
    (hfit : 2 * ((Finset.univ.erase e).sum (fun c =>
      (Finset.univ.filter (fun i : Fin (2 * s ^ 2) => Bool.xor (row (owner c) i) (pol c) = H i c)).card)) =
      (2 * s ^ 2 - 1) * (2 * s ^ 2 + 2 * s)) :
    ∀ a : Fin 2, |fitIP H row a c0| < 8 := by
  let N := 2 * s ^ 2
  have hN_pos : 0 < N := by dsimp only [N]; nlinarith
  rcases hi0_ex with ⟨i0, hi0⟩
  let kept : Finset (Fin N) := Finset.univ.erase e
  let K0 : Finset (Fin N) := kept.filter (fun c => owner c = 0)
  let K1 : Finset (Fin N) := kept.filter (fun c => owner c = 1)
  let ip : Fin 2 → Fin N → Int := fun a c => ∑ i : Fin N, bSign (row a i) * bSign (H i c)
  let eps : Fin N → Int := fun c => bSign (pol c)
  have hK_disj : Disjoint K0 K1 := by
    rw [Finset.disjoint_left]; intro c h0 h1
    rw [Finset.mem_filter] at h0 h1; exact absurd (h0.2.symm.trans h1.2) (by decide)
  have hK_union : K0 ∪ K1 = kept := by
    ext c; simp only [K0, K1, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; have ho : owner c = 0 ∨ owner c = 1 := by omega
      rcases ho with ho | ho <;> simp [h, ho]
  have hkept_card : kept.card = N - 1 := by simp [kept, Finset.card_erase_of_mem]
  have hm_sum : K0.card + K1.card = N - 1 := by
    rw [← Finset.card_union_of_disjoint hK_disj, hK_union, hkept_card]
  have hsum_all_split : ∀ g : Fin N → Int,
      (∑ c : Fin N, g c) = (∑ c ∈ K0, g c) + (∑ c ∈ K1, g c) + g e := by
    intro g
    have h1 : (∑ c : Fin N, g c) = g e + ∑ c ∈ kept, g c :=
      (Finset.add_sum_erase Finset.univ g (Finset.mem_univ e)).symm
    rw [h1, ← hK_union, Finset.sum_union hK_disj]; ring
  let Q0 : Int := ∑ c ∈ K0, (eps c * ip 0 c - 2 * (s : Int)) ^ 2
  let Q1 : Int := ∑ c ∈ K1, (eps c * ip 1 c - 2 * (s : Int)) ^ 2
  let B1 : Int := ∑ c ∈ K1, (ip 0 c) ^ 2
  let B0 : Int := ∑ c ∈ K0, (ip 1 c) ^ 2
  let u : Int := ip 0 e
  let v : Int := ip 1 e
  let D0 : Int := ∑ c ∈ K0, (eps c * ip 0 c - 2 * (s : Int))
  let D1 : Int := ∑ c ∈ K1, (eps c * ip 1 c - 2 * (s : Int))
  have hQ0_nn : 0 ≤ Q0 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hQ1_nn : 0 ≤ Q1 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB0_nn : 0 ≤ B0 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB1_nn : 0 ≤ B1 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rcases hadamard_fit_master hs hs_even H hcol hrow ⟨i0, hi0⟩ ⟨c0, hc0⟩ e owner pol row hfit with
    ⟨hP0, hP1, hD_sum, hEq1, hEq2, hMaster, hip_mod4⟩
  change (∑ c : Fin N, (ip 0 c) ^ 2) = (N : Int) ^ 2 at hP0
  change (∑ c : Fin N, (ip 1 c) ^ 2) = (N : Int) ^ 2 at hP1
  change D0 + D1 = 0 at hD_sum
  change Q0 + 4 * (s : Int) * D0 + 2 * (N : Int) * (K0.card : Int) + B1 + u ^ 2 = (N : Int) ^ 2 at hEq1
  change Q1 + 4 * (s : Int) * D1 + 2 * (N : Int) * (K1.card : Int) + B0 + v ^ 2 = (N : Int) ^ 2 at hEq2
  change Q0 + Q1 + B0 + B1 + u ^ 2 + v ^ 2 = 2 * (N : Int) at hMaster
  change ∀ (a : Fin 2) (c : Fin N), ip a c % 4 = 0 at hip_mod4
  have hN8 : (N : Int) = 8 := by dsimp only [N]; rw [hs2]; norm_num
  have h2s4 : 2 * (s : Int) = 4 := by omega
  have hM16 : Q0 + Q1 + B0 + B1 + u ^ 2 + v ^ 2 = 16 := by linarith
  have hdiv16_sq : ∀ x : Int, x % 4 = 0 → x ^ 2 % 16 = 0 := by
    intro x hx; have : x = 4 * (x / 4) := by omega
    rw [this]; ring_nf; omega
  have hQ0_16 : Q0 % 16 = 0 := by
    have hdvd : (16 : Int) ∣ Q0 := Finset.dvd_sum (fun c _ => by
      have hc := hip_mod4 0 c
      have heps1 : eps c = 1 ∨ eps c = -1 := by dsimp only [eps, bSign]; cases pol c <;> omega
      have hm4 : (eps c * ip 0 c - 2 * (s : Int)) % 4 = 0 := by rcases heps1 with h1 | h1 <;> rw [h1] <;> omega
      exact Int.dvd_of_emod_eq_zero (hdiv16_sq _ hm4))
    exact Int.emod_eq_zero_of_dvd hdvd
  have hQ1_16 : Q1 % 16 = 0 := by
    have hdvd : (16 : Int) ∣ Q1 := Finset.dvd_sum (fun c _ => by
      have hc := hip_mod4 1 c
      have heps1 : eps c = 1 ∨ eps c = -1 := by dsimp only [eps, bSign]; cases pol c <;> omega
      have hm4 : (eps c * ip 1 c - 2 * (s : Int)) % 4 = 0 := by rcases heps1 with h1 | h1 <;> rw [h1] <;> omega
      exact Int.dvd_of_emod_eq_zero (hdiv16_sq _ hm4))
    exact Int.emod_eq_zero_of_dvd hdvd
  have hB0_16 : B0 % 16 = 0 := Int.emod_eq_zero_of_dvd
    (Finset.dvd_sum (fun c _ => Int.dvd_of_emod_eq_zero (hdiv16_sq _ (hip_mod4 1 c))))
  have hB1_16 : B1 % 16 = 0 := Int.emod_eq_zero_of_dvd
    (Finset.dvd_sum (fun c _ => Int.dvd_of_emod_eq_zero (hdiv16_sq _ (hip_mod4 0 c))))
  have hu_16 : u ^ 2 % 16 = 0 := hdiv16_sq u (hip_mod4 0 e)
  have hv_16 : v ^ 2 % 16 = 0 := hdiv16_sq v (hip_mod4 1 e)
  have hu_nn : 0 ≤ u ^ 2 := sq_nonneg u
  have hv_nn : 0 ≤ v ^ 2 := sq_nonneg v
  -- Helper: if sum of nonnegative squares = 0, every element is 0
  have hsum_sq_zero : ∀ (S : Finset (Fin N)) (g : Fin N → Int),
      (∑ c ∈ S, (g c) ^ 2) = 0 → ∀ c ∈ S, g c = 0 := by
    intro S g h0 c hc
    have hle : (g c) ^ 2 ≤ ∑ k ∈ S, (g k) ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) hc
    have hsq0 : (g c) ^ 2 = 0 := le_antisymm (h0 ▸ hle) (sq_nonneg (g c))
    exact sq_eq_zero_iff.mp hsq0
  have hN64 : (N : Int) ^ 2 = 64 := by rw [hN8]; norm_num
  have hno8 : ∀ a : Fin 2, |ip a c0| < 8 := by
    intro a
    have ha_or : a = 0 ∨ a = 1 := by omega
    have hP : (∑ c : Fin N, (ip a c) ^ 2) = 64 := by
      rcases ha_or with rfl | rfl
      · rw [hP0, hN64]
      · rw [hP1, hN64]
    have hle8 : |ip a c0| ≤ 8 := by
      have hsq : (ip a c0) ^ 2 ≤ ∑ c : Fin N, (ip a c) ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ c0)
      nlinarith only [hsq, hP, sq_abs (ip a c0)]
    by_contra hge8
    have heq8 : (ip a c0) ^ 2 = 64 := by
      have h8 : |ip a c0| = 8 := by linarith
      have hsq' := sq_abs (ip a c0); nlinarith only [h8, hsq']
    have hrest0 : ∀ c : Fin N, c ≠ c0 → ip a c = 0 := by
      intro c hne
      have hsp := Finset.add_sum_erase Finset.univ (fun k => (ip a k) ^ 2) (Finset.mem_univ c0)
      have hz : (∑ k ∈ Finset.univ.erase c0, (ip a k) ^ 2) = 0 := by linarith
      exact hsum_sq_zero _ _ hz c (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c⟩)
    rcases ha_or with rfl | rfl
    · have hK0_le : K0.card ≤ 2 := by
        have hsub : (K0.erase c0).card * 16 ≤ Q0 := by
          have h1 : ∀ c ∈ K0.erase c0, (16 : Int) ≤ (eps c * ip 0 c - 2 * (s : Int)) ^ 2 := by
            intro c hc
            rw [hrest0 c (Finset.mem_erase.mp hc).1]; norm_num [h2s4]
          have h2 := Finset.sum_le_sum h1
          have h3 : (∑ c ∈ K0.erase c0, (eps c * ip 0 c - 2 * (s : Int)) ^ 2) ≤ Q0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => sq_nonneg _)
          simp only [Finset.sum_const, nsmul_eq_mul] at h2
          linarith
        have : (K0.erase c0).card ≤ 1 := by omega
        have := Finset.card_erase_le (s := K0) (a := c0)
        by_cases hc0K : c0 ∈ K0
        · rw [Finset.card_erase_of_mem hc0K] at *; omega
        · rw [Finset.erase_eq_of_notMem hc0K] at *; omega
      have hK1_ge : 5 ≤ K1.card := by omega
      have hD1_bd : D1 ^ 2 ≤ (K1.card : Int) * Q1 := sq_sum_le_card_mul_sum_sq K1 _
      -- From hEq2: Q1 + 8*D1 + 16*K1.card <= 64, and Q1 <= 16, K1.card >= 5 => 8*D1 <= -16 - Q1 => D1 <= -2!
      -- Since Q1 is 0 or 16: if Q1 = 0 then D1 = 0, 16*5 = 80 <= 64 contradiction!
      -- If Q1 = 16 then K0.erase c0 = empty, so K0.card <= 1, K1.card >= 6, 16 + 8*D1 + 96 <= 64 => D1 <= -6 => D1^2 >= 36,
      -- wait: with Q1 = 16, exactly one elem of K1 has |eps*ip - 4| = 4, so D1 >= -4 (since only one term is -4, others 0)!
      -- Even simpler: if Q1 = 16 then Q0 = 0 so K0.erase c0 = empty -> K0.card <= 1 -> K1.card >= 6 ->
      -- 16 + 8*D1 + 96 <= 64 => D1 <= -6, while D1^2 <= 7*16 = 112... wait: D1 = -4*k for one term so |D1| <= 4!
      -- Check: if Q1 = 16, D1^2 <= 1*16? NO, by CS only 1 term is nonzero, OR check |D1| <= 4 directly!
      -- Wait: each term in D1 is 4*t, so (4*t)^2 <= Q1 <= 16 => |t| <= 1, and at most 1 term has t != 0, so |D1| <= 4!
      have hD1_le4 : -4 ≤ D1 := by
        have hterms : ∀ c ∈ K1, -((eps c * ip 1 c - 2 * (s : Int)) ^ 2) ≤ 4 * (eps c * ip 1 c - 2 * (s : Int)) := by
          intro c _
          have hc4 := hip_mod4 1 c
          have heps1 : eps c = 1 ∨ eps c = -1 := by dsimp only [eps, bSign]; cases pol c <;> omega
          have hm4 : (eps c * ip 1 c - 2 * (s : Int)) % 4 = 0 := by rcases heps1 with h1 | h1 <;> rw [h1] <;> omega
          have : eps c * ip 1 c - 2 * (s : Int) = 0 ∨ 4 ≤ eps c * ip 1 c - 2 * (s : Int) ∨ eps c * ip 1 c - 2 * (s : Int) ≤ -4 := by omega
          rcases this with h0 | h1 | h1
          · rw [h0]; norm_num
          · nlinarith only [h1]
          · nlinarith only [h1]
        have hsum := Finset.sum_le_sum hterms
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum
        change -Q1 ≤ 4 * D1 at hsum
        omega
      by_cases hQ1_0 : Q1 = 0
      · have hD10 : D1 = 0 := sq_eq_zero_iff.mp (by nlinarith only [hD1_bd, hQ1_0, sq_nonneg D1])
        have h2N : 2 * (N : Int) * (K1.card : Int) = 16 * (K1.card : Int) := by rw [hN8]; ring
        have hK1_geZ : (5 : Int) ≤ (K1.card : Int) := by omega
        have h4s0 : 4 * (s : Int) * D1 = 0 := by rw [hD10, mul_zero]
        linarith [hEq2, hB0_nn, sq_nonneg v, hQ1_0, h4s0, h2N, hK1_geZ, hN64]
      · have hQ1_16 : Q1 = 16 := by omega
        have hQ0_0 : Q0 = 0 := by omega
        have hK0_er0 : (K0.erase c0).card = 0 := by
          have h1 : ∀ c ∈ K0.erase c0, (16 : Int) ≤ (eps c * ip 0 c - 2 * (s : Int)) ^ 2 := by
            intro c hc; rw [hrest0 c (Finset.mem_erase.mp hc).1]; norm_num [h2s4]
          have h2 := Finset.sum_le_sum h1
          have h3 : (∑ c ∈ K0.erase c0, (eps c * ip 0 c - 2 * (s : Int)) ^ 2) ≤ Q0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => sq_nonneg _)
          simp only [Finset.sum_const, nsmul_eq_mul] at h2; omega
        have hK0_le1 : K0.card ≤ 1 := by
          by_cases hc0K : c0 ∈ K0
          · rw [Finset.card_erase_of_mem hc0K] at hK0_er0; omega
          · rw [Finset.erase_eq_of_notMem hc0K] at hK0_er0; omega
        have hK1_ge6 : 6 ≤ K1.card := by omega
        have h2N : 2 * (N : Int) * (K1.card : Int) = 16 * (K1.card : Int) := by rw [hN8]; ring
        have h4s : 4 * (s : Int) * D1 = 8 * D1 := by rw [hs2]; ring
        have hK1_geZ : (6 : Int) ≤ (K1.card : Int) := by omega
        linarith [hEq2, hB0_nn, sq_nonneg v, hQ1_16, hD1_le4, h2N, h4s, hK1_geZ, hN64]
    · have hK1_le : K1.card ≤ 2 := by
        have hsub : (K1.erase c0).card * 16 ≤ Q1 := by
          have h1 : ∀ c ∈ K1.erase c0, (16 : Int) ≤ (eps c * ip 1 c - 2 * (s : Int)) ^ 2 := by
            intro c hc; rw [hrest0 c (Finset.mem_erase.mp hc).1]; norm_num [h2s4]
          have h2 := Finset.sum_le_sum h1
          have h3 : (∑ c ∈ K1.erase c0, (eps c * ip 1 c - 2 * (s : Int)) ^ 2) ≤ Q1 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => sq_nonneg _)
          simp only [Finset.sum_const, nsmul_eq_mul] at h2; linarith
        have : (K1.erase c0).card ≤ 1 := by omega
        by_cases hc0K : c0 ∈ K1
        · rw [Finset.card_erase_of_mem hc0K] at *; omega
        · rw [Finset.erase_eq_of_notMem hc0K] at *; omega
      have hD0_le4 : -4 ≤ D0 := by
        have hterms : ∀ c ∈ K0, -((eps c * ip 0 c - 2 * (s : Int)) ^ 2) ≤ 4 * (eps c * ip 0 c - 2 * (s : Int)) := by
          intro c _
          have hc4 := hip_mod4 0 c
          have heps1 : eps c = 1 ∨ eps c = -1 := by dsimp only [eps, bSign]; cases pol c <;> omega
          have hm4 : (eps c * ip 0 c - 2 * (s : Int)) % 4 = 0 := by rcases heps1 with h1 | h1 <;> rw [h1] <;> omega
          have : eps c * ip 0 c - 2 * (s : Int) = 0 ∨ 4 ≤ eps c * ip 0 c - 2 * (s : Int) ∨ eps c * ip 0 c - 2 * (s : Int) ≤ -4 := by omega
          rcases this with h0 | h1 | h1
          · rw [h0]; norm_num
          · nlinarith only [h1]
          · nlinarith only [h1]
        have hsum := Finset.sum_le_sum hterms
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum
        change -Q0 ≤ 4 * D0 at hsum; omega
      have hD0_bd : D0 ^ 2 ≤ (K0.card : Int) * Q0 := sq_sum_le_card_mul_sum_sq K0 _
      by_cases hQ0_0 : Q0 = 0
      · have hD00 : D0 = 0 := sq_eq_zero_iff.mp (by nlinarith only [hD0_bd, hQ0_0, sq_nonneg D0])
        have hK0_ge : 5 ≤ K0.card := by omega
        have h2N : 2 * (N : Int) * (K0.card : Int) = 16 * (K0.card : Int) := by rw [hN8]; ring
        have hK0_geZ : (5 : Int) ≤ (K0.card : Int) := by omega
        have h4s0 : 4 * (s : Int) * D0 = 0 := by rw [hD00, mul_zero]
        linarith [hEq1, hB1_nn, sq_nonneg u, hQ0_0, h4s0, h2N, hK0_geZ, hN64]
      · have hQ0_16 : Q0 = 16 := by omega
        have hQ1_0 : Q1 = 0 := by omega
        have hK1_er0 : (K1.erase c0).card = 0 := by
          have h1 : ∀ c ∈ K1.erase c0, (16 : Int) ≤ (eps c * ip 1 c - 2 * (s : Int)) ^ 2 := by
            intro c hc; rw [hrest0 c (Finset.mem_erase.mp hc).1]; norm_num [h2s4]
          have h2 := Finset.sum_le_sum h1
          have h3 : (∑ c ∈ K1.erase c0, (eps c * ip 1 c - 2 * (s : Int)) ^ 2) ≤ Q1 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => sq_nonneg _)
          simp only [Finset.sum_const, nsmul_eq_mul] at h2; omega
        have hK1_le1 : K1.card ≤ 1 := by
          by_cases hc0K : c0 ∈ K1
          · rw [Finset.card_erase_of_mem hc0K] at hK1_er0; omega
          · rw [Finset.erase_eq_of_notMem hc0K] at hK1_er0; omega
        have hK0_ge6 : 6 ≤ K0.card := by omega
        have h2N : 2 * (N : Int) * (K0.card : Int) = 16 * (K0.card : Int) := by rw [hN8]; ring
        have h4s : 4 * (s : Int) * D0 = 8 * D0 := by rw [hs2]; ring
        have hK0_geZ : (6 : Int) ≤ (K0.card : Int) := by omega
        linarith [hEq1, hB1_nn, sq_nonneg u, hQ0_16, hD0_le4, h2N, h4s, hK0_geZ, hN64]
  exact hno8

private lemma part1_surj_s2 {s : Nat} (hs : 2 ≤ s) (hs2 : s = 2) (hs_even : s % 2 = 0)
    (H : Fin (2 * s ^ 2) → Fin (2 * s ^ 2) → Bool)
    (hcol : ∀ c k, c ≠ k → 2 * (Finset.univ.filter (fun i : Fin (2 * s ^ 2) => H i c ≠ H i k)).card = 2 * s ^ 2)
    (hrow : ∀ i j, i ≠ j → 2 * (Finset.univ.filter (fun c : Fin (2 * s ^ 2) => H i c ≠ H j c)).card = 2 * s ^ 2)
    (hi0_ex : ∃ i, ∀ c, H i c = false) (hc0_ex : ∃ c, ∀ i, H i c = false)
    (e : Fin (2 * s ^ 2)) (owner : Fin (2 * s ^ 2) → Fin 2)
    (pol : Fin (2 * s ^ 2) → Bool) (row : Fin 2 → Fin (2 * s ^ 2) → Bool)
    (hfit : 2 * ((Finset.univ.erase e).sum (fun c =>
      (Finset.univ.filter (fun i : Fin (2 * s ^ 2) => Bool.xor (row (owner c) i) (pol c) = H i c)).card)) =
      (2 * s ^ 2 - 1) * (2 * s ^ 2 + 2 * s)) :
    ∀ u v : Bool, ∃ i, row 0 i = u ∧ row 1 i = v := by
  let N := 2 * s ^ 2
  have hN_pos : 0 < N := by dsimp only [N]; nlinarith
  rcases hi0_ex with ⟨i0, hi0⟩
  rcases hc0_ex with ⟨c0, hc0⟩
  let kept : Finset (Fin N) := Finset.univ.erase e
  let K0 : Finset (Fin N) := kept.filter (fun c => owner c = 0)
  let K1 : Finset (Fin N) := kept.filter (fun c => owner c = 1)
  let ip : Fin 2 → Fin N → Int := fun a c => ∑ i : Fin N, bSign (row a i) * bSign (H i c)
  let eps : Fin N → Int := fun c => bSign (pol c)
  have hK_disj : Disjoint K0 K1 := by
    rw [Finset.disjoint_left]; intro c h0 h1
    rw [Finset.mem_filter] at h0 h1; exact absurd (h0.2.symm.trans h1.2) (by decide)
  have hK_union : K0 ∪ K1 = kept := by
    ext c; simp only [K0, K1, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; have ho : owner c = 0 ∨ owner c = 1 := by omega
      rcases ho with ho | ho <;> simp [h, ho]
  have hkept_card : kept.card = N - 1 := by simp [kept, Finset.card_erase_of_mem]
  have hm_sum : K0.card + K1.card = N - 1 := by
    rw [← Finset.card_union_of_disjoint hK_disj, hK_union, hkept_card]
  have hsum_all_split : ∀ g : Fin N → Int,
      (∑ c : Fin N, g c) = (∑ c ∈ K0, g c) + (∑ c ∈ K1, g c) + g e := by
    intro g
    have h1 : (∑ c : Fin N, g c) = g e + ∑ c ∈ kept, g c :=
      (Finset.add_sum_erase Finset.univ g (Finset.mem_univ e)).symm
    rw [h1, ← hK_union, Finset.sum_union hK_disj]; ring
  let Q0 : Int := ∑ c ∈ K0, (eps c * ip 0 c - 2 * (s : Int)) ^ 2
  let Q1 : Int := ∑ c ∈ K1, (eps c * ip 1 c - 2 * (s : Int)) ^ 2
  let B1 : Int := ∑ c ∈ K1, (ip 0 c) ^ 2
  let B0 : Int := ∑ c ∈ K0, (ip 1 c) ^ 2
  let u : Int := ip 0 e
  let v : Int := ip 1 e
  let D0 : Int := ∑ c ∈ K0, (eps c * ip 0 c - 2 * (s : Int))
  let D1 : Int := ∑ c ∈ K1, (eps c * ip 1 c - 2 * (s : Int))
  have hQ0_nn : 0 ≤ Q0 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hQ1_nn : 0 ≤ Q1 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB0_nn : 0 ≤ B0 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB1_nn : 0 ≤ B1 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rcases hadamard_fit_master hs hs_even H hcol hrow ⟨i0, hi0⟩ ⟨c0, hc0⟩ e owner pol row hfit with
    ⟨hP0, hP1, hD_sum, hEq1, hEq2, hMaster, hip_mod4⟩
  change (∑ c : Fin N, (ip 0 c) ^ 2) = (N : Int) ^ 2 at hP0
  change (∑ c : Fin N, (ip 1 c) ^ 2) = (N : Int) ^ 2 at hP1
  change D0 + D1 = 0 at hD_sum
  change Q0 + 4 * (s : Int) * D0 + 2 * (N : Int) * (K0.card : Int) + B1 + u ^ 2 = (N : Int) ^ 2 at hEq1
  change Q1 + 4 * (s : Int) * D1 + 2 * (N : Int) * (K1.card : Int) + B0 + v ^ 2 = (N : Int) ^ 2 at hEq2
  change Q0 + Q1 + B0 + B1 + u ^ 2 + v ^ 2 = 2 * (N : Int) at hMaster
  change ∀ (a : Fin 2) (c : Fin N), ip a c % 4 = 0 at hip_mod4
  -- =====================================================================
  -- PART 1: Every (u0, v0) : Bool x Bool appears in (row 0 i, row 1 i)
  -- =====================================================================
  have hPart1 : ∀ u0 v0 : Bool, ∃ i, row 0 i = u0 ∧ row 1 i = v0 := by
    intro u0 v0
    by_contra hmiss
    push Not at hmiss
    let α : Int := bSign u0
    let β : Int := bSign v0
    let R : Int := ∑ i : Fin N, bSign (row 0 i) * bSign (row 1 i)
    have hα_pm : α = 1 ∨ α = -1 := by dsimp only [α, bSign]; cases u0 <;> omega
    have hβ_pm : β = 1 ∨ β = -1 := by dsimp only [β, bSign]; cases v0 <;> omega
    have hmiss_eq : (N : Int) + α * ip 0 c0 + β * ip 1 c0 + α * β * R = 0 := by
      have hzero : ∀ i : Fin N, (1 + α * bSign (row 0 i)) * (1 + β * bSign (row 1 i)) = 0 := by
        intro i
        have hne := hmiss i
        dsimp only [α, β, bSign]
        cases hu : row 0 i <;> cases hv : row 1 i <;> cases u0 <;> cases v0
        all_goals first | (exfalso; exact hne hu hv) | decide
      have hsum0 : (∑ i : Fin N, (1 + α * bSign (row 0 i)) * (1 + β * bSign (row 1 i))) = 0 :=
        Finset.sum_eq_zero (fun i _ => hzero i)
      have hexp : ∀ i : Fin N, (1 + α * bSign (row 0 i)) * (1 + β * bSign (row 1 i)) =
          1 + α * (bSign (row 0 i) * bSign (H i c0)) + β * (bSign (row 1 i) * bSign (H i c0)) +
          α * β * (bSign (row 0 i) * bSign (row 1 i)) := by
        intro i; rw [hc0 i]; have hb : bSign false = 1 := rfl; rw [hb]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
               Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum0
      exact hsum0
    have hR_parseval : (N : Int) * R = (∑ c ∈ K0, ip 0 c * ip 1 c) + (∑ c ∈ K1, ip 0 c * ip 1 c) + u * v := by
      have h := hadamard_parseval H hrow (fun i => bSign (row 0 i)) (fun i => bSign (row 1 i))
      rw [hsum_all_split (fun c => ip 0 c * ip 1 c)] at h
      exact h.symm
    have hN8 : (N : Int) = 8 := by dsimp only [N]; rw [hs2]; norm_num
    have h2s4 : 2 * (s : Int) = 4 := by omega
    have hM16 : Q0 + Q1 + B0 + B1 + u ^ 2 + v ^ 2 = 16 := by linarith
    have hdiv16_sq : ∀ x : Int, x % 4 = 0 → x ^ 2 % 16 = 0 := by
      intro x hx; have : x = 4 * (x / 4) := by omega
      rw [this]; ring_nf; omega
    have hQ0_16 : Q0 % 16 = 0 := by
      have hdvd : (16 : Int) ∣ Q0 := Finset.dvd_sum (fun c _ => by
        have hc := hip_mod4 0 c
        have heps1 : eps c = 1 ∨ eps c = -1 := by dsimp only [eps, bSign]; cases pol c <;> omega
        have hm4 : (eps c * ip 0 c - 2 * (s : Int)) % 4 = 0 := by rcases heps1 with h1 | h1 <;> rw [h1] <;> omega
        exact Int.dvd_of_emod_eq_zero (hdiv16_sq _ hm4))
      exact Int.emod_eq_zero_of_dvd hdvd
    have hQ1_16 : Q1 % 16 = 0 := by
      have hdvd : (16 : Int) ∣ Q1 := Finset.dvd_sum (fun c _ => by
        have hc := hip_mod4 1 c
        have heps1 : eps c = 1 ∨ eps c = -1 := by dsimp only [eps, bSign]; cases pol c <;> omega
        have hm4 : (eps c * ip 1 c - 2 * (s : Int)) % 4 = 0 := by rcases heps1 with h1 | h1 <;> rw [h1] <;> omega
        exact Int.dvd_of_emod_eq_zero (hdiv16_sq _ hm4))
      exact Int.emod_eq_zero_of_dvd hdvd
    have hB0_16 : B0 % 16 = 0 := Int.emod_eq_zero_of_dvd
      (Finset.dvd_sum (fun c _ => Int.dvd_of_emod_eq_zero (hdiv16_sq _ (hip_mod4 1 c))))
    have hB1_16 : B1 % 16 = 0 := Int.emod_eq_zero_of_dvd
      (Finset.dvd_sum (fun c _ => Int.dvd_of_emod_eq_zero (hdiv16_sq _ (hip_mod4 0 c))))
    have hu_16 : u ^ 2 % 16 = 0 := hdiv16_sq u (hip_mod4 0 e)
    have hv_16 : v ^ 2 % 16 = 0 := hdiv16_sq v (hip_mod4 1 e)
    have hu_nn : 0 ≤ u ^ 2 := sq_nonneg u
    have hv_nn : 0 ≤ v ^ 2 := sq_nonneg v
    -- Helper: if sum of nonnegative squares = 0, every element is 0
    have hsum_sq_zero : ∀ (S : Finset (Fin N)) (g : Fin N → Int),
        (∑ c ∈ S, (g c) ^ 2) = 0 → ∀ c ∈ S, g c = 0 := by
      intro S g h0 c hc
      have hle : (g c) ^ 2 ≤ ∑ k ∈ S, (g k) ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) hc
      have hsq0 : (g c) ^ 2 = 0 := le_antisymm (h0 ▸ hle) (sq_nonneg (g c))
      exact sq_eq_zero_iff.mp hsq0
    have hR_cases : R = 0 ∨ R = 2 ∨ R = -2 := s2_R_cases hs hs2 hs_even H hcol hrow ⟨i0, hi0⟩ ⟨c0, hc0⟩ e owner pol row hfit
    rcases hR_cases with hR0 | hR2 | hR2
    · -- R = 0, so N + α * ip 0 c0 + β * ip 1 c0 = 0 => |ip 0 c0| + |ip 1 c0| >= 8!
      have hsum8 : |ip 0 c0| + |ip 1 c0| ≥ 8 := by
        rw [hR0, mul_zero, add_zero, hN8] at hmiss_eq
        rcases hα_pm with h1 | h1 <;> rcases hβ_pm with h2 | h2 <;> rw [h1, h2] at hmiss_eq <;>
          linarith [le_abs_self (ip 0 c0), neg_le_abs (ip 0 c0), le_abs_self (ip 1 c0), neg_le_abs (ip 1 c0)]
      -- Check whether |ip 0 c0| = 8 or |ip 1 c0| = 8 is possible!
      have hN64 : (N : Int) ^ 2 = 64 := by rw [hN8]; norm_num
      have hno8 : ∀ a : Fin 2, |ip a c0| < 8 := s2_ip_c0_lt_8 hs hs2 hs_even H hcol hrow ⟨i0, hi0⟩ c0 hc0 e owner pol row hfit
      -- Since |ip 0 c0| < 8, |ip 1 c0| < 8, and both are multiples of 4, both <= 4, so |ip 0 c0| = 4 and |ip 1 c0| = 4!
      have h0_le4 : |ip 0 c0| ≤ 4 := by
        have hm := hip_mod4 0 c0; have hlt := hno8 0
        rw [abs_lt] at hlt; rw [abs_le]; constructor <;> omega
      have h1_le4 : |ip 1 c0| ≤ 4 := by
        have hm := hip_mod4 1 c0; have hlt := hno8 1
        rw [abs_lt] at hlt; rw [abs_le]; constructor <;> omega
      have h0_eq4 : (ip 0 c0) ^ 2 = 16 := by
        have h4 : |ip 0 c0| = 4 := by linarith
        have hsq' := sq_abs (ip 0 c0)
        nlinarith only [h4, hsq']
      have h1_eq4 : (ip 1 c0) ^ 2 = 16 := by
        have h4 : |ip 1 c0| = 4 := by linarith
        have hsq' := sq_abs (ip 1 c0)
        nlinarith only [h4, hsq']
      -- Then c0 contributes 16 to EITHER u^2+v^2 (so u^2+v^2 = 32 > 16!), OR B0 (so B0 = 16 -> R = +-2!), OR B1 (so B1 = 16 -> R = +-2!)
      by_cases hce : c0 = e
      · subst hce; change u ^ 2 = 16 at h0_eq4; change v ^ 2 = 16 at h1_eq4; linarith
      · have hc0_kept : c0 ∈ kept := Finset.mem_erase.mpr ⟨hce, Finset.mem_univ c0⟩
        rw [← hK_union, Finset.mem_union] at hc0_kept
        rcases hc0_kept with hc0K0 | hc0K1
        · have hB0_ge : 16 ≤ B0 := by
            have := Finset.single_le_sum (f := fun c => (ip 1 c) ^ 2) (fun _ _ => sq_nonneg _) hc0K0
            linarith
          -- So B0 = 16, meaning Q0 = Q1 = B1 = u = v = 0, so ip 0 c0 * ip 1 c0 = +-16 and all other K0 terms are 0 -> 8*R = +-16, contradicting R = 0!
          have hB0_16' : B0 = 16 := by omega
          have hB1_0 : B1 = 0 := by omega
          have hu_0 : u = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg u, sq_nonneg v])
          have hv_0 : v = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg u, sq_nonneg v])
          have hrest0 : ∀ c ∈ K0.erase c0, ip 1 c = 0 := by
            have hsp := Finset.add_sum_erase K0 (fun c => (ip 1 c) ^ 2) hc0K0
            change (ip 1 c0) ^ 2 + ∑ c ∈ K0.erase c0, (ip 1 c) ^ 2 = B0 at hsp
            exact hsum_sq_zero _ _ (by linarith)
          have hsum0 : (∑ c ∈ K0, ip 0 c * ip 1 c) = ip 0 c0 * ip 1 c0 := by
            rw [← Finset.add_sum_erase _ _ hc0K0]
            have hz : (∑ c ∈ K0.erase c0, ip 0 c * ip 1 c) = 0 :=
              Finset.sum_eq_zero (fun c hc => by rw [hrest0 c hc, mul_zero])
            rw [hz, add_zero]
          have hsum1 : (∑ c ∈ K1, ip 0 c * ip 1 c) = 0 :=
            Finset.sum_eq_zero (fun c hc => by rw [hsum_sq_zero K1 (ip 0) hB1_0 c hc, zero_mul])
          rw [hsum0, hsum1, hu_0, hv_0, hR0] at hR_parseval
          have h0mul : ip 0 c0 * ip 1 c0 = 0 := by linarith
          have hsq : (ip 0 c0 * ip 1 c0) ^ 2 = 256 := by rw [mul_pow, h0_eq4, h1_eq4]; norm_num
          rw [h0mul] at hsq; norm_num at hsq
        · have hB1_ge : 16 ≤ B1 := by
            have := Finset.single_le_sum (f := fun c => (ip 0 c) ^ 2) (fun _ _ => sq_nonneg _) hc0K1
            linarith
          have hB1_16' : B1 = 16 := by omega
          have hB0_0 : B0 = 0 := by omega
          have hu_0 : u = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg u, sq_nonneg v])
          have hv_0 : v = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg u, sq_nonneg v])
          have hrest0 : ∀ c ∈ K1.erase c0, ip 0 c = 0 := by
            have hsp := Finset.add_sum_erase K1 (fun c => (ip 0 c) ^ 2) hc0K1
            change (ip 0 c0) ^ 2 + ∑ c ∈ K1.erase c0, (ip 0 c) ^ 2 = B1 at hsp
            exact hsum_sq_zero _ _ (by linarith)
          have hsum1 : (∑ c ∈ K1, ip 0 c * ip 1 c) = ip 0 c0 * ip 1 c0 := by
            rw [← Finset.add_sum_erase _ _ hc0K1]
            have hz : (∑ c ∈ K1.erase c0, ip 0 c * ip 1 c) = 0 :=
              Finset.sum_eq_zero (fun c hc => by rw [hrest0 c hc, zero_mul])
            rw [hz, add_zero]
          have hsum0 : (∑ c ∈ K0, ip 0 c * ip 1 c) = 0 :=
            Finset.sum_eq_zero (fun c hc => by rw [hsum_sq_zero K0 (ip 1) hB0_0 c hc, mul_zero])
          rw [hsum0, hsum1, hu_0, hv_0, hR0] at hR_parseval
          have h0mul : ip 0 c0 * ip 1 c0 = 0 := by linarith
          have hsq : (ip 0 c0 * ip 1 c0) ^ 2 = 256 := by rw [mul_pow, h0_eq4, h1_eq4]; norm_num
          rw [h0mul] at hsq; norm_num at hsq
    · -- R = 2: mod 4 contradiction with hmiss_eq!
      have hm0 := hip_mod4 0 c0; have hm1 := hip_mod4 1 c0
      rcases hα_pm with h1 | h1 <;> rcases hβ_pm with h2 | h2 <;> rw [h1, h2, hR2, hN8] at hmiss_eq <;> omega
    · -- R = -2: mod 4 contradiction with hmiss_eq!
      have hm0 := hip_mod4 0 c0; have hm1 := hip_mod4 1 c0
      rcases hα_pm with h1 | h1 <;> rcases hβ_pm with h2 | h2 <;> rw [h1, h2, hR2, hN8] at hmiss_eq <;> omega
  exact hPart1

private lemma part1_surj_s4 {s : Nat} (hs : 2 ≤ s) (hs2 : s ≠ 2) (hs_even : s % 2 = 0)
    (H : Fin (2 * s ^ 2) → Fin (2 * s ^ 2) → Bool)
    (hcol : ∀ c k, c ≠ k → 2 * (Finset.univ.filter (fun i : Fin (2 * s ^ 2) => H i c ≠ H i k)).card = 2 * s ^ 2)
    (hrow : ∀ i j, i ≠ j → 2 * (Finset.univ.filter (fun c : Fin (2 * s ^ 2) => H i c ≠ H j c)).card = 2 * s ^ 2)
    (hi0_ex : ∃ i, ∀ c, H i c = false) (hc0_ex : ∃ c, ∀ i, H i c = false)
    (e : Fin (2 * s ^ 2)) (owner : Fin (2 * s ^ 2) → Fin 2)
    (pol : Fin (2 * s ^ 2) → Bool) (row : Fin 2 → Fin (2 * s ^ 2) → Bool)
    (hfit : 2 * ((Finset.univ.erase e).sum (fun c =>
      (Finset.univ.filter (fun i : Fin (2 * s ^ 2) => Bool.xor (row (owner c) i) (pol c) = H i c)).card)) =
      (2 * s ^ 2 - 1) * (2 * s ^ 2 + 2 * s)) :
    ∀ u v : Bool, ∃ i, row 0 i = u ∧ row 1 i = v := by
  let N := 2 * s ^ 2
  have hN_pos : 0 < N := by dsimp only [N]; nlinarith
  rcases hi0_ex with ⟨i0, hi0⟩
  rcases hc0_ex with ⟨c0, hc0⟩
  let kept : Finset (Fin N) := Finset.univ.erase e
  let K0 : Finset (Fin N) := kept.filter (fun c => owner c = 0)
  let K1 : Finset (Fin N) := kept.filter (fun c => owner c = 1)
  let ip : Fin 2 → Fin N → Int := fun a c => ∑ i : Fin N, bSign (row a i) * bSign (H i c)
  let eps : Fin N → Int := fun c => bSign (pol c)
  have hK_disj : Disjoint K0 K1 := by
    rw [Finset.disjoint_left]; intro c h0 h1
    rw [Finset.mem_filter] at h0 h1; exact absurd (h0.2.symm.trans h1.2) (by decide)
  have hK_union : K0 ∪ K1 = kept := by
    ext c; simp only [K0, K1, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; have ho : owner c = 0 ∨ owner c = 1 := by omega
      rcases ho with ho | ho <;> simp [h, ho]
  have hkept_card : kept.card = N - 1 := by simp [kept, Finset.card_erase_of_mem]
  have hm_sum : K0.card + K1.card = N - 1 := by
    rw [← Finset.card_union_of_disjoint hK_disj, hK_union, hkept_card]
  have hsum_all_split : ∀ g : Fin N → Int,
      (∑ c : Fin N, g c) = (∑ c ∈ K0, g c) + (∑ c ∈ K1, g c) + g e := by
    intro g
    have h1 : (∑ c : Fin N, g c) = g e + ∑ c ∈ kept, g c :=
      (Finset.add_sum_erase Finset.univ g (Finset.mem_univ e)).symm
    rw [h1, ← hK_union, Finset.sum_union hK_disj]; ring
  let Q0 : Int := ∑ c ∈ K0, (eps c * ip 0 c - 2 * (s : Int)) ^ 2
  let Q1 : Int := ∑ c ∈ K1, (eps c * ip 1 c - 2 * (s : Int)) ^ 2
  let B1 : Int := ∑ c ∈ K1, (ip 0 c) ^ 2
  let B0 : Int := ∑ c ∈ K0, (ip 1 c) ^ 2
  let u : Int := ip 0 e
  let v : Int := ip 1 e
  let D0 : Int := ∑ c ∈ K0, (eps c * ip 0 c - 2 * (s : Int))
  let D1 : Int := ∑ c ∈ K1, (eps c * ip 1 c - 2 * (s : Int))
  have hQ0_nn : 0 ≤ Q0 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hQ1_nn : 0 ≤ Q1 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB0_nn : 0 ≤ B0 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB1_nn : 0 ≤ B1 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rcases hadamard_fit_master hs hs_even H hcol hrow ⟨i0, hi0⟩ ⟨c0, hc0⟩ e owner pol row hfit with
    ⟨hP0, hP1, hD_sum, hEq1, hEq2, hMaster, hip_mod4⟩
  change (∑ c : Fin N, (ip 0 c) ^ 2) = (N : Int) ^ 2 at hP0
  change (∑ c : Fin N, (ip 1 c) ^ 2) = (N : Int) ^ 2 at hP1
  change D0 + D1 = 0 at hD_sum
  change Q0 + 4 * (s : Int) * D0 + 2 * (N : Int) * (K0.card : Int) + B1 + u ^ 2 = (N : Int) ^ 2 at hEq1
  change Q1 + 4 * (s : Int) * D1 + 2 * (N : Int) * (K1.card : Int) + B0 + v ^ 2 = (N : Int) ^ 2 at hEq2
  change Q0 + Q1 + B0 + B1 + u ^ 2 + v ^ 2 = 2 * (N : Int) at hMaster
  change ∀ (a : Fin 2) (c : Fin N), ip a c % 4 = 0 at hip_mod4
  -- =====================================================================
  -- PART 1: Every (u0, v0) : Bool x Bool appears in (row 0 i, row 1 i)
  -- =====================================================================
  have hPart1 : ∀ u0 v0 : Bool, ∃ i, row 0 i = u0 ∧ row 1 i = v0 := by
    intro u0 v0
    by_contra hmiss
    push Not at hmiss
    let α : Int := bSign u0
    let β : Int := bSign v0
    let R : Int := ∑ i : Fin N, bSign (row 0 i) * bSign (row 1 i)
    have hα_pm : α = 1 ∨ α = -1 := by dsimp only [α, bSign]; cases u0 <;> omega
    have hβ_pm : β = 1 ∨ β = -1 := by dsimp only [β, bSign]; cases v0 <;> omega
    have hmiss_eq : (N : Int) + α * ip 0 c0 + β * ip 1 c0 + α * β * R = 0 := by
      have hzero : ∀ i : Fin N, (1 + α * bSign (row 0 i)) * (1 + β * bSign (row 1 i)) = 0 := by
        intro i
        have hne := hmiss i
        dsimp only [α, β, bSign]
        cases hu : row 0 i <;> cases hv : row 1 i <;> cases u0 <;> cases v0
        all_goals first | (exfalso; exact hne hu hv) | decide
      have hsum0 : (∑ i : Fin N, (1 + α * bSign (row 0 i)) * (1 + β * bSign (row 1 i))) = 0 :=
        Finset.sum_eq_zero (fun i _ => hzero i)
      have hexp : ∀ i : Fin N, (1 + α * bSign (row 0 i)) * (1 + β * bSign (row 1 i)) =
          1 + α * (bSign (row 0 i) * bSign (H i c0)) + β * (bSign (row 1 i) * bSign (H i c0)) +
          α * β * (bSign (row 0 i) * bSign (row 1 i)) := by
        intro i; rw [hc0 i]; have hb : bSign false = 1 := rfl; rw [hb]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
               Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum0
      exact hsum0
    have hR_parseval : (N : Int) * R = (∑ c ∈ K0, ip 0 c * ip 1 c) + (∑ c ∈ K1, ip 0 c * ip 1 c) + u * v := by
      have h := hadamard_parseval H hrow (fun i => bSign (row 0 i)) (fun i => bSign (row 1 i))
      rw [hsum_all_split (fun c => ip 0 c * ip 1 c)] at h
      exact h.symm
    have hs4 : 4 ≤ s := by omega
    have hR_cs : ((N : Int) * R - u * v) ^ 2 ≤ 2 * (N : Int) ^ 2 * (B0 + B1) := by
      have hrew : (N : Int) * R - u * v =
          ∑ c ∈ kept, (if owner c = 0 then ip 0 c else ip 1 c) * (if owner c = 0 then ip 1 c else ip 0 c) := by
        rw [← hK_union, Finset.sum_union hK_disj]
        have h0 : (∑ c ∈ K0, (if owner c = 0 then ip 0 c else ip 1 c) * (if owner c = 0 then ip 1 c else ip 0 c)) =
            ∑ c ∈ K0, ip 0 c * ip 1 c :=
          Finset.sum_congr rfl (fun c hc => by simp [(Finset.mem_filter.mp hc).2])
        have h1 : (∑ c ∈ K1, (if owner c = 0 then ip 0 c else ip 1 c) * (if owner c = 0 then ip 1 c else ip 0 c)) =
            ∑ c ∈ K1, ip 0 c * ip 1 c :=
          Finset.sum_congr rfl (fun c hc => by
            have : owner c ≠ 0 := by rw [(Finset.mem_filter.mp hc).2]; decide
            simp [this, mul_comm])
        rw [h0, h1]; linarith
      rw [hrew]
      have hcs := cauchy_schwarz_int kept (fun c => if owner c = 0 then ip 0 c else ip 1 c)
        (fun c => if owner c = 0 then ip 1 c else ip 0 c)
      have hA : (∑ c ∈ kept, (if owner c = 0 then ip 0 c else ip 1 c) ^ 2) ≤ 2 * (N : Int) ^ 2 := by
        rw [← hK_union, Finset.sum_union hK_disj]
        have h0 : (∑ c ∈ K0, (if owner c = 0 then ip 0 c else ip 1 c) ^ 2) = ∑ c ∈ K0, (ip 0 c) ^ 2 :=
          Finset.sum_congr rfl (fun c hc => by simp [(Finset.mem_filter.mp hc).2])
        have h1 : (∑ c ∈ K1, (if owner c = 0 then ip 0 c else ip 1 c) ^ 2) = ∑ c ∈ K1, (ip 1 c) ^ 2 :=
          Finset.sum_congr rfl (fun c hc => by
            have : owner c ≠ 0 := by rw [(Finset.mem_filter.mp hc).2]; decide
            simp [this])
        rw [h0, h1]
        have hle0 : (∑ c ∈ K0, (ip 0 c) ^ 2) ≤ (N : Int) ^ 2 := by
          have hsp := hsum_all_split (fun c => (ip 0 c) ^ 2); rw [hP0] at hsp; change (N : Int) ^ 2 = (∑ c ∈ K0, (ip 0 c) ^ 2) + B1 + u ^ 2 at hsp; linarith [hsp, hB1_nn, sq_nonneg u]
        have hle1 : (∑ c ∈ K1, (ip 1 c) ^ 2) ≤ (N : Int) ^ 2 := by
          have hsp := hsum_all_split (fun c => (ip 1 c) ^ 2); rw [hP1] at hsp; change (N : Int) ^ 2 = B0 + (∑ c ∈ K1, (ip 1 c) ^ 2) + v ^ 2 at hsp; linarith [hsp, hB0_nn, sq_nonneg v]
        linarith
      have hB : (∑ c ∈ kept, (if owner c = 0 then ip 1 c else ip 0 c) ^ 2) = B0 + B1 := by
        rw [← hK_union, Finset.sum_union hK_disj]
        have h0 : (∑ c ∈ K0, (if owner c = 0 then ip 1 c else ip 0 c) ^ 2) = B0 :=
          Finset.sum_congr rfl (fun c hc => by simp [(Finset.mem_filter.mp hc).2])
        have h1 : (∑ c ∈ K1, (if owner c = 0 then ip 1 c else ip 0 c) ^ 2) = B1 :=
          Finset.sum_congr rfl (fun c hc => by
            have : owner c ≠ 0 := by rw [(Finset.mem_filter.mp hc).2]; decide
            simp [this])
        rw [h0, h1]
      rw [hB] at hcs
      have hBnn : 0 ≤ B0 + B1 := by linarith
      nlinarith only [hcs, hA, hBnn]
    have huv_le : |u * v| ≤ (N : Int) := by
      have : u ^ 2 + v ^ 2 ≤ 2 * (N : Int) := by linarith
      have h1 : 2 * (u * v) ≤ u ^ 2 + v ^ 2 := by nlinarith only [sq_nonneg (u - v)]
      have h2 : -(u ^ 2 + v ^ 2) ≤ 2 * (u * v) := by nlinarith only [sq_nonneg (u + v)]
      rw [abs_le]; constructor <;> linarith
    have htri : (N : Int) * (N : Int) ≤ (N : Int) * |ip 0 c0| + (N : Int) * |ip 1 c0| + |(N : Int) * R - u * v| + |u * v| := by
      have h1 : (N : Int) ≤ |ip 0 c0| + |ip 1 c0| + |R| := by
        rcases hα_pm with ha | ha <;> rcases hβ_pm with hb | hb <;> rw [ha, hb] at hmiss_eq <;> linarith [le_abs_self (ip 0 c0), neg_le_abs (ip 0 c0), le_abs_self (ip 1 c0), neg_le_abs (ip 1 c0), le_abs_self R, neg_le_abs R]
      have h2 : (N : Int) * |R| = |(N : Int) * R| := by
        rw [abs_mul, abs_of_pos (by omega : (0 : Int) < (N : Int))]
      have h3 : |(N : Int) * R| ≤ |(N : Int) * R - u * v| + |u * v| := by
        have := abs_add_le ((N : Int) * R - u * v) (u * v)
        rwa [sub_add_cancel] at this
      have hN_nn : (0 : Int) ≤ (N : Int) := by omega
      nlinarith only [h1, h2, h3, hN_nn]
    have hN_eq : (N : Int) = 2 * (s : Int) ^ 2 := by dsimp only [N]; push_cast; ring
    have hsZ : (4 : Int) ≤ (s : Int) := by omega
    have hN_posZ : (0 : Int) < (N : Int) := by omega
    have hN2_pos : (0 : Int) < (N : Int) ^ 2 := sq_pos_of_pos hN_posZ
    have hcontra_core : ∀ a b Q : Int, 0 ≤ Q → a ^ 2 ≤ Q → b ^ 2 ≤ B0 + B1 → Q + B0 + B1 ≤ 2 * (N : Int) →
        (N : Int) * (2 * (s : Int) ^ 2 - 2 * (s : Int) - 1) ≤ (N : Int) * |a| + (N : Int) * |b| + |(N : Int) * R - u * v| →
        False := by
      intro a b Q hQnn ha hb hQB hlow
      let B := B0 + B1
      let X := (N : Int) * |b| + |(N : Int) * R - u * v|
      have hX_sq : X ^ 2 ≤ 6 * (N : Int) ^ 2 * B := by
        have h1 : ((N : Int) * |b|) ^ 2 ≤ (N : Int) ^ 2 * B := by
          have habs := sq_abs b; nlinarith only [hb, habs, hN2_pos]
        have h2 : |(N : Int) * R - u * v| ^ 2 ≤ 2 * (N : Int) ^ 2 * B := by
          rw [sq_abs]; exact hR_cs
        have h3 : 6 * (2 * ((N : Int) * |b|) * |(N : Int) * R - u * v|) ≤
            9 * ((N : Int) * |b|) ^ 2 + 4 * |(N : Int) * R - u * v| ^ 2 := by
          nlinarith only [sq_nonneg (3 * ((N : Int) * |b|) - 2 * |(N : Int) * R - u * v|)]
        dsimp only [X]
        nlinarith only [h1, h2, h3]
      have htot_sq : ((N : Int) * |a| + X) ^ 2 ≤ 7 * (N : Int) ^ 2 * (Q + B) := by
        have h1 : ((N : Int) * |a|) ^ 2 ≤ (N : Int) ^ 2 * Q := by
          have habs := sq_abs a; nlinarith only [ha, habs, hN2_pos]
        have h6 : 6 * ((N : Int) * |a| + X) ^ 2 ≤ 42 * ((N : Int) * |a|) ^ 2 + 7 * X ^ 2 := by
          nlinarith only [sq_nonneg (6 * ((N : Int) * |a|) - X)]
        nlinarith only [h1, h6, hX_sq]
      have hRHS_pos : 0 ≤ (N : Int) * (2 * (s : Int) ^ 2 - 2 * (s : Int) - 1) := by
        have h2 : 0 ≤ 2 * (s : Int) ^ 2 - 2 * (s : Int) - 1 := by nlinarith only [hsZ]
        nlinarith only [h2, hN_posZ]
      have hsq_low : ((N : Int) * (2 * (s : Int) ^ 2 - 2 * (s : Int) - 1)) ^ 2 ≤ ((N : Int) * |a| + X) ^ 2 := by
        have hlow' : (N : Int) * (2 * (s : Int) ^ 2 - 2 * (s : Int) - 1) ≤ (N : Int) * |a| + X := by dsimp only [X]; linarith
        nlinarith only [hlow', hRHS_pos]
      have hpoly : (N : Int) ^ 2 * ((2 * (s : Int) ^ 2 - 2 * (s : Int) - 1) ^ 2 - 28 * (s : Int) ^ 2) ≤ 0 := by
        have h7 : 7 * (N : Int) ^ 2 * (Q + B) ≤ 7 * (N : Int) ^ 2 * (2 * (N : Int)) := by nlinarith only [hQB, hN2_pos]
        have h14 : 7 * (N : Int) ^ 2 * (2 * (N : Int)) = (N : Int) ^ 2 * (28 * (s : Int) ^ 2) := by rw [hN_eq]; ring
        nlinarith only [hsq_low, htot_sq, h7, h14]
      have hs_gap : 0 < (2 * (s : Int) ^ 2 - 2 * (s : Int) - 1) ^ 2 - 28 * (s : Int) ^ 2 := by
        nlinarith only [hsZ, sq_nonneg ((s : Int) - 4), sq_nonneg ((s : Int) ^ 2 - 16)]
      nlinarith only [hpoly, hs_gap, hN2_pos]
    by_cases hce : c0 = e
    · subst hce
      have hle2 : u ^ 2 + v ^ 2 + (B0 + B1) ≤ 2 * (N : Int) := by linarith
      have hX : ((N : Int) * |u| + (N : Int) * |v| + |(N : Int) * R - u * v|) ^ 2 ≤ 4 * (N : Int) ^ 2 * (2 * (N : Int)) := by
        have h1 : ((N : Int) * |u| + (N : Int) * |v|) ^ 2 ≤ 2 * (N : Int) ^ 2 * (u ^ 2 + v ^ 2) := by
          nlinarith only [sq_nonneg ((N : Int) * |u| - (N : Int) * |v|), sq_abs u, sq_abs v]
        have h2 : |(N : Int) * R - u * v| ^ 2 ≤ 2 * (N : Int) ^ 2 * (B0 + B1) := by
          rw [sq_abs]; exact hR_cs
        nlinarith only [h1, h2, hle2, hN2_pos, sq_nonneg (((N : Int) * |u| + (N : Int) * |v|) - |(N : Int) * R - u * v|)]
      have hlow : (N : Int) * (2 * (s : Int) ^ 2 - 1) ≤ (N : Int) * |u| + (N : Int) * |v| + |(N : Int) * R - u * v| := by
        change (N : Int) * (N : Int) ≤ (N : Int) * |u| + (N : Int) * |v| + |(N : Int) * R - u * v| + |u * v| at htri
        have hNN : (N : Int) * (N : Int) - (N : Int) = (N : Int) * (2 * (s : Int) ^ 2 - 1) := by rw [hN_eq]; ring
        linarith
      have hpos_low : 0 ≤ (N : Int) * (2 * (s : Int) ^ 2 - 1) := by
        have h2 : 0 ≤ 2 * (s : Int) ^ 2 - 1 := by nlinarith only [hsZ]
        nlinarith only [h2, hN_posZ]
      have hsq_low : ((N : Int) * (2 * (s : Int) ^ 2 - 1)) ^ 2 ≤ ((N : Int) * |u| + (N : Int) * |v| + |(N : Int) * R - u * v|) ^ 2 := by
        nlinarith only [hlow, hpos_low]
      have hgap : 16 * (s : Int) ^ 2 < (2 * (s : Int) ^ 2 - 1) ^ 2 := by nlinarith only [hsZ, sq_nonneg ((s : Int) - 4)]
      have h8N : 4 * (N : Int) ^ 2 * (2 * (N : Int)) = (N : Int) ^ 2 * (16 * (s : Int) ^ 2) := by rw [hN_eq]; ring
      nlinarith only [hsq_low, hX, hgap, h8N, hN2_pos]
    · have hc0_kept : c0 ∈ kept := Finset.mem_erase.mpr ⟨hce, Finset.mem_univ c0⟩
      rw [← hK_union, Finset.mem_union] at hc0_kept
      rcases hc0_kept with hc0K0 | hc0K1
      · have ha : (eps c0 * ip 0 c0 - 2 * (s : Int)) ^ 2 ≤ Q0 :=
          Finset.single_le_sum (f := fun c => (eps c * ip 0 c - 2 * (s : Int)) ^ 2) (fun _ _ => sq_nonneg _) hc0K0
        have hb : (ip 1 c0) ^ 2 ≤ B0 + B1 := by
          have := Finset.single_le_sum (f := fun c => (ip 1 c) ^ 2) (fun _ _ => sq_nonneg _) hc0K0
          linarith
        have htri_a : |ip 0 c0| ≤ 2 * (s : Int) + |eps c0 * ip 0 c0 - 2 * (s : Int)| := by
          have heps1 : eps c0 = 1 ∨ eps c0 = -1 := by dsimp only [eps, bSign]; cases pol c0 <;> omega
          rcases heps1 with h1 | h1 <;> rw [h1]
          · rw [one_mul]; have h1 := abs_sub_le (ip 0 c0) (2 * (s : Int)) 0; simp only [sub_zero, abs_of_nonneg (by omega : (0 : Int) ≤ 2 * (s : Int))] at h1; linarith
          · have hneg : |-1 * ip 0 c0 - 2 * (s : Int)| = |ip 0 c0 + 2 * (s : Int)| := by
              rw [← abs_neg]; congr 1; ring
            rw [hneg]
            have hle := abs_add_le (ip 0 c0 + 2 * (s : Int)) (-(2 * (s : Int)))
            rw [add_neg_cancel_right, abs_neg, abs_of_nonneg (by omega : (0 : Int) ≤ 2 * (s : Int))] at hle
            linarith
        exact hcontra_core (eps c0 * ip 0 c0 - 2 * (s : Int)) (ip 1 c0) Q0 hQ0_nn ha hb
          (by linarith [hMaster, hQ1_nn, sq_nonneg u, sq_nonneg v])
          (by have hNN : (N : Int) * (N : Int) - (N : Int) - (N : Int) * (2 * (s : Int)) = (N : Int) * (2 * (s : Int) ^ 2 - 2 * (s : Int) - 1) := by rw [hN_eq]; ring
              nlinarith only [htri, huv_le, htri_a, hNN, hN_posZ])
      · have ha : (eps c0 * ip 1 c0 - 2 * (s : Int)) ^ 2 ≤ Q1 :=
          Finset.single_le_sum (f := fun c => (eps c * ip 1 c - 2 * (s : Int)) ^ 2) (fun _ _ => sq_nonneg _) hc0K1
        have hb : (ip 0 c0) ^ 2 ≤ B0 + B1 := by
          have := Finset.single_le_sum (f := fun c => (ip 0 c) ^ 2) (fun _ _ => sq_nonneg _) hc0K1
          linarith
        have htri_a : |ip 1 c0| ≤ 2 * (s : Int) + |eps c0 * ip 1 c0 - 2 * (s : Int)| := by
          have heps1 : eps c0 = 1 ∨ eps c0 = -1 := by dsimp only [eps, bSign]; cases pol c0 <;> omega
          rcases heps1 with h1 | h1 <;> rw [h1]
          · rw [one_mul]; have h1 := abs_sub_le (ip 1 c0) (2 * (s : Int)) 0; simp only [sub_zero, abs_of_nonneg (by omega : (0 : Int) ≤ 2 * (s : Int))] at h1; linarith
          · have hneg : |-1 * ip 1 c0 - 2 * (s : Int)| = |ip 1 c0 + 2 * (s : Int)| := by
              rw [← abs_neg]; congr 1; ring
            rw [hneg]
            have hle := abs_add_le (ip 1 c0 + 2 * (s : Int)) (-(2 * (s : Int)))
            rw [add_neg_cancel_right, abs_neg, abs_of_nonneg (by omega : (0 : Int) ≤ 2 * (s : Int))] at hle
            linarith
        exact hcontra_core (eps c0 * ip 1 c0 - 2 * (s : Int)) (ip 0 c0) Q1 hQ1_nn ha hb
          (by linarith [hMaster, hQ0_nn, sq_nonneg u, sq_nonneg v])
          (by have hNN : (N : Int) * (N : Int) - (N : Int) - (N : Int) * (2 * (s : Int)) = (N : Int) * (2 * (s : Int) ^ 2 - 2 * (s : Int) - 1) := by rw [hN_eq]; ring
              nlinarith only [htri, huv_le, htri_a, hNN, hN_posZ])
  exact hPart1

private lemma part1_surj {s : Nat} (hs : 2 ≤ s) (hs_even : s % 2 = 0)
    (H : Fin (2 * s ^ 2) → Fin (2 * s ^ 2) → Bool)
    (hcol : ∀ c k, c ≠ k → 2 * (Finset.univ.filter (fun i : Fin (2 * s ^ 2) => H i c ≠ H i k)).card = 2 * s ^ 2)
    (hrow : ∀ i j, i ≠ j → 2 * (Finset.univ.filter (fun c : Fin (2 * s ^ 2) => H i c ≠ H j c)).card = 2 * s ^ 2)
    (hi0_ex : ∃ i, ∀ c, H i c = false) (hc0_ex : ∃ c, ∀ i, H i c = false)
    (e : Fin (2 * s ^ 2)) (owner : Fin (2 * s ^ 2) → Fin 2)
    (pol : Fin (2 * s ^ 2) → Bool) (row : Fin 2 → Fin (2 * s ^ 2) → Bool)
    (hfit : 2 * ((Finset.univ.erase e).sum (fun c =>
      (Finset.univ.filter (fun i : Fin (2 * s ^ 2) => Bool.xor (row (owner c) i) (pol c) = H i c)).card)) =
      (2 * s ^ 2 - 1) * (2 * s ^ 2 + 2 * s)) :
    ∀ u v : Bool, ∃ i, row 0 i = u ∧ row 1 i = v := by
  by_cases hs2 : s = 2
  · exact part1_surj_s2 hs hs2 hs_even H hcol hrow hi0_ex hc0_ex e owner pol row hfit
  · exact part1_surj_s4 hs hs2 hs_even H hcol hrow hi0_ex hc0_ex e owner pol row hfit

private lemma part2_asked {s : Nat} (hs : 2 ≤ s) (hs_even : s % 2 = 0)
    (H : Fin (2 * s ^ 2) → Fin (2 * s ^ 2) → Bool)
    (hcol : ∀ c k, c ≠ k → 2 * (Finset.univ.filter (fun i : Fin (2 * s ^ 2) => H i c ≠ H i k)).card = 2 * s ^ 2)
    (hrow : ∀ i j, i ≠ j → 2 * (Finset.univ.filter (fun c : Fin (2 * s ^ 2) => H i c ≠ H j c)).card = 2 * s ^ 2)
    (hi0_ex : ∃ i, ∀ c, H i c = false) (hc0_ex : ∃ c, ∀ i, H i c = false)
    (e : Fin (2 * s ^ 2)) (owner : Fin (2 * s ^ 2) → Fin 2)
    (pol : Fin (2 * s ^ 2) → Bool) (row : Fin 2 → Fin (2 * s ^ 2) → Bool)
    (hfit : 2 * ((Finset.univ.erase e).sum (fun c =>
      (Finset.univ.filter (fun i : Fin (2 * s ^ 2) => Bool.xor (row (owner c) i) (pol c) = H i c)).card)) =
      (2 * s ^ 2 - 1) * (2 * s ^ 2 + 2 * s)) :
    ((Finset.univ.erase e).image (fun c => (owner c, pol c))).card = 4 ∨
      (s = 2 ∧ ((Finset.univ.erase e).image (fun c => (owner c, pol c))).card = 3) := by
  let N := 2 * s ^ 2
  have hN_pos : 0 < N := by dsimp only [N]; nlinarith
  rcases hi0_ex with ⟨i0, hi0⟩
  rcases hc0_ex with ⟨c0, hc0⟩
  let kept : Finset (Fin N) := Finset.univ.erase e
  let K0 : Finset (Fin N) := kept.filter (fun c => owner c = 0)
  let K1 : Finset (Fin N) := kept.filter (fun c => owner c = 1)
  let ip : Fin 2 → Fin N → Int := fun a c => ∑ i : Fin N, bSign (row a i) * bSign (H i c)
  let eps : Fin N → Int := fun c => bSign (pol c)
  have hK_disj : Disjoint K0 K1 := by
    rw [Finset.disjoint_left]; intro c h0 h1
    rw [Finset.mem_filter] at h0 h1; exact absurd (h0.2.symm.trans h1.2) (by decide)
  have hK_union : K0 ∪ K1 = kept := by
    ext c; simp only [K0, K1, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; have ho : owner c = 0 ∨ owner c = 1 := by omega
      rcases ho with ho | ho <;> simp [h, ho]
  have hkept_card : kept.card = N - 1 := by simp [kept, Finset.card_erase_of_mem]
  have hm_sum : K0.card + K1.card = N - 1 := by
    rw [← Finset.card_union_of_disjoint hK_disj, hK_union, hkept_card]
  have hsum_all_split : ∀ g : Fin N → Int,
      (∑ c : Fin N, g c) = (∑ c ∈ K0, g c) + (∑ c ∈ K1, g c) + g e := by
    intro g
    have h1 : (∑ c : Fin N, g c) = g e + ∑ c ∈ kept, g c :=
      (Finset.add_sum_erase Finset.univ g (Finset.mem_univ e)).symm
    rw [h1, ← hK_union, Finset.sum_union hK_disj]; ring
  let Q0 : Int := ∑ c ∈ K0, (eps c * ip 0 c - 2 * (s : Int)) ^ 2
  let Q1 : Int := ∑ c ∈ K1, (eps c * ip 1 c - 2 * (s : Int)) ^ 2
  let B1 : Int := ∑ c ∈ K1, (ip 0 c) ^ 2
  let B0 : Int := ∑ c ∈ K0, (ip 1 c) ^ 2
  let u : Int := ip 0 e
  let v : Int := ip 1 e
  let D0 : Int := ∑ c ∈ K0, (eps c * ip 0 c - 2 * (s : Int))
  let D1 : Int := ∑ c ∈ K1, (eps c * ip 1 c - 2 * (s : Int))
  have hQ0_nn : 0 ≤ Q0 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hQ1_nn : 0 ≤ Q1 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB0_nn : 0 ≤ B0 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB1_nn : 0 ≤ B1 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rcases hadamard_fit_master hs hs_even H hcol hrow ⟨i0, hi0⟩ ⟨c0, hc0⟩ e owner pol row hfit with
    ⟨hP0, hP1, hD_sum, hEq1, hEq2, hMaster, hip_mod4⟩
  change (∑ c : Fin N, (ip 0 c) ^ 2) = (N : Int) ^ 2 at hP0
  change (∑ c : Fin N, (ip 1 c) ^ 2) = (N : Int) ^ 2 at hP1
  change D0 + D1 = 0 at hD_sum
  change Q0 + 4 * (s : Int) * D0 + 2 * (N : Int) * (K0.card : Int) + B1 + u ^ 2 = (N : Int) ^ 2 at hEq1
  change Q1 + 4 * (s : Int) * D1 + 2 * (N : Int) * (K1.card : Int) + B0 + v ^ 2 = (N : Int) ^ 2 at hEq2
  change Q0 + Q1 + B0 + B1 + u ^ 2 + v ^ 2 = 2 * (N : Int) at hMaster
  change ∀ (a : Fin 2) (c : Fin N), ip a c % 4 = 0 at hip_mod4
  -- =====================================================================
  -- PART 2: asked.card = 4 ∨ (s = 2 ∧ asked.card = 3)
  -- =====================================================================
  have hPart2 :
      (kept.image (fun c => (owner c, pol c))).card = 4 ∨
      (s = 2 ∧ (kept.image (fun c => (owner c, pol c))).card = 3) := by
    let asked := kept.image (fun c => (owner c, pol c))
    have hcard_le4 : asked.card ≤ 4 := by
      have : asked ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.card_le_card this
      simpa using this
    -- Helper: if constant polarity on K_a, get upper bound on 2*s*m_a + D_a!
    have hconst_pol_0 : (∃ p0 : Bool, ∀ c ∈ K0, pol c = p0) →
        ∃ W1 : Int, W1 ^ 2 ≤ ((K1.card + 1 : Nat) : Int) * (B1 + u ^ 2) ∧
          2 * (s : Int) * (K0.card : Int) + D0 ≤ (N : Int) + |W1| := by
      rintro ⟨p0, hp0⟩
      have hcol_sum := hadamard_col_sum H hrow i0 hi0 (fun i => bSign (row 0 i))
      rw [hsum_all_split (ip 0)] at hcol_sum
      let W1 : Int := (∑ c ∈ K1, ip 0 c) + u
      have hW1_sq : W1 ^ 2 ≤ ((K1.card + 1 : Nat) : Int) * (B1 + u ^ 2) := by
        have he_not : e ∉ K1 := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
        have hcs := sq_sum_le_card_mul_sum_sq (insert e K1) (ip 0)
        rw [Finset.sum_insert he_not, Finset.sum_insert he_not, Finset.card_insert_of_notMem he_not] at hcs
        have h1 : u + ∑ c ∈ K1, ip 0 c = W1 := by dsimp only [W1]; ring
        have h2 : u ^ 2 + ∑ c ∈ K1, (ip 0 c) ^ 2 = B1 + u ^ 2 := by dsimp only [B1, u]; ring
        change (u + ∑ c ∈ K1, ip 0 c) ^ 2 ≤ ((K1.card + 1 : Nat) : Int) * (u ^ 2 + ∑ c ∈ K1, (ip 0 c) ^ 2) at hcs
        rwa [h1, h2] at hcs
      have hS0 : (∑ c ∈ K0, eps c * ip 0 c) = 2 * (s : Int) * (K0.card : Int) + D0 := by
        dsimp only [D0]; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
      have hS0_sign : (∑ c ∈ K0, eps c * ip 0 c) = bSign p0 * (∑ c ∈ K0, ip 0 c) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun c hc => by simp [eps, hp0 c hc])
      have hb0 : bSign p0 = 1 ∨ bSign p0 = -1 := by dsimp only [bSign]; cases p0 <;> omega
      have hri0 : bSign (row 0 i0) = 1 ∨ bSign (row 0 i0) = -1 := by dsimp only [bSign]; cases row 0 i0 <;> omega
      have hW : (∑ c ∈ K0, ip 0 c) + W1 = (N : Int) * bSign (row 0 i0) := by dsimp only [W1]; linarith
      refine ⟨W1, hW1_sq, ?_⟩
      rcases hb0 with h1 | h1 <;> rcases hri0 with h2 | h2 <;>
        rw [h1] at hS0_sign <;> rw [h2] at hW <;> linarith [le_abs_self W1, neg_le_abs W1]
    have hconst_pol_1 : (∃ p1 : Bool, ∀ c ∈ K1, pol c = p1) →
        ∃ W0 : Int, W0 ^ 2 ≤ ((K0.card + 1 : Nat) : Int) * (B0 + v ^ 2) ∧
          2 * (s : Int) * (K1.card : Int) + D1 ≤ (N : Int) + |W0| := by
      rintro ⟨p1, hp1⟩
      have hcol_sum := hadamard_col_sum H hrow i0 hi0 (fun i => bSign (row 1 i))
      rw [hsum_all_split (ip 1)] at hcol_sum
      let W0 : Int := (∑ c ∈ K0, ip 1 c) + v
      have hW0_sq : W0 ^ 2 ≤ ((K0.card + 1 : Nat) : Int) * (B0 + v ^ 2) := by
        have he_not : e ∉ K0 := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
        have hcs := sq_sum_le_card_mul_sum_sq (insert e K0) (ip 1)
        rw [Finset.sum_insert he_not, Finset.sum_insert he_not, Finset.card_insert_of_notMem he_not] at hcs
        have h1 : v + ∑ c ∈ K0, ip 1 c = W0 := by dsimp only [W0]; ring
        have h2 : v ^ 2 + ∑ c ∈ K0, (ip 1 c) ^ 2 = B0 + v ^ 2 := by dsimp only [B0, v]; ring
        change (v + ∑ c ∈ K0, ip 1 c) ^ 2 ≤ ((K0.card + 1 : Nat) : Int) * (v ^ 2 + ∑ c ∈ K0, (ip 1 c) ^ 2) at hcs
        rwa [h1, h2] at hcs
      have hS1 : (∑ c ∈ K1, eps c * ip 1 c) = 2 * (s : Int) * (K1.card : Int) + D1 := by
        dsimp only [D1]; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
      have hS1_sign : (∑ c ∈ K1, eps c * ip 1 c) = bSign p1 * (∑ c ∈ K1, ip 1 c) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun c hc => by simp [eps, hp1 c hc])
      have hb1 : bSign p1 = 1 ∨ bSign p1 = -1 := by dsimp only [bSign]; cases p1 <;> omega
      have hri0 : bSign (row 1 i0) = 1 ∨ bSign (row 1 i0) = -1 := by dsimp only [bSign]; cases row 1 i0 <;> omega
      have hW : (∑ c ∈ K1, ip 1 c) + W0 = (N : Int) * bSign (row 1 i0) := by dsimp only [W0]; linarith
      refine ⟨W0, hW0_sq, ?_⟩
      rcases hb1 with h1 | h1 <;> rcases hri0 with h2 | h2 <;>
        rw [h1] at hS1_sign <;> rw [h2] at hW <;> linarith [le_abs_self W0, neg_le_abs W0]
    -- Also K0 and K1 are both nonempty!
    have hK0_ne : K0.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : K0.card = 0 := by rw [hemp, Finset.card_empty]
      have hQ0_0 : Q0 = 0 := by dsimp only [Q0]; rw [hemp]; simp
      have hD0_0 : D0 = 0 := by dsimp only [D0]; rw [hemp]; simp
      have hN_ge8 : 8 ≤ (N : Int) := by dsimp only [N]; push_cast; nlinarith only [hs]
      have h0Z : (K0.card : Int) = 0 := by omega
      have h4s0 : 4 * (s : Int) * D0 = 0 := by rw [hD0_0, mul_zero]
      have h2N0 : 2 * (N : Int) * (K0.card : Int) = 0 := by rw [h0Z, mul_zero]
      have hN2 : (N : Int) ^ 2 ≥ 8 * (N : Int) := by nlinarith only [hN_ge8]
      linarith [hEq1, hQ0_0, h4s0, h2N0, hMaster, hQ1_nn, hB0_nn, sq_nonneg v, hN2, hN_ge8]
    have hK1_ne : K1.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h1 : K1.card = 0 := by rw [hemp, Finset.card_empty]
      have hQ1_0 : Q1 = 0 := by dsimp only [Q1]; rw [hemp]; simp
      have hD1_0 : D1 = 0 := by dsimp only [D1]; rw [hemp]; simp
      have hN_ge8 : 8 ≤ (N : Int) := by dsimp only [N]; push_cast; nlinarith only [hs]
      have h1Z : (K1.card : Int) = 0 := by omega
      have h4s0 : 4 * (s : Int) * D1 = 0 := by rw [hD1_0, mul_zero]
      have h2N0 : 2 * (N : Int) * (K1.card : Int) = 0 := by rw [h1Z, mul_zero]
      have hN2 : (N : Int) ^ 2 ≥ 8 * (N : Int) := by nlinarith only [hN_ge8]
      linarith [hEq2, hQ1_0, h4s0, h2N0, hMaster, hQ0_nn, hB1_nn, sq_nonneg u, hN2, hN_ge8]
    by_cases h4 : asked.card = 4
    · exact Or.inl h4
    · -- asked.card <= 3!
      have hlt4 : asked.card < 4 := by omega
      have hmiss_pair : ∃ p : Fin 2 × Bool, p ∉ asked := by
        by_contra hall; push Not at hall
        have : asked = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        have : asked.card = 4 := by rw [this]; decide
        omega
      by_cases hs2 : s = 2
      · right; refine ⟨hs2, ?_⟩
        -- Need asked.card = 3, i.e., NOT asked.card <= 2!
        by_contra hne3
        change asked.card ≠ 3 at hne3; have hle2 : asked.card ≤ 2 := by omega
        -- Since K0 and K1 are nonempty, asked has >= 1 element with fst = 0 and >= 1 with fst = 1.
        -- Thus asked.card <= 2 forces EXACTLY 1 element with fst = 0 and EXACTLY 1 with fst = 1!
        rcases hK0_ne with ⟨c0', hc0'⟩
        rcases hK1_ne with ⟨c1', hc1'⟩
        have hm0 : (0, pol c0') ∈ asked := Finset.mem_image.mpr ⟨c0', (Finset.mem_filter.mp hc0').1, by simp [(Finset.mem_filter.mp hc0').2]⟩
        have hm1 : (1, pol c1') ∈ asked := Finset.mem_image.mpr ⟨c1', (Finset.mem_filter.mp hc1').1, by simp [(Finset.mem_filter.mp hc1').2]⟩
        have hpair_ne : ((0 : Fin 2), pol c0') ≠ ((1 : Fin 2), pol c1') := by intro h; have h01 : (0 : Fin 2) = 1 := congrArg Prod.fst h; exact absurd h01 (by decide)
        have hsub2 : ({((0 : Fin 2), pol c0'), ((1 : Fin 2), pol c1')} : Finset (Fin 2 × Bool)) ⊆ asked := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        have heq2 : asked = {((0 : Fin 2), pol c0'), ((1 : Fin 2), pol c1')} :=
          (Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hpair_ne]; omega)).symm
        have hp0 : ∀ c ∈ K0, pol c = pol c0' := by
          intro c hc
          have hmem : (0, pol c) ∈ asked := Finset.mem_image.mpr ⟨c, (Finset.mem_filter.mp hc).1, by simp [(Finset.mem_filter.mp hc).2]⟩
          rw [heq2] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h (by decide)
        have hp1 : ∀ c ∈ K1, pol c = pol c1' := by
          intro c hc
          have hmem : (1, pol c) ∈ asked := Finset.mem_image.mpr ⟨c, (Finset.mem_filter.mp hc).1, by simp [(Finset.mem_filter.mp hc).2]⟩
          rw [heq2] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
          rcases hmem with ⟨h, _⟩ | ⟨_, h⟩
          · exact absurd h (by decide)
          · exact h
        rcases hconst_pol_0 ⟨pol c0', hp0⟩ with ⟨W1, hW1_sq, hS0_le⟩
        rcases hconst_pol_1 ⟨pol c1', hp1⟩ with ⟨W0, hW0_sq, hS1_le⟩
        -- At s = 2 (N = 8): S0 + S1 = 4 * 7 = 28 <= 16 + |W1| + |W0| => |W1| + |W0| >= 12!
        have hN8 : (N : Int) = 8 := by dsimp only [N]; rw [hs2]; norm_num
        have hWsum : 12 ≤ |W1| + |W0| := by
          have hks : (K0.card : Int) + (K1.card : Int) = 7 := by omega
          have hsZ : (s : Int) = 2 := by omega
          have h2s : 2 * (s : Int) * (K0.card : Int) + 2 * (s : Int) * (K1.card : Int) = 28 := by rw [hsZ]; linarith
          linarith
        -- By CS: (|W1| + |W0|)^2 <= (K1.card + 1 + K0.card + 1) * (B1 + u^2 + B0 + v^2) = 9 * (16 - Q0 - Q1) = 144 - 9*(Q0+Q1)!
        -- Wait: |W1|^2 <= (K1.card + 1) * E1 and |W0|^2 <= (K0.card + 1) * E0 with E1 + E0 <= 16!
        let E1 := B1 + u ^ 2
        let E0 := B0 + v ^ 2
        have hE1_nn : 0 ≤ E1 := by dsimp only [E1]; linarith [hB1_nn, sq_nonneg u]
        have hE0_nn : 0 ≤ E0 := by dsimp only [E0]; linarith [hB0_nn, sq_nonneg v]
        have hW1_bd : |W1| ^ 2 ≤ ((K1.card + 1 : Nat) : Int) * E1 := by rw [sq_abs]; exact hW1_sq
        have hW0_bd : |W0| ^ 2 ≤ ((K0.card + 1 : Nat) : Int) * E0 := by rw [sq_abs]; exact hW0_sq
        -- Since E1, E0 are multiples of 16 and E1 + E0 <= 16, AT LEAST ONE of E1, E0 is 0!
        have hdiv16_sq : ∀ x : Int, x % 4 = 0 → x ^ 2 % 16 = 0 := by
          intro x hx
          have hx4 : x = 4 * (x / 4) := by omega
          rw [hx4]
          have h16 : (4 * (x / 4)) ^ 2 = 16 * ((x / 4) ^ 2) := by ring
          rw [h16]; omega
        have hE1_16 : E1 % 16 = 0 := by
          have h1 : B1 % 16 = 0 := Int.emod_eq_zero_of_dvd
            (Finset.dvd_sum (fun c _ => Int.dvd_of_emod_eq_zero (hdiv16_sq _ (hip_mod4 0 c))))
          have h2 : u ^ 2 % 16 = 0 := hdiv16_sq u (hip_mod4 0 e)
          dsimp only [E1]; omega
        have hE0_16 : E0 % 16 = 0 := by
          have h1 : B0 % 16 = 0 := Int.emod_eq_zero_of_dvd
            (Finset.dvd_sum (fun c _ => Int.dvd_of_emod_eq_zero (hdiv16_sq _ (hip_mod4 1 c))))
          have h2 : v ^ 2 % 16 = 0 := hdiv16_sq v (hip_mod4 1 e)
          dsimp only [E0]; omega
        have hE_or : (E1 = 0 ∧ E0 ≤ 16) ∨ (E0 = 0 ∧ E1 ≤ 16) := by omega
        -- If E1 = 0, then |W1| = 0, so |W0| >= 12 -> 144 <= (K0.card + 1) * 16 -> K0.card >= 8, impossible since K0.card <= 7!
        -- Same if E0 = 0!
        have hm0_le7 : (K0.card : Int) ≤ 7 := by omega
        have hm1_le7 : (K1.card : Int) ≤ 7 := by omega
        rcases hE_or with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hW1_0 : |W1| = 0 := sq_eq_zero_iff.mp (by nlinarith only [hW1_bd, h1, sq_nonneg |W1|])
          have hW0_12 : 12 ≤ |W0| := by linarith
          push_cast at hW0_bd
          nlinarith only [hW0_bd, hW0_12, h2, hm0_le7]
        · have hW0_0 : |W0| = 0 := sq_eq_zero_iff.mp (by nlinarith only [hW0_bd, h1, sq_nonneg |W0|])
          have hW1_12 : 12 ≤ |W1| := by linarith
          push_cast at hW1_bd
          nlinarith only [hW1_bd, hW1_12, h2, hm1_le7]
      · -- s >= 4: impossible for ANY pair (a, p) to be missing from asked!
        exfalso
        have hs4 : 4 ≤ s := by omega
        have hN_eq : (N : Int) = 2 * (s : Int) ^ 2 := by dsimp only [N]; push_cast; ring
        have hD0_cs : D0 ^ 2 ≤ (K0.card : Int) * Q0 := sq_sum_le_card_mul_sum_sq K0 _
        have hD1_cs : D1 ^ 2 ≤ (K1.card : Int) * Q1 := sq_sum_le_card_mul_sum_sq K1 _
        have hsZ : (4 : Int) ≤ (s : Int) := by omega
        have h4D0 : 4 * D0 ^ 2 ≤ (N : Int) * (Q0 + Q1) := by
          have hD1_eq : D1 ^ 2 = D0 ^ 2 := by
            have hneg : D1 = -D0 := by linarith
            rw [hneg, neg_sq]
          have hK0_nn : (0 : Int) ≤ (K0.card : Int) := Nat.cast_nonneg _
          have hK1_nn : (0 : Int) ≤ (K1.card : Int) := Nat.cast_nonneg _
          have h1 : (K1.card : Int) * D0 ^ 2 ≤ (K0.card : Int) * (K1.card : Int) * Q0 := by nlinarith only [hD0_cs, hK1_nn]
          have h2 : (K0.card : Int) * D0 ^ 2 ≤ (K0.card : Int) * (K1.card : Int) * Q1 := by nlinarith only [hD1_cs, hD1_eq, hK0_nn]
          have hsum : ((K0.card : Int) + (K1.card : Int)) * D0 ^ 2 ≤ (K0.card : Int) * (K1.card : Int) * (Q0 + Q1) := by linarith
          have ham : 4 * ((K0.card : Int) * (K1.card : Int)) ≤ ((K0.card : Int) + (K1.card : Int)) ^ 2 := by
            nlinarith only [sq_nonneg ((K0.card : Int) - (K1.card : Int))]
          have hpos : (0 : Int) < (K0.card : Int) + (K1.card : Int) := by
            have := Finset.card_pos.mpr hK0_ne; omega
          have hleN : (K0.card : Int) + (K1.card : Int) ≤ (N : Int) := by omega
          have hQnn : 0 ≤ Q0 + Q1 := by linarith
          have hA : 4 * ((K0.card : Int) + (K1.card : Int)) * D0 ^ 2 ≤ ((K0.card : Int) + (K1.card : Int)) ^ 2 * (Q0 + Q1) := by
            nlinarith only [hsum, ham, hQnn]
          have hle_mul : ((K0.card : Int) + (K1.card : Int)) ^ 2 ≤ ((K0.card : Int) + (K1.card : Int)) * (N : Int) := by
            nlinarith only [hleN, hpos]
          have hB : ((K0.card : Int) + (K1.card : Int)) * (4 * D0 ^ 2) ≤ ((K0.card : Int) + (K1.card : Int)) * ((N : Int) * (Q0 + Q1)) := by
            nlinarith only [hA, hle_mul, hQnn]
          nlinarith only [hB, hpos]
        have h2D0_le : 2 * |D0| ≤ 3 * (s : Int) ^ 2 := by
          have hsq : (2 * |D0|) ^ 2 ≤ 8 * (s : Int) ^ 4 := by
            rw [mul_pow, sq_abs]
            have hQle : Q0 + Q1 ≤ 2 * (N : Int) := by linarith [hMaster, hB0_nn, hB1_nn, sq_nonneg u, sq_nonneg v]
            have hNpos : (0 : Int) ≤ (N : Int) := by omega
            have h1 : 4 * D0 ^ 2 ≤ 2 * (N : Int) ^ 2 := by nlinarith only [h4D0, hQle, hNpos]
            have h2 : 2 * (N : Int) ^ 2 = 8 * (s : Int) ^ 4 := by rw [hN_eq]; ring
            linarith
          have hsq9 : (2 * |D0|) ^ 2 ≤ (3 * (s : Int) ^ 2) ^ 2 := by nlinarith only [hsq, sq_nonneg ((s : Int) ^ 2)]
          nlinarith only [hsq9, abs_nonneg D0, hsZ]
        rcases hmiss_pair with ⟨⟨a, pa⟩, hnotmem⟩
        have ha_or : a = 0 ∨ a = 1 := by omega
        rcases ha_or with rfl | rfl
        · have hp0 : ∀ c ∈ K0, pol c = !pa := by
            intro c hc
            have hne : pol c ≠ pa := by
              intro heq; apply hnotmem
              exact Finset.mem_image.mpr ⟨c, (Finset.mem_filter.mp hc).1, by simp [(Finset.mem_filter.mp hc).2, heq]⟩
            cases hpc : pol c <;> cases pa
            · exact absurd hpc hne
            · rfl
            · rfl
            · exact absurd hpc hne
          rcases hconst_pol_0 ⟨!pa, hp0⟩ with ⟨W1, hW1_sq, hS0_le⟩
          have h2W1_le : 2 * |W1| ≤ 3 * (N : Int) := by
            have hsq : (2 * |W1|) ^ 2 ≤ 8 * (N : Int) ^ 2 := by
              rw [mul_pow, sq_abs]
              have h1 : ((K1.card + 1 : Nat) : Int) ≤ (N : Int) := by omega
              have h2 : B1 + u ^ 2 ≤ 2 * (N : Int) := by linarith [hMaster, hQ0_nn, hQ1_nn, hB0_nn, sq_nonneg v]
              have h3 : 0 ≤ B1 + u ^ 2 := by linarith [hB1_nn, sq_nonneg u]
              have h4 : (0 : Int) ≤ (N : Int) := by omega
              nlinarith only [hW1_sq, h1, h2, h3, h4]
            have hN_nn : (0 : Int) ≤ (N : Int) := by omega
            nlinarith only [hsq, abs_nonneg W1, hN_nn]
          have hS0_eq : 2 * (s : Int) * (2 * (s : Int) * (K0.card : Int) + D0) =
              (N : Int) ^ 2 - (Q0 + B1 + u ^ 2) - 2 * (s : Int) * D0 := by
            have h2NK : 2 * (N : Int) * (K0.card : Int) = 4 * (s : Int) ^ 2 * (K0.card : Int) := by rw [hN_eq]; ring
            linarith [hEq1, h2NK]
          have hLHS_le : 4 * (s : Int) * (2 * (s : Int) * (K0.card : Int) + D0) ≤ 20 * (s : Int) ^ 3 := by
            have h5N : 2 * (2 * (s : Int) * (K0.card : Int) + D0) ≤ 5 * (N : Int) := by linarith
            have h1 : 4 * (s : Int) * (2 * (s : Int) * (K0.card : Int) + D0) ≤ 10 * (s : Int) * (N : Int) := by nlinarith only [h5N, hsZ]
            have h2 : 10 * (s : Int) * (N : Int) = 20 * (s : Int) ^ 3 := by rw [hN_eq]; ring
            linarith
          have hRHS_ge : 8 * (s : Int) ^ 4 - 8 * (s : Int) ^ 2 - 6 * (s : Int) ^ 3 ≤
              4 * (s : Int) * (2 * (s : Int) * (K0.card : Int) + D0) := by
            have hQBu : Q0 + B1 + u ^ 2 ≤ 2 * (N : Int) := by linarith [hMaster, hQ1_nn, hB0_nn, sq_nonneg v]
            have hD0_abs : D0 ≤ |D0| := le_abs_self D0
            have h4sD : 4 * (s : Int) * D0 ≤ 6 * (s : Int) ^ 3 := by nlinarith only [h2D0_le, hD0_abs, hsZ]
            have h2N2 : 2 * (N : Int) ^ 2 = 8 * (s : Int) ^ 4 := by rw [hN_eq]; ring
            have h4N : 4 * (N : Int) = 8 * (s : Int) ^ 2 := by rw [hN_eq]; ring
            linarith [hS0_eq, hQBu, h4sD, h2N2, h4N]
          nlinarith only [hLHS_le, hRHS_ge, hsZ, sq_nonneg ((s : Int) - 4)]
        · have hp1 : ∀ c ∈ K1, pol c = !pa := by
            intro c hc
            have hne : pol c ≠ pa := by
              intro heq; apply hnotmem
              exact Finset.mem_image.mpr ⟨c, (Finset.mem_filter.mp hc).1, by simp [(Finset.mem_filter.mp hc).2, heq]⟩
            cases hpc : pol c <;> cases pa
            · exact absurd hpc hne
            · rfl
            · rfl
            · exact absurd hpc hne
          rcases hconst_pol_1 ⟨!pa, hp1⟩ with ⟨W0, hW0_sq, hS1_le⟩
          have h2W0_le : 2 * |W0| ≤ 3 * (N : Int) := by
            have hsq : (2 * |W0|) ^ 2 ≤ 8 * (N : Int) ^ 2 := by
              rw [mul_pow, sq_abs]
              have h1 : ((K0.card + 1 : Nat) : Int) ≤ (N : Int) := by omega
              have h2 : B0 + v ^ 2 ≤ 2 * (N : Int) := by linarith [hMaster, hQ0_nn, hQ1_nn, hB1_nn, sq_nonneg u]
              have h3 : 0 ≤ B0 + v ^ 2 := by linarith [hB0_nn, sq_nonneg v]
              have h4 : (0 : Int) ≤ (N : Int) := by omega
              nlinarith only [hW0_sq, h1, h2, h3, h4]
            have hN_nn : (0 : Int) ≤ (N : Int) := by omega
            nlinarith only [hsq, abs_nonneg W0, hN_nn]
          have hS1_eq : 2 * (s : Int) * (2 * (s : Int) * (K1.card : Int) + D1) =
              (N : Int) ^ 2 - (Q1 + B0 + v ^ 2) - 2 * (s : Int) * D1 := by
            have h2NK : 2 * (N : Int) * (K1.card : Int) = 4 * (s : Int) ^ 2 * (K1.card : Int) := by rw [hN_eq]; ring
            linarith [hEq2, h2NK]
          have hLHS_le : 4 * (s : Int) * (2 * (s : Int) * (K1.card : Int) + D1) ≤ 20 * (s : Int) ^ 3 := by
            have h5N : 2 * (2 * (s : Int) * (K1.card : Int) + D1) ≤ 5 * (N : Int) := by linarith
            have h1 : 4 * (s : Int) * (2 * (s : Int) * (K1.card : Int) + D1) ≤ 10 * (s : Int) * (N : Int) := by nlinarith only [h5N, hsZ]
            have h2 : 10 * (s : Int) * (N : Int) = 20 * (s : Int) ^ 3 := by rw [hN_eq]; ring
            linarith
          have hRHS_ge : 8 * (s : Int) ^ 4 - 8 * (s : Int) ^ 2 - 6 * (s : Int) ^ 3 ≤
              4 * (s : Int) * (2 * (s : Int) * (K1.card : Int) + D1) := by
            have hQBu : Q1 + B0 + v ^ 2 ≤ 2 * (N : Int) := by linarith [hMaster, hQ0_nn, hB1_nn, sq_nonneg u]
            have hD1_abs : D1 ≤ |D0| := by have := neg_le_abs D0; linarith
            have h4sD : 4 * (s : Int) * D1 ≤ 6 * (s : Int) ^ 3 := by nlinarith only [h2D0_le, hD1_abs, hsZ]
            have h2N2 : 2 * (N : Int) ^ 2 = 8 * (s : Int) ^ 4 := by rw [hN_eq]; ring
            have h4N : 4 * (N : Int) = 8 * (s : Int) ^ 2 := by rw [hN_eq]; ring
            linarith [hS1_eq, hQBu, h4sD, h2N2, h4N]
          nlinarith only [hLHS_le, hRHS_ge, hsZ, sq_nonneg ((s : Int) - 4)]
  exact hPart2

private lemma parts_1_and_2 {s : Nat} (hs : 2 ≤ s) (hs_even : s % 2 = 0)
    (H : Fin (2 * s ^ 2) → Fin (2 * s ^ 2) → Bool)
    (hcol : ∀ c k, c ≠ k → 2 * (Finset.univ.filter (fun i : Fin (2 * s ^ 2) => H i c ≠ H i k)).card = 2 * s ^ 2)
    (hrow : ∀ i j, i ≠ j → 2 * (Finset.univ.filter (fun c : Fin (2 * s ^ 2) => H i c ≠ H j c)).card = 2 * s ^ 2)
    (hi0_ex : ∃ i, ∀ c, H i c = false) (hc0_ex : ∃ c, ∀ i, H i c = false)
    (e : Fin (2 * s ^ 2)) (owner : Fin (2 * s ^ 2) → Fin 2)
    (pol : Fin (2 * s ^ 2) → Bool) (row : Fin 2 → Fin (2 * s ^ 2) → Bool)
    (hfit : 2 * ((Finset.univ.erase e).sum (fun c =>
      (Finset.univ.filter (fun i : Fin (2 * s ^ 2) => Bool.xor (row (owner c) i) (pol c) = H i c)).card)) =
      (2 * s ^ 2 - 1) * (2 * s ^ 2 + 2 * s)) :
    (∀ u v : Bool, ∃ i, row 0 i = u ∧ row 1 i = v) ∧
    (((Finset.univ.erase e).image (fun c => (owner c, pol c))).card = 4 ∨
      (s = 2 ∧ ((Finset.univ.erase e).image (fun c => (owner c, pol c))).card = 3)) :=
  ⟨part1_surj hs hs_even H hcol hrow hi0_ex hc0_ex e owner pol row hfit,
   part2_asked hs hs_even H hcol hrow hi0_ex hc0_ex e owner pol row hfit⟩


-- =========================================================================
-- SECTION 3: Part 3 (Exact Monotone2 Circuit Size = N - 4 + asked.card)
-- =========================================================================

private lemma wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.size := by
  dsimp only [Circuit.wires, Circuit.size]
  suffices ∀ (gs : List Gate) (w : List Bool),
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w).length =
      w.length + gs.length from this C.gates x
  intro gs
  induction gs with
  | nil => intro w; simp
  | cons g rest ih =>
    intro w; simp only [List.foldl_cons, List.length_cons]
    rw [ih, List.length_append, List.length_singleton]; omega

private lemma foldl_prefix_getD (gs : List Gate) (w : List Bool) (k : Nat) (hk : k < w.length) :
    (gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w).getD k false =
    w.getD k false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ (by rw [List.length_append, List.length_singleton]; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private lemma wires_input_getD (C : Circuit) (x : List Bool) (k : Nat) (hk : k < x.length) :
    (C.wires x).getD k false = x.getD k false :=
  foldl_prefix_getD C.gates x k hk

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
  let run : List Gate → List Bool → List Bool :=
    fun gs w => gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w
  have hrun_len : ∀ gs w, (run gs w).length = w.length + gs.length := fun gs w =>
    wires_length ⟨gs, 0⟩ w
  have hwhole : C.wires x = run rest (run [g] (run front x)) := by
    change run C.gates x = _
    rw [hsplit]; dsimp only [run]; rw [List.foldl_append, List.foldl_append]
  have hfw : (run front x).length = n + j := by
    dsimp only [Circuit.size] at hj
    rw [hrun_len, hx, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  have hsw : (run [g] (run front x)).length = n + j + 1 := by
    rw [hrun_len, hfw]; simp
  have hold : ∀ i ∈ g.inputs, (C.wires x).getD i false = (run front x).getD i false := by
    intro i hi
    have hlt : i < n + j := hback j hj i hi
    rw [hwhole, foldl_prefix_getD rest _ i (by omega), foldl_prefix_getD [g] _ i (by omega)]
  conv_lhs => rw [hwhole]
  rw [foldl_prefix_getD rest _ (n + j) (by omega)]
  dsimp only [run]
  simp only [List.foldl_cons, List.foldl_nil]
  have hget_last : ∀ (l : List Bool) (b : Bool), (l ++ [b]).getD l.length false = b := by
    intro l b; simp [List.getD_eq_getElem?_getD]
  have hlen_eq : n + j = (List.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) x front).length :=
    hfw.symm
  rw [hlen_eq, hget_last]
  congr 1
  refine List.map_congr_left (fun i hi => (hold i hi).symm)

private lemma monotone2_mono (C : Circuit) (n : Nat) (hM : Monotone2 C) (hB : ReadsBack n C)
    (x y : List Bool) (hx : x.length = n) (hy : y.length = n)
    (hle : ∀ i < n, x.getD i false = true → y.getD i false = true) :
    ∀ w < n + C.size, (C.wires x).getD w false = true → (C.wires y).getD w false = true := by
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
      have hgm := (hM _ hg_mem).1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgm
      rcases hgm with hop | hop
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

-- Lower bound: induction on n for a general 4-color partition `cls : Fin n → Fin 4` (surjective)
-- and `targets : Finset (Fin 4 → Bool)` (each non-constant, size m, covering all 4 colors)!
private def oneHot (n : Nat) (i : Fin n) : List Bool :=
  List.ofFn (fun j : Fin n => decide (j = i))

private lemma oneHot_len (n : Nat) (i : Fin n) : (oneHot n i).length = n := by
  simp [oneHot]

private lemma oneHot_getD (n : Nat) (i : Fin n) (k : Nat) (hk : k < n) :
    (oneHot n i).getD k false = decide (k = i.val) := by
  simp only [oneHot, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hk, ↓reduceDIte, Option.getD_some]
  by_cases h : k = i.val
  · simp [h, Fin.ext_iff]
  · simp [h, Fin.ext_iff]

-- Helper: delete input `i_del : Fin (n + 1)` from circuit C (propagating constant false!)
private lemma shrink_circuit {n : Nat} (i_del : Fin (n + 1)) (C : Circuit)
    (hM : Monotone2 C) (hB : ReadsBack (n + 1) C)
    (hused : ∃ j < C.size, i_del.val ∈ (gateAt C j).inputs) :
    ∃ (C' : Circuit) (mp : Nat → Option Nat),
      Monotone2 C' ∧ ReadsBack n C' ∧ C'.size + 1 ≤ C.size ∧
      (∀ w < n + 1 + C.size, match mp w with
        | none => ∀ j : Fin n, (C.wires (oneHot (n + 1) (i_del.succAbove j))).getD w false = false
        | some w' => w' < n + C'.size ∧
            ∀ j : Fin n, (C'.wires (oneHot n j)).getD w' false =
              (C.wires (oneHot (n + 1) (i_del.succAbove j))).getD w false) := by
  -- Build (C'.gates, mp) by folding over C.gates!
  -- Induct on C.gates via reverseRecOn
  have hbuild : ∀ (gs : List Gate),
      (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) →
      (∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < (n + 1) + j) →
      ∃ (gs' : List Gate) (mp : Nat → Option Nat),
        (∀ g ∈ gs', g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
        (∀ j < gs'.length, ∀ i ∈ (gs'.getD j ⟨GateOp.or, []⟩).inputs, i < n + j) ∧
        gs'.length ≤ gs.length ∧
        ((∃ j < gs.length, i_del.val ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs) → gs'.length + 1 ≤ gs.length) ∧
        mp i_del.val = none ∧
        (∀ w < n + 1 + gs.length, match mp w with
          | none => ∀ j : Fin n, (Circuit.wires ⟨gs, 0⟩ (oneHot (n + 1) (i_del.succAbove j))).getD w false = false
          | some w' => w' < n + gs'.length ∧
              ∀ j : Fin n, (Circuit.wires ⟨gs', 0⟩ (oneHot n j)).getD w' false =
                (Circuit.wires ⟨gs, 0⟩ (oneHot (n + 1) (i_del.succAbove j))).getD w false) := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil =>
      intro _ _
      let mp0 : Nat → Option Nat := fun w =>
        if w < i_del.val then some w
        else if w = i_del.val then none
        else if w < n + 1 then some (w - 1)
        else none
      refine ⟨[], mp0, by simp, by simp, le_rfl, by simp, by simp [mp0], ?_⟩
      intro w hw
      have hw' : w < n + 1 := by simpa using hw
      dsimp only [mp0]
      split_ifs with h1 h2
      · refine ⟨by omega, fun j => ?_⟩
        simp only [Circuit.wires, List.foldl_nil]
        rw [oneHot_getD n j w (by omega), oneHot_getD (n + 1) (i_del.succAbove j) w hw']
        unfold Fin.succAbove; split_ifs with hlt <;> simp [Fin.lt_def] at hlt ⊢ <;> omega
      · intro j
        simp only [Circuit.wires, List.foldl_nil]
        rw [oneHot_getD (n + 1) (i_del.succAbove j) w hw', h2]
        have hne : i_del.succAbove j ≠ i_del := Fin.succAbove_ne i_del j
        have : (i_del.succAbove j).val ≠ i_del.val := fun h => hne (Fin.ext h)
        simp [Ne.symm this]
      · refine ⟨by omega, fun j => ?_⟩
        simp only [Circuit.wires, List.foldl_nil]
        rw [oneHot_getD n j (w - 1) (by omega), oneHot_getD (n + 1) (i_del.succAbove j) w hw']
        unfold Fin.succAbove; split_ifs with hlt <;> simp [Fin.lt_def] at hlt ⊢ <;> omega
    | append_singleton gs g ih =>
      intro hMg hBg
      have hM_pre : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
        fun g' hg' => hMg g' (List.mem_append_left _ hg')
      have hB_pre : ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < n + 1 + j := by
        intro j hj i hi
        have h1 := hBg j (by simp; omega) i
        have hget : (gs ++ [g]).getD j ⟨GateOp.or, []⟩ = gs.getD j ⟨GateOp.or, []⟩ := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
        rw [hget] at h1; exact h1 hi
      rcases ih hM_pre hB_pre with ⟨gs', mp, hMg', hBg', hlen_le, hdrop, hmp_del, hsem⟩
      have hMg_last := hMg g (List.mem_append_right _ List.mem_cons_self)
      have hBg_last : ∀ i ∈ g.inputs, i < n + 1 + gs.length := by
        intro i hi
        have h1 := hBg gs.length (by simp) i
        have hget : (gs ++ [g]).getD gs.length ⟨GateOp.or, []⟩ = g := by
          simp [List.getD_eq_getElem?_getD]
        rw [hget] at h1; exact h1 hi
      -- Compute the value of wire (n + 1 + gs.length) in (gs ++ [g]) on succAbove j:
      have hlast_val : ∀ j : Fin n,
          (Circuit.wires ⟨gs ++ [g], 0⟩ (oneHot (n + 1) (i_del.succAbove j))).getD (n + 1 + gs.length) false =
          g.op.eval (g.inputs.map (fun i => (Circuit.wires ⟨gs, 0⟩ (oneHot (n + 1) (i_del.succAbove j))).getD i false)) := by
        intro j
        have hlen_pre : (Circuit.wires ⟨gs, 0⟩ (oneHot (n + 1) (i_del.succAbove j))).length = n + 1 + gs.length := by
          rw [wires_length, oneHot_len]; rfl
        dsimp only [Circuit.wires]
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hget_last : ∀ (l : List Bool) (b : Bool), (l ++ [b]).getD l.length false = b := by
          intro l b; simp [List.getD_eq_getElem?_getD]
        conv_lhs => rw [← hlen_pre]
        exact hget_last _ _
      have hpre_eq : ∀ w < n + 1 + gs.length, ∀ j : Fin n,
          (Circuit.wires ⟨gs ++ [g], 0⟩ (oneHot (n + 1) (i_del.succAbove j))).getD w false =
          (Circuit.wires ⟨gs, 0⟩ (oneHot (n + 1) (i_del.succAbove j))).getD w false := by
        intro w hw j
        have hlen_pre : (Circuit.wires ⟨gs, 0⟩ (oneHot (n + 1) (i_del.succAbove j))).length = n + 1 + gs.length := by
          rw [wires_length, oneHot_len]; rfl
        dsimp only [Circuit.wires] at hlen_pre ⊢; rw [List.foldl_append]
        exact foldl_prefix_getD [g] _ w (by omega)
      -- Helper to lift old wires when appending a gate g' to gs'
      have hpre_eq' : ∀ (g' : Gate) (w' : Nat), w' < n + gs'.length → ∀ j : Fin n,
          (Circuit.wires ⟨gs' ++ [g'], 0⟩ (oneHot n j)).getD w' false =
          (Circuit.wires ⟨gs', 0⟩ (oneHot n j)).getD w' false := by
        intro g' w' hw' j
        have hlen_pre : (Circuit.wires ⟨gs', 0⟩ (oneHot n j)).length = n + gs'.length := by
          rw [wires_length, oneHot_len]; rfl
        dsimp only [Circuit.wires] at hlen_pre ⊢; rw [List.foldl_append]
        exact foldl_prefix_getD [g'] _ w' (by omega)
      -- Now case split on whether g can be eliminated (in particular, ALWAYS eliminated if any input maps to none)!
      let hasNone : Bool := g.inputs.any (fun i => (mp i).isNone)
      have h_used_split : (∃ j < (gs ++ [g]).length, i_del.val ∈ ((gs ++ [g]).getD j ⟨GateOp.or, []⟩).inputs) →
          (∃ j < gs.length, i_del.val ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs) ∨ i_del.val ∈ g.inputs := by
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
      by_cases hhn : hasNone = true
      · -- Eliminate g! Determine its replacement `rep : Option Nat`!
        let rep : Option Nat :=
          match g.op with
          | GateOp.and => none
          | _ => (g.inputs.filterMap mp).head?
        let mp' : Nat → Option Nat := fun w => if w = n + 1 + gs.length then rep else mp w
        refine ⟨gs', mp', hMg', hBg', by simp; omega, ?_, ?_, ?_⟩
        · intro _; simp; omega
        · dsimp only [mp']; rw [if_neg (by omega)]; exact hmp_del
        · intro w hw
          simp only [List.length_append, List.length_singleton] at hw
          by_cases hweq : w = n + 1 + gs.length
          · subst hweq
            dsimp only [mp']; rw [if_pos rfl]
            have hsome_none : ∃ i ∈ g.inputs, mp i = none := by
              dsimp only [hasNone] at hhn
              rw [List.any_eq_true] at hhn
              rcases hhn with ⟨i, hi, hnone⟩
              exact ⟨i, hi, Option.isNone_iff_eq_none.mp hnone⟩
            rcases hsome_none with ⟨i0, hi0_in, hi0_none⟩
            have hi0_false : ∀ j : Fin n,
                (Circuit.wires ⟨gs, 0⟩ (oneHot (n + 1) (i_del.succAbove j))).getD i0 false = false := by
              have h1 := hsem i0 (hBg_last i0 hi0_in)
              rw [hi0_none] at h1; exact h1
            have hop_cases := hMg_last.1
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop_cases
            rcases hop_cases with hop | hop
            · -- g.op = .and: rep = none, value is false!
              have hrep : rep = none := by simp [rep, hop]
              rw [hrep]
              intro j
              rw [hlast_val j, hop]
              simp only [GateOp.eval, List.all_eq_false, List.mem_map, id_eq]
              exact ⟨false, ⟨i0, hi0_in, hi0_false j⟩, by decide⟩
            · -- g.op = .or: inputs.length <= 2 and at least one input is none, so filterMap has <= 1 element!
              have hrep : rep = (g.inputs.filterMap mp).head? := by simp [rep, hop]
              rw [hrep]
              cases hfm : g.inputs.filterMap mp with
              | nil =>
                simp only [List.head?_nil]
                intro j
                rw [hlast_val j, hop]
                simp only [GateOp.eval, List.any_eq_false, List.mem_map, id_eq, forall_exists_index,
                           and_imp, forall_apply_eq_imp_iff₂]
                intro i hi
                have hnone : mp i = none := by
                  cases hm : mp i with
                  | none => rfl
                  | some w' =>
                    have : w' ∈ g.inputs.filterMap mp := List.mem_filterMap.mpr ⟨i, hi, hm⟩
                    rw [hfm] at this; exact absurd this (List.not_mem_nil)
                have h1 := hsem i (hBg_last i hi)
                rw [hnone] at h1; rw [h1 j]; decide
              | cons w' tail =>
                simp only [List.head?_cons]
                have hw'_mem : w' ∈ g.inputs.filterMap mp := by rw [hfm]; exact List.mem_cons_self
                rcases List.mem_filterMap.mp hw'_mem with ⟨i1, hi1_in, hi1_mp⟩
                have hi1_sem := hsem i1 (hBg_last i1 hi1_in)
                rw [hi1_mp] at hi1_sem
                refine ⟨hi1_sem.1, fun j => ?_⟩
                rw [hi1_sem.2 j, hlast_val j, hop]
                simp only [GateOp.eval]
                have hlen2 := hMg_last.2
                cases hin : g.inputs with
                | nil => rw [hin] at hi1_in; exact absurd hi1_in List.not_mem_nil
                | cons a l1 =>
                  cases l1 with
                  | nil =>
                    rw [hin] at hi0_in hi1_in; simp only [List.mem_singleton] at hi0_in hi1_in
                    rw [hi0_in] at hi0_none; rw [hi1_in] at hi1_mp; rw [hi0_none] at hi1_mp; cases hi1_mp
                  | cons b l2 =>
                    cases l2 with
                    | nil =>
                      rw [hin] at hi0_in hi1_in; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi0_in hi1_in
                      rcases hi0_in with h0 | h0 <;> rcases hi1_in with h1 | h1
                      · rw [h0] at hi0_none; rw [h1] at hi1_mp; rw [hi0_none] at hi1_mp; cases hi1_mp
                      · rw [← h0, ← h1]; simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, hi0_false j, Bool.false_or, Bool.or_false]
                      · rw [← h0, ← h1]; simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, hi0_false j, Bool.false_or, Bool.or_false]
                      · rw [h0] at hi0_none; rw [h1] at hi1_mp; rw [hi0_none] at hi1_mp; cases hi1_mp
                    | cons c l3 => rw [hin] at hlen2; simp at hlen2
          · have hw_pre : w < n + 1 + gs.length := by omega
            dsimp only [mp']; rw [if_neg hweq]
            have h1 := hsem w hw_pre
            cases hmw : mp w with
            | none =>
              rw [hmw] at h1; intro j; rw [hpre_eq w hw_pre j]; exact h1 j
            | some w' =>
              rw [hmw] at h1; refine ⟨h1.1, fun j => ?_⟩
              rw [hpre_eq w hw_pre j]; exact h1.2 j
      · -- No input of g maps to none! Keep g (with remapped inputs)!
        have hall_some : ∀ i ∈ g.inputs, ∃ w', mp i = some w' ∧ w' < n + gs'.length ∧
            ∀ j : Fin n, (Circuit.wires ⟨gs', 0⟩ (oneHot n j)).getD w' false =
              (Circuit.wires ⟨gs, 0⟩ (oneHot (n + 1) (i_del.succAbove j))).getD i false := by
          intro i hi
          cases hmi : mp i with
          | none =>
            exfalso; apply hhn
            dsimp only [hasNone]; rw [List.any_eq_true]
            exact ⟨i, hi, by simp [hmi]⟩
          | some w' =>
            have h1 := hsem i (hBg_last i hi)
            rw [hmi] at h1
            exact ⟨w', rfl, h1.1, h1.2⟩
        have hdel_not_in : i_del.val ∉ g.inputs := by
          intro hin
          rcases hall_some i_del.val hin with ⟨w', hsw, _⟩
          rw [hmp_del] at hsw; cases hsw
        let g' : Gate := ⟨g.op, g.inputs.filterMap mp⟩
        let mp' : Nat → Option Nat := fun w => if w = n + 1 + gs.length then some (n + gs'.length) else mp w
        have hlen_fm : g'.inputs.length = g.inputs.length := by
          dsimp only [g']
          have : ∀ l : List Nat, (∀ i ∈ l, (mp i).isSome) → (l.filterMap mp).length = l.length := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons a rest ihr =>
              intro ha
              have h1 := ha a List.mem_cons_self
              cases hma : mp a with
              | none => simp [hma] at h1
              | some w' => simp [hma, ihr (fun x hx => ha x (List.mem_cons_of_mem a hx))]
          exact this g.inputs (fun i hi => by rcases hall_some i hi with ⟨w', hsw, _⟩; simp [hsw])
        refine ⟨gs' ++ [g'], mp', ?_, ?_, by simp; omega, ?_, ?_, ?_⟩
        · intro g1 hg1
          simp only [List.mem_append, List.mem_singleton] at hg1
          rcases hg1 with hg1 | rfl
          · exact hMg' g1 hg1
          · exact ⟨hMg_last.1, by rw [hlen_fm]; exact hMg_last.2⟩
        · intro j hj i hi
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hlt : j < gs'.length
          · have hget : (gs' ++ [g']).getD j ⟨GateOp.or, []⟩ = gs'.getD j ⟨GateOp.or, []⟩ := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
            rw [hget] at hi; exact hBg' j hlt i hi
          · have heq : j = gs'.length := by omega
            subst heq
            have hget : (gs' ++ [g']).getD gs'.length ⟨GateOp.or, []⟩ = g' := by simp [List.getD_eq_getElem?_getD]
            rw [hget] at hi
            rcases List.mem_filterMap.mp hi with ⟨i0, hi0_in, hi0_mp⟩
            rcases hall_some i0 hi0_in with ⟨w', hsw, hw'_lt, _⟩
            rw [hsw] at hi0_mp; injection hi0_mp with h; subst h; exact hw'_lt
        · intro hused'
          rcases h_used_split hused' with hpre | hin
          · have := hdrop hpre; simp; omega
          · exact absurd hin hdel_not_in
        · dsimp only [mp']; rw [if_neg (by omega)]; exact hmp_del
        · intro w hw
          simp only [List.length_append, List.length_singleton] at hw
          by_cases hweq : w = n + 1 + gs.length
          · subst hweq
            dsimp only [mp']; rw [if_pos rfl]
            refine ⟨by simp, fun j => ?_⟩
            rw [hlast_val j]
            have hlen_pre' : (Circuit.wires ⟨gs', 0⟩ (oneHot n j)).length = n + gs'.length := by
              rw [wires_length, oneHot_len]; rfl
            dsimp only [Circuit.wires] at hlen_pre' ⊢
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
            have hget_last : ∀ (l : List Bool) (b : Bool), (l ++ [b]).getD l.length false = b := by
              intro l b; simp [List.getD_eq_getElem?_getD]
            conv_lhs => rw [← hlen_pre']
            rw [hget_last]
            dsimp only [g']
            congr 1
            have hmap_eq : ∀ l : List Nat, (∀ i ∈ l, ∃ w', mp i = some w' ∧
                (Circuit.wires ⟨gs', 0⟩ (oneHot n j)).getD w' false =
                  (Circuit.wires ⟨gs, 0⟩ (oneHot (n + 1) (i_del.succAbove j))).getD i false) →
                (l.filterMap mp).map (fun i => (Circuit.wires ⟨gs', 0⟩ (oneHot n j)).getD i false) =
                l.map (fun i => (Circuit.wires ⟨gs, 0⟩ (oneHot (n + 1) (i_del.succAbove j))).getD i false) := by
              intro l; induction l with
              | nil => intro _; rfl
              | cons a rest ihr =>
                intro ha
                rcases ha a List.mem_cons_self with ⟨w', hsw, heq⟩
                simp only [List.filterMap_cons, hsw, List.map_cons]
                rw [heq, ihr (fun x hx => ha x (List.mem_cons_of_mem a hx))]
            exact hmap_eq g.inputs (fun i hi => by rcases hall_some i hi with ⟨w', hsw, _, heq⟩; exact ⟨w', hsw, heq j⟩)
          · have hw_pre : w < n + 1 + gs.length := by omega
            dsimp only [mp']; rw [if_neg hweq]
            have h1 := hsem w hw_pre
            cases hmw : mp w with
            | none =>
              rw [hmw] at h1; intro j; rw [hpre_eq w hw_pre j]; exact h1 j
            | some w' =>
              rw [hmw] at h1
              refine ⟨by simp; omega, fun j => ?_⟩
              rw [hpre_eq' g' w' h1.1 j, hpre_eq w hw_pre j]
              exact h1.2 j
  rcases hbuild C.gates hM hB with ⟨gs', mp, hMg', hBg', _, hdrop, _, hsem⟩
  refine ⟨⟨gs', 0⟩, mp, hMg', hBg', hdrop hused, hsem⟩

private lemma wires_ignore_unused (C : Circuit) (n : Nat) (hB : ReadsBack n C)
    (i_del : Fin n) (hunused : ∀ j < C.size, i_del.val ∉ (gateAt C j).inputs)
    (x y : List Bool) (hx : x.length = n) (hy : y.length = n)
    (heq : ∀ k < n, k ≠ i_del.val → x.getD k false = y.getD k false) :
    ∀ w < n + C.size, n ≤ w → (C.wires x).getD w false = (C.wires y).getD w false := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hge
    let j := w - n
    have hj : j < C.size := by omega
    have hw_eq : w = n + j := by omega
    rw [hw_eq, wires_gate_getD C n hB x hx j hj, wires_gate_getD C n hB y hy j hj]
    congr 1
    refine List.map_congr_left (fun i hi => ?_)
    have hlt : i < n + j := hB j hj i hi
    have hne : i ≠ i_del.val := fun h => hunused j hj (h ▸ hi)
    by_cases hin : i < n
    · rw [wires_input_getD C x i (by omega), wires_input_getD C y i (by omega)]
      exact heq i hin hne
    · exact ih i (by omega) (by omega) (by omega)

private lemma circuit_lower_bound :
    ∀ (n : Nat) (cls : Fin n → Fin 4),
      (∀ t : Fin 4, ∃ i : Fin n, cls i = t) →
      ∀ (targets : Finset (Fin 4 → Bool)),
        (∀ f ∈ targets, ∃ t1 t2 : Fin 4, t1 ≠ t2 ∧ f t1 = true ∧ f t2 = true) →
        (∀ f ∈ targets, ∃ t : Fin 4, f t = false) →
        (∀ t : Fin 4, ∃ f ∈ targets, f t = true) →
        ∀ (C : Circuit), Monotone2 C → ReadsBack n C →
          (∀ f ∈ targets, ∃ w < n + C.size, ∀ i : Fin n,
            (C.wires (oneHot n i)).getD w false = f (cls i)) →
          n - 4 + targets.card ≤ C.size := by
  intro n
  induction n with
  | zero =>
    intro cls hsurj
    rcases hsurj 0 with ⟨i, _⟩
    exact Fin.elim0 i
  | succ n ih =>
    intro cls hsurj targets htwo hfalse hcov C hM hB hcomp
    -- Every target wire must be a gate wire (>= n + 1)!
    have hwire_ge : ∀ f ∈ targets, ∀ w < n + 1 + C.size,
        (∀ i : Fin (n + 1), (C.wires (oneHot (n + 1) i)).getD w false = f (cls i)) → n + 1 ≤ w := by
      intro f hf w hw hfw
      by_contra hlt
      have hlt' : w < n + 1 := by omega
      rcases htwo f hf with ⟨t1, t2, htne, ht1, ht2⟩
      rcases hsurj t1 with ⟨i1, hi1⟩
      rcases hsurj t2 with ⟨i2, hi2⟩
      have h1 := hfw i1
      have h2 := hfw i2
      rw [wires_input_getD C _ w (by rw [oneHot_len]; exact hlt'), oneHot_getD (n + 1) i1 w hlt', hi1, ht1] at h1
      rw [wires_input_getD C _ w (by rw [oneHot_len]; exact hlt'), oneHot_getD (n + 1) i2 w hlt', hi2, ht2] at h2
      have heq1 : w = i1.val := of_decide_eq_true h1
      have heq2 : w = i2.val := of_decide_eq_true h2
      have hi12 : i1 = i2 := Fin.ext (by omega)
      subst hi12
      exact htne (hi1.symm.trans hi2)
    by_cases hn4 : n + 1 = 4
    · -- Base case: n + 1 = 4! Inject targets into Fin C.size via f ↦ wire(f) - 4!
      have hsub0 : n + 1 - 4 = 0 := by omega
      rw [hsub0, zero_add]
      choose w_of hw_lt hw_eq using fun (f : {x // x ∈ targets}) => hcomp f.1 f.2
      let idx : {x // x ∈ targets} → Fin C.size := fun f =>
        ⟨w_of f - (n + 1), by
          have h1 := hw_lt f
          have h2 := hwire_ge f.1 f.2 (w_of f) h1 (hw_eq f)
          omega⟩
      have hinj : Function.Injective idx := by
        intro f1 f2 heq
        have hval : w_of f1 - (n + 1) = w_of f2 - (n + 1) := congrArg Fin.val heq
        have hge1 := hwire_ge f1.1 f1.2 (w_of f1) (hw_lt f1) (hw_eq f1)
        have hge2 := hwire_ge f2.1 f2.2 (w_of f2) (hw_lt f2) (hw_eq f2)
        have hweq : w_of f1 = w_of f2 := by omega
        apply Subtype.ext; funext t
        rcases hsurj t with ⟨i, hi⟩
        have h1 := hw_eq f1 i
        have h2 := hw_eq f2 i
        rw [hweq] at h1
        rw [← hi, ← h1, h2]
      have hcard := Fintype.card_le_of_injective idx hinj
      simpa using hcard
    · -- Inductive step: n + 1 > 4 (since surjection Fin (n+1) -> Fin 4 forces n+1 >= 4)!
      have hn_ge4 : 4 ≤ n := by
        have hcard_ge : 4 ≤ n + 1 := by
          have h := Fintype.card_le_of_surjective cls hsurj
          simpa using h
        omega
      -- By pigeonhole, cls is not injective: find i_del ≠ i_keep with cls i_del = cls i_keep!
      have hpair : ∃ i_del i_keep : Fin (n + 1), i_del ≠ i_keep ∧ cls i_del = cls i_keep := by
        have hlt : Fintype.card (Fin 4) < Fintype.card (Fin (n + 1)) := by simp; omega
        exact Fintype.exists_ne_map_eq_of_card_lt cls hlt
      rcases hpair with ⟨i_del, i_keep, hne_ik, hcls_eq⟩
      -- Show i_del is read by some gate of C!
      have hused : ∃ j < C.size, i_del.val ∈ (gateAt C j).inputs := by
        by_contra hunused
        push Not at hunused
        rcases hcov (cls i_del) with ⟨f, hf_mem, hf_true⟩
        rcases hcomp f hf_mem with ⟨w, hw_lt, hw_eq⟩
        have hw_ge : n + 1 ≤ w := hwire_ge f hf_mem w hw_lt hw_eq
        rcases hfalse f hf_mem with ⟨t0, ht0_false⟩
        rcases hsurj t0 with ⟨i0, hi0⟩
        let z : List Bool := List.replicate (n + 1) false
        have hz_len : z.length = n + 1 := List.length_replicate
        have h_z_false : (C.wires z).getD w false = false := by
          cases hz : (C.wires z).getD w false with
          | false => rfl
          | true =>
            have hmono := monotone2_mono C (n + 1) hM hB z (oneHot (n + 1) i0) hz_len (oneHot_len (n + 1) i0)
              (fun k hk hzk => by
                dsimp only [z] at hzk
                simp [List.getD_eq_getElem?_getD, hk] at hzk) w hw_lt hz
            rw [hw_eq i0, hi0, ht0_false] at hmono
            cases hmono
        have h_eq_z : (C.wires (oneHot (n + 1) i_del)).getD w false = (C.wires z).getD w false := by
          apply wires_ignore_unused C (n + 1) hB i_del hunused (oneHot (n + 1) i_del) z
            (oneHot_len (n + 1) i_del) hz_len
          · intro k hk hkne
            rw [oneHot_getD (n + 1) i_del k hk]
            simp [z, List.getD_eq_getElem?_getD, hk, hkne]
          · exact hw_lt
          · exact hw_ge
        rw [hw_eq i_del, hf_true, h_z_false] at h_eq_z
        cases h_eq_z
      -- Shrink the circuit by deleting i_del!
      rcases shrink_circuit i_del C hM hB hused with ⟨C', mp, hM', hB', hsz', hsem⟩
      let cls' : Fin n → Fin 4 := fun j => cls (i_del.succAbove j)
      have hsurj' : ∀ t : Fin 4, ∃ j : Fin n, cls' j = t := by
        intro t
        rcases hsurj t with ⟨i, hi⟩
        by_cases hid : i = i_del
        · subst hid
          rcases Fin.exists_succAbove_eq (Ne.symm hne_ik) with ⟨j, hj⟩
          exact ⟨j, by dsimp only [cls']; rw [hj, ← hcls_eq, hi]⟩
        · rcases Fin.exists_succAbove_eq hid with ⟨j, hj⟩
          exact ⟨j, by dsimp only [cls']; rw [hj, hi]⟩
      have hcomp' : ∀ f ∈ targets, ∃ w' < n + C'.size, ∀ j : Fin n,
          (C'.wires (oneHot n j)).getD w' false = f (cls' j) := by
        intro f hf
        rcases hcomp f hf with ⟨w, hw_lt, hw_eq⟩
        have h1 := hsem w hw_lt
        cases hmw : mp w with
        | none =>
          rw [hmw] at h1
          rcases htwo f hf with ⟨t1, _, _, ht1, _⟩
          rcases hsurj' t1 with ⟨j1, hj1⟩
          have hfalse1 := h1 j1
          rw [hw_eq (i_del.succAbove j1)] at hfalse1
          change f (cls' j1) = false at hfalse1
          rw [hj1, ht1] at hfalse1
          cases hfalse1
        | some w' =>
          rw [hmw] at h1
          exact ⟨w', h1.1, fun j => by rw [h1.2 j, hw_eq (i_del.succAbove j)]⟩
      have hih := ih cls' hsurj' targets htwo hfalse hcov C' hM' hB' hcomp'
      omega

-- =====================================================================
-- SECTION 4: Upper bound circuit construction (exact N - 4 + asked.card gates)
-- =====================================================================

private def orChainAux (cur : Nat) (nextWire : Nat) : List Nat → List Gate × Nat
  | [] => ([], cur)
  | x :: rest =>
    let g : Gate := ⟨GateOp.or, [cur, x]⟩
    let res := orChainAux nextWire (nextWire + 1) rest
    (g :: res.1, res.2)

private lemma orChainAux_props (cur nextWire : Nat) (rest : List Nat)
    (hcur : cur < nextWire) (hrest : ∀ x ∈ rest, x < nextWire) :
    let res := orChainAux cur nextWire rest
    res.1.length = rest.length ∧
    res.2 < nextWire + rest.length ∧
    (∀ g ∈ res.1, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
    (∀ j < res.1.length, ∀ i ∈ (res.1.getD j ⟨GateOp.or, []⟩).inputs, i < nextWire + j) ∧
    (∀ w : List Bool, w.length = nextWire →
      (res.1.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w).getD res.2 false =
        (w.getD cur false || rest.any (fun x => w.getD x false))) := by
  induction rest generalizing cur nextWire with
  | nil =>
    dsimp only [orChainAux]
    refine ⟨rfl, by omega, by simp, by simp, fun w _ => by simp⟩
  | cons x rest ih =>
    have hx : x < nextWire := hrest x List.mem_cons_self
    have hrest' : ∀ y ∈ rest, y < nextWire + 1 := fun y hy => by
      have := hrest y (List.mem_cons_of_mem x hy); omega
    rcases ih nextWire (nextWire + 1) (by omega) hrest' with ⟨hlen, hout, hM, hB, heval⟩
    dsimp only [orChainAux]
    refine ⟨by simp [hlen], by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact ⟨rfl, rfl⟩
      · exact hM g hg
    · intro j hj i hi
      cases j with
      | zero =>
        simp only [List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> omega
      | succ j' =>
        simp only [List.length_cons] at hj
        simp only [List.getD_cons_succ] at hi
        have := hB j' (by omega) i hi
        omega
    · intro w hw
      simp only [List.foldl_cons]
      set b : Bool := GateOp.or.eval ([cur, x].map fun i => w.getD i false)
      have hb : b = (w.getD cur false || w.getD x false) := by
        dsimp only [b, GateOp.eval]; simp
      have hw1 : (w ++ [b]).length = nextWire + 1 := by simp [hw]
      rw [heval (w ++ [b]) hw1]
      have hget_last : (w ++ [b]).getD nextWire false = b := by
        rw [← hw]; simp [List.getD_eq_getElem?_getD]
      have hany2 : ∀ l : List Nat, (∀ y ∈ l, y < nextWire) →
          l.any (fun y => (w ++ [b]).getD y false) = l.any (fun y => w.getD y false) := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons y ys ihl =>
          intro hl
          have hy : y < nextWire := hl y List.mem_cons_self
          have hgy : (w ++ [b]).getD y false = w.getD y false := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : y < w.length)]
          simp only [List.any_cons, hgy, ihl (fun z hz => hl z (List.mem_cons_of_mem y hz))]
      rw [hget_last, hany2 rest (fun y hy => hrest y (List.mem_cons_of_mem x hy)), hb]
      simp [List.any_cons, Bool.or_assoc]

private def blockWires (N : Nat) (cls : Fin N → Fin 4) (t : Fin 4) : List Nat :=
  (List.finRange N).filterMap (fun i => if cls i = t then some i.val else none)

private lemma mem_blockWires (N : Nat) (cls : Fin N → Fin 4) (t : Fin 4) (k : Nat) :
    k ∈ blockWires N cls t ↔ ∃ h : k < N, cls ⟨k, h⟩ = t := by
  simp only [blockWires, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hi⟩
    split_ifs at hi with h
    injection hi with hk; subst hk; exact ⟨i.isLt, h⟩
  · rintro ⟨hk, h⟩
    exact ⟨⟨k, hk⟩, by simp [h]⟩

private lemma blockWires_len_sum (N : Nat) (cls : Fin N → Fin 4) :
    (blockWires N cls 0).length + (blockWires N cls 1).length +
    (blockWires N cls 2).length + (blockWires N cls 3).length = N := by
  have hgen : ∀ l : List (Fin N),
      (l.filterMap (fun i => if cls i = 0 then some i.val else none)).length +
      (l.filterMap (fun i => if cls i = 1 then some i.val else none)).length +
      (l.filterMap (fun i => if cls i = 2 then some i.val else none)).length +
      (l.filterMap (fun i => if cls i = 3 then some i.val else none)).length = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.filterMap_cons, List.length_cons]
      have hfin : cls a = 0 ∨ cls a = 1 ∨ cls a = 2 ∨ cls a = 3 := by omega
      rcases hfin with h | h | h | h <;> simp [h] <;> omega
  simpa [blockWires, List.length_finRange] using hgen (List.finRange N)

private def classOf (row : Fin 2 → Fin N → Bool) (i : Fin N) : Fin 4 :=
  match row 0 i, row 1 i with
  | false, false => 0
  | false, true => 1
  | true, false => 2
  | true, true => 3

private def targetOf (op : Fin 2 × Bool) (t : Fin 4) : Bool :=
  Bool.xor (if op.1 = 0 then decide (2 ≤ t.val) else decide (t.val % 2 = 1)) op.2

private def pairOf (op : Fin 2 × Bool) : Fin 4 × Fin 4 :=
  if op.1 = 0 then (if op.2 then (0, 1) else (2, 3))
  else (if op.2 then (0, 2) else (1, 3))

private lemma targetOf_eq_xor {N : Nat} (row : Fin 2 → Fin N → Bool) (o : Fin 2) (p : Bool) (i : Fin N) :
    targetOf (o, p) (classOf row i) = Bool.xor (row o i) p := by
  have ho : o = 0 ∨ o = 1 := by omega
  rcases ho with rfl | rfl <;> cases p <;>
    dsimp only [targetOf, classOf] <;>
    cases h0 : row 0 i <;> cases h1 : row 1 i <;> decide

private lemma targetOf_eq_pairOf (op : Fin 2 × Bool) (t : Fin 4) :
    targetOf op t = (decide (t = (pairOf op).1) || decide (t = (pairOf op).2)) := by
  rcases op with ⟨o, p⟩
  have ho : o = 0 ∨ o = 1 := by omega
  have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases ho with rfl | rfl <;> cases p <;> rcases ht with rfl | rfl | rfl | rfl <;> decide

private lemma targetOf_inj : Function.Injective targetOf := by
  rintro ⟨o1, p1⟩ ⟨o2, p2⟩ hab
  have ho1 : o1 = 0 ∨ o1 = 1 := by omega
  have ho2 : o2 = 0 ∨ o2 = 1 := by omega
  rcases ho1 with rfl | rfl <;> cases p1 <;> rcases ho2 with rfl | rfl <;> cases p2 <;>
    first | rfl | (exfalso; first
      | exact absurd (congrFun hab 0) (by decide)
      | exact absurd (congrFun hab 1) (by decide)
      | exact absurd (congrFun hab 2) (by decide)
      | exact absurd (congrFun hab 3) (by decide))

private lemma circuit_upper_bound (N : Nat) (row : Fin 2 → Fin N → Bool)
    (hsurj : ∀ u v : Bool, ∃ i : Fin N, row 0 i = u ∧ row 1 i = v)
    (asked : Finset (Fin 2 × Bool)) :
    ∃ C : Circuit,
      Monotone2 C ∧ ReadsBack N C ∧ C.size = N - 4 + asked.card ∧
      ∀ op ∈ asked, ∃ w < N + C.size, ∀ i : Fin N,
        (C.wires (oneHot N i)).getD w false = Bool.xor (row op.1 i) op.2 := by
  let cls : Fin N → Fin 4 := classOf row
  have hcls_surj : ∀ t : Fin 4, ∃ i : Fin N, cls i = t := by
    intro t
    fin_cases t
    · rcases hsurj false false with ⟨i, h0, h1⟩; exact ⟨i, by simp [cls, classOf, h0, h1]⟩
    · rcases hsurj false true with ⟨i, h0, h1⟩; exact ⟨i, by simp [cls, classOf, h0, h1]⟩
    · rcases hsurj true false with ⟨i, h0, h1⟩; exact ⟨i, by simp [cls, classOf, h0, h1]⟩
    · rcases hsurj true true with ⟨i, h0, h1⟩; exact ⟨i, by simp [cls, classOf, h0, h1]⟩
  have hbw_ne : ∀ t : Fin 4, (blockWires N cls t) ≠ [] := by
    intro t hemp
    rcases hcls_surj t with ⟨i, hi⟩
    have hmem : i.val ∈ blockWires N cls t := (mem_blockWires N cls t i.val).mpr ⟨i.isLt, hi⟩
    rw [hemp] at hmem; exact List.not_mem_nil hmem
  have hbw_lt : ∀ t : Fin 4, ∀ x ∈ blockWires N cls t, x < N := by
    intro t x hx
    exact ((mem_blockWires N cls t x).mp hx).1
  -- Extract head and tail for each of the 4 nonempty block lists
  have hsplit : ∀ t : Fin 4, ∃ a r, blockWires N cls t = a :: r := by
    intro t
    cases hb : blockWires N cls t with
    | nil => exact absurd hb (hbw_ne t)
    | cons a r => exact ⟨a, r, rfl⟩
  rcases hsplit 0 with ⟨a0, r0, hbw0⟩
  rcases hsplit 1 with ⟨a1, r1, hbw1⟩
  rcases hsplit 2 with ⟨a2, r2, hbw2⟩
  rcases hsplit 3 with ⟨a3, r3, hbw3⟩
  have hlen_sum := blockWires_len_sum N cls
  rw [hbw0, hbw1, hbw2, hbw3] at hlen_sum
  simp only [List.length_cons] at hlen_sum
  have hr_sum : r0.length + r1.length + r2.length + r3.length = N - 4 := by omega
  have hN_ge4 : 4 ≤ N := by omega
  -- Chain the 4 block OR-trees
  let p0 := orChainAux a0 N r0
  let p1 := orChainAux a1 (N + p0.1.length) r1
  let p2 := orChainAux a2 (N + p0.1.length + p1.1.length) r2
  let p3 := orChainAux a3 (N + p0.1.length + p1.1.length + p2.1.length) r3
  have hp0 := orChainAux_props a0 N r0
    (hbw_lt 0 a0 (by rw [hbw0]; exact List.mem_cons_self))
    (fun x hx => hbw_lt 0 x (by rw [hbw0]; exact List.mem_cons_of_mem _ hx))
  have hp1 := orChainAux_props a1 (N + p0.1.length) r1
    (by have := hbw_lt 1 a1 (by rw [hbw1]; exact List.mem_cons_self); omega)
    (fun x hx => by have := hbw_lt 1 x (by rw [hbw1]; exact List.mem_cons_of_mem _ hx); omega)
  have hp2 := orChainAux_props a2 (N + p0.1.length + p1.1.length) r2
    (by have := hbw_lt 2 a2 (by rw [hbw2]; exact List.mem_cons_self); omega)
    (fun x hx => by have := hbw_lt 2 x (by rw [hbw2]; exact List.mem_cons_of_mem _ hx); omega)
  have hp3 := orChainAux_props a3 (N + p0.1.length + p1.1.length + p2.1.length) r3
    (by have := hbw_lt 3 a3 (by rw [hbw3]; exact List.mem_cons_self); omega)
    (fun x hx => by have := hbw_lt 3 x (by rw [hbw3]; exact List.mem_cons_of_mem _ hx); omega)
  let gsBlocks : List Gate := p0.1 ++ p1.1 ++ p2.1 ++ p3.1
  have hgsB_len : gsBlocks.length = N - 4 := by
    dsimp only [gsBlocks]; simp only [List.length_append]
    rw [hp0.1, hp1.1, hp2.1, hp3.1]; omega
  let blkOut : Fin 4 → Nat := fun t => match t with | 0 => p0.2 | 1 => p1.2 | 2 => p2.2 | 3 => p3.2
  have hp0_len : p0.1.length = r0.length := hp0.1
  have hp1_len : p1.1.length = r1.length := hp1.1
  have hp2_len : p2.1.length = r2.length := hp2.1
  have hp3_len : p3.1.length = r3.length := hp3.1
  have hp0_out : p0.2 < N + p0.1.length := by have := hp0.2.1; change p0.2 < N + r0.length at this; omega
  have hp1_out : p1.2 < N + p0.1.length + p1.1.length := by have := hp1.2.1; change p1.2 < N + p0.1.length + r1.length at this; omega
  have hp2_out : p2.2 < N + p0.1.length + p1.1.length + p2.1.length := by have := hp2.2.1; change p2.2 < N + p0.1.length + p1.1.length + r2.length at this; omega
  have hp3_out : p3.2 < N + p0.1.length + p1.1.length + p2.1.length + p3.1.length := by have := hp3.2.1; change p3.2 < N + p0.1.length + p1.1.length + p2.1.length + r3.length at this; omega
  have hblkOut_lt : ∀ t : Fin 4, blkOut t < N + gsBlocks.length := by
    intro t
    have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases ht with rfl | rfl | rfl | rfl <;> dsimp only [blkOut, gsBlocks] <;> simp only [List.length_append] <;> omega
  -- Helper: evaluate a single block wire on oneHot N i
  let run : List Gate → List Bool → List Bool :=
    fun gs w => gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w
  have hrun_len : ∀ gs w, (run gs w).length = w.length + gs.length :=
    fun gs w => wires_length ⟨gs, 0⟩ w
  have hblk_eval : ∀ (t : Fin 4) (i : Fin N),
      (run gsBlocks (oneHot N i)).getD (blkOut t) false = decide (cls i = t) := by
    intro t i
    let x := oneHot N i
    have hx_len : x.length = N := oneHot_len N i
    have hany_bw : ∀ (t' : Fin 4) (a : Nat) (r : List Nat), blockWires N cls t' = a :: r →
        (x.getD a false || r.any (fun k => x.getD k false)) = decide (cls i = t') := by
      intro t' a r hbr
      have heq : (x.getD a false || r.any (fun k => x.getD k false)) =
          (blockWires N cls t').any (fun k => x.getD k false) := by rw [hbr]; rfl
      rw [heq]
      cases hdec : decide (cls i = t') with
      | true =>
        rw [List.any_eq_true]
        refine ⟨i.val, (mem_blockWires N cls t' i.val).mpr ⟨i.isLt, of_decide_eq_true hdec⟩, ?_⟩
        rw [oneHot_getD N i i.val i.isLt]; simp
      | false =>
        rw [List.any_eq_false]
        intro k hk
        rcases (mem_blockWires N cls t' k).mp hk with ⟨hkN, hclsk⟩
        rw [oneHot_getD N i k hkN]
        have hne : k ≠ i.val := by
          intro hki
          have hfin : (⟨k, hkN⟩ : Fin N) = i := Fin.ext hki
          rw [hfin] at hclsk
          have := of_decide_eq_false hdec
          exact this hclsk
        simp [hne]
    have hpre_x : ∀ (gs : List Gate) (k : Nat), k < N → (run gs x).getD k false = x.getD k false :=
      fun gs k hk => foldl_prefix_getD gs x k (by rw [hx_len]; exact hk)
    have hpre_any : ∀ (gs : List Gate) (r : List Nat), (∀ k ∈ r, k < N) →
        r.any (fun k => (run gs x).getD k false) = r.any (fun k => x.getD k false) := by
      intro gs r; induction r with
      | nil => intro _; rfl
      | cons k ks ih =>
        intro hr
        simp only [List.any_cons, hpre_x gs k (hr k List.mem_cons_self),
                   ih (fun z hz => hr z (List.mem_cons_of_mem k hz))]
    fin_cases t
    · dsimp only [blkOut, gsBlocks, run]
      rw [List.foldl_append, List.foldl_append, List.foldl_append]
      have hl0 : (run p0.1 x).length = N + p0.1.length := by rw [hrun_len, hx_len]
      have hl1 : (run p1.1 (run p0.1 x)).length = N + p0.1.length + p1.1.length := by rw [hrun_len, hl0]
      have hl2 : (run p2.1 (run p1.1 (run p0.1 x))).length = N + p0.1.length + p1.1.length + p2.1.length := by rw [hrun_len, hl1]
      change (run p3.1 (run p2.1 (run p1.1 (run p0.1 x)))).getD p0.2 false = _
      rw [foldl_prefix_getD p3.1 _ p0.2 (by omega),
          foldl_prefix_getD p2.1 _ p0.2 (by omega),
          foldl_prefix_getD p1.1 _ p0.2 (by omega)]
      rw [hp0.2.2.2.2 x hx_len]
      exact hany_bw 0 a0 r0 hbw0
    · dsimp only [blkOut, gsBlocks, run]
      rw [List.foldl_append, List.foldl_append, List.foldl_append]
      have hl0 : (run p0.1 x).length = N + p0.1.length := by rw [hrun_len, hx_len]
      have hl1 : (run p1.1 (run p0.1 x)).length = N + p0.1.length + p1.1.length := by rw [hrun_len, hl0]
      have hl2 : (run p2.1 (run p1.1 (run p0.1 x))).length = N + p0.1.length + p1.1.length + p2.1.length := by rw [hrun_len, hl1]
      change (run p3.1 (run p2.1 (run p1.1 (run p0.1 x)))).getD p1.2 false = _
      rw [foldl_prefix_getD p3.1 _ p1.2 (by omega),
          foldl_prefix_getD p2.1 _ p1.2 (by omega)]
      rw [hp1.2.2.2.2 (run p0.1 x) hl0]
      rw [hpre_x p0.1 a1 (hbw_lt 1 a1 (by rw [hbw1]; exact List.mem_cons_self)),
          hpre_any p0.1 r1 (fun k hk => hbw_lt 1 k (by rw [hbw1]; exact List.mem_cons_of_mem _ hk))]
      exact hany_bw 1 a1 r1 hbw1
    · dsimp only [blkOut, gsBlocks, run]
      rw [List.foldl_append, List.foldl_append, List.foldl_append]
      have hl0 : (run p0.1 x).length = N + p0.1.length := by rw [hrun_len, hx_len]
      have hl1 : (run p1.1 (run p0.1 x)).length = N + p0.1.length + p1.1.length := by rw [hrun_len, hl0]
      have hl2 : (run p2.1 (run p1.1 (run p0.1 x))).length = N + p0.1.length + p1.1.length + p2.1.length := by rw [hrun_len, hl1]
      change (run p3.1 (run p2.1 (run p1.1 (run p0.1 x)))).getD p2.2 false = _
      rw [foldl_prefix_getD p3.1 _ p2.2 (by omega)]
      rw [hp2.2.2.2.2 (run p1.1 (run p0.1 x)) hl1]
      have hpre01 : run p1.1 (run p0.1 x) = run (p0.1 ++ p1.1) x := by dsimp only [run]; rw [List.foldl_append]
      rw [hpre01,
          hpre_x (p0.1 ++ p1.1) a2 (hbw_lt 2 a2 (by rw [hbw2]; exact List.mem_cons_self)),
          hpre_any (p0.1 ++ p1.1) r2 (fun k hk => hbw_lt 2 k (by rw [hbw2]; exact List.mem_cons_of_mem _ hk))]
      exact hany_bw 2 a2 r2 hbw2
    · dsimp only [blkOut, gsBlocks, run]
      rw [List.foldl_append, List.foldl_append, List.foldl_append]
      have hl0 : (run p0.1 x).length = N + p0.1.length := by rw [hrun_len, hx_len]
      have hl1 : (run p1.1 (run p0.1 x)).length = N + p0.1.length + p1.1.length := by rw [hrun_len, hl0]
      have hl2 : (run p2.1 (run p1.1 (run p0.1 x))).length = N + p0.1.length + p1.1.length + p2.1.length := by rw [hrun_len, hl1]
      change (run p3.1 (run p2.1 (run p1.1 (run p0.1 x)))).getD p3.2 false = _
      rw [hp3.2.2.2.2 (run p2.1 (run p1.1 (run p0.1 x))) hl2]
      have hpre012 : run p2.1 (run p1.1 (run p0.1 x)) = run (p0.1 ++ p1.1 ++ p2.1) x := by
        dsimp only [run]; rw [List.foldl_append, List.foldl_append]
      rw [hpre012,
          hpre_x (p0.1 ++ p1.1 ++ p2.1) a3 (hbw_lt 3 a3 (by rw [hbw3]; exact List.mem_cons_self)),
          hpre_any (p0.1 ++ p1.1 ++ p2.1) r3 (fun k hk => hbw_lt 3 k (by rw [hbw3]; exact List.mem_cons_of_mem _ hk))]
      exact hany_bw 3 a3 r3 hbw3
  -- Append one binary OR gate per element of `asked.toList`
  let askedList : List (Fin 2 × Bool) := asked.toList
  let gsTop : List Gate := askedList.map (fun op => ⟨GateOp.or, [blkOut (pairOf op).1, blkOut (pairOf op).2]⟩)
  let C : Circuit := ⟨gsBlocks ++ gsTop, 0⟩
  have hC_size : C.size = N - 4 + asked.card := by
    dsimp only [C, Circuit.size, gsTop, askedList]
    rw [List.length_append, List.length_map, hgsB_len, Finset.length_toList]
  have hC_mono : Monotone2 C := by
    intro g hg
    dsimp only [C] at hg
    simp only [List.mem_append] at hg
    rcases hg with hgB | hgT
    · dsimp only [gsBlocks] at hgB
      simp only [List.mem_append] at hgB
      rcases hgB with ((h0 | h1) | h2) | h3
      · have := hp0.2.2.1 g h0; exact ⟨by simp [this.1], by omega⟩
      · have := hp1.2.2.1 g h1; exact ⟨by simp [this.1], by omega⟩
      · have := hp2.2.2.1 g h2; exact ⟨by simp [this.1], by omega⟩
      · have := hp3.2.2.1 g h3; exact ⟨by simp [this.1], by omega⟩
    · dsimp only [gsTop] at hgT
      rcases List.mem_map.mp hgT with ⟨op, _, rfl⟩
      exact ⟨by simp, by simp⟩
  have hC_back : ReadsBack N C := by
    intro j hj k hk
    dsimp only [C, Circuit.size, gateAt] at hj hk
    rw [List.length_append] at hj
    by_cases hjb : j < gsBlocks.length
    · have hget : (gsBlocks ++ gsTop).getD j ⟨GateOp.or, []⟩ = gsBlocks.getD j ⟨GateOp.or, []⟩ := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hjb]
      rw [hget] at hk
      -- Helper for getD in appended lists
      have hget_app : ∀ (l1 l2 : List Gate) (idx : Nat),
          (l1 ++ l2).getD idx ⟨GateOp.or, []⟩ =
            if idx < l1.length then l1.getD idx ⟨GateOp.or, []⟩ else l2.getD (idx - l1.length) ⟨GateOp.or, []⟩ := by
        intro l1 l2 idx
        split_ifs with h
        · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
        · simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt h)]
      dsimp only [gsBlocks] at hk hjb
      rw [hget_app] at hk
      simp only [List.length_append] at hk hjb
      split_ifs at hk with h012
      · rw [hget_app] at hk
        simp only [List.length_append] at hk
        split_ifs at hk with h01
        · rw [hget_app] at hk
          split_ifs at hk with h0
          · exact hp0.2.2.2.1 j h0 k hk
          · have := hp1.2.2.2.1 (j - p0.1.length) (by omega) k hk; omega
        · have := hp2.2.2.2.1 (j - (p0.1.length + p1.1.length)) (by omega) k hk; omega
      · have := hp3.2.2.2.1 (j - (p0.1.length + p1.1.length + p2.1.length)) (by omega) k hk; omega
    · have hge : gsBlocks.length ≤ j := Nat.le_of_not_lt hjb
      have hget : (gsBlocks ++ gsTop).getD j ⟨GateOp.or, []⟩ = gsTop.getD (j - gsBlocks.length) ⟨GateOp.or, []⟩ := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]
      rw [hget] at hk
      have hjt : j - gsBlocks.length < gsTop.length := by omega
      have hg_mem : gsTop.getD (j - gsBlocks.length) ⟨GateOp.or, []⟩ ∈ gsTop := by
        have : gsTop.getD (j - gsBlocks.length) ⟨GateOp.or, []⟩ = gsTop[j - gsBlocks.length] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjt]
        rw [this]; exact List.getElem_mem hjt
      rcases List.mem_map.mp hg_mem with ⟨op, _, hop⟩
      rw [← hop] at hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · have := hblkOut_lt (pairOf op).1; omega
      · have := hblkOut_lt (pairOf op).2; omega
  refine ⟨C, hC_mono, hC_back, hC_size, ?_⟩
  intro op hop
  have hop_list : op ∈ askedList := Finset.mem_toList.mpr hop
  rcases List.mem_iff_getElem.mp hop_list with ⟨idx, hidx, hget_op⟩
  have hj_lt : gsBlocks.length + idx < C.size := by
    simp only [C, Circuit.size, gsTop, List.length_append, List.length_map]; omega
  refine ⟨N + (gsBlocks.length + idx), by omega, fun i => ?_⟩
  rw [wires_gate_getD C N hC_back (oneHot N i) (oneHot_len N i) (gsBlocks.length + idx) hj_lt]
  have hgate_eq : gateAt C (gsBlocks.length + idx) = ⟨GateOp.or, [blkOut (pairOf op).1, blkOut (pairOf op).2]⟩ := by
    dsimp only [gateAt, C]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    dsimp only [gsTop]
    rw [List.getElem?_map, List.getElem?_eq_getElem hidx, hget_op]
    rfl
  rw [hgate_eq]
  simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
  have hwire_blk : ∀ t : Fin 4, (C.wires (oneHot N i)).getD (blkOut t) false = decide (cls i = t) := by
    intro t
    have hlenB : (run gsBlocks (oneHot N i)).length = N + gsBlocks.length := by rw [hrun_len, oneHot_len]
    have hcw : C.wires (oneHot N i) = run gsTop (run gsBlocks (oneHot N i)) := by
      dsimp only [C, Circuit.wires, run]; rw [List.foldl_append]
    rw [hcw, foldl_prefix_getD gsTop _ (blkOut t) (by rw [hlenB]; exact hblkOut_lt t)]
    exact hblk_eval t i
  rw [hwire_blk (pairOf op).1, hwire_blk (pairOf op).2, ← targetOf_eq_pairOf op (cls i)]
  exact targetOf_eq_xor row op.1 op.2 i

end PEqualNP.Outside.L_lib_2256

theorem PEqualNP.Outside.L_lib_2256 :
    ∀ (s : ℕ), 2 ≤ s → s % 2 = 0 →
      let N := 2*s^2
      ∀ H : Fin N → Fin N → Bool,
      (∀ c k, c ≠ k → 2*(Finset.univ.filter (fun i : Fin N => H i c ≠ H i k)).card = N) →
      (∀ i j, i ≠ j → 2*(Finset.univ.filter (fun c : Fin N => H i c ≠ H j c)).card = N) →
      (∃ i, ∀ c, H i c = false) → (∃ c, ∀ i, H i c = false) →
      ∀ (e : Fin N) (owner : Fin N → Fin 2) (pol : Fin N → Bool) (row : Fin 2 → Fin N → Bool),
      let kept := Finset.univ.erase e
      let asked := kept.image (fun c => (owner c, pol c))
      let pred := fun i c => Bool.xor (row (owner c) i) (pol c)
      2*(kept.sum (fun c => (Finset.univ.filter (fun i : Fin N => pred i c = H i c)).card)) =
        (N-1)*(N+2*s) →
      (∀ u v : Bool, ∃ i, row 0 i = u ∧ row 1 i = v) ∧
      (asked.card = 4 ∨ (s = 2 ∧ asked.card = 3)) ∧
      ∀ k : ℕ, (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack N C ∧
        C.size ≤ k ∧ ∀ c ∈ kept, ∃ w < N+C.size, ∀ i : Fin N,
          (C.wires (List.ofFn (fun j : Fin N => decide (j = i)))).getD w false = pred i c) ↔
        N-4+asked.card ≤ k := by
  intro s hs hs_even N H hcol hrow hi0 hc0 e owner pol row kept asked pred hmatch
  have h12 := @PEqualNP.Outside.L_lib_2256.parts_1_and_2 s hs hs_even H hcol hrow hi0 hc0 e owner pol row hmatch
  refine ⟨h12.1, h12.2, ?_⟩
  intro k
  constructor
  · rintro ⟨C, hM, hB, hsz, hcomp⟩
    let cls := PEqualNP.Outside.L_lib_2256.classOf row
    let targets := asked.image PEqualNP.Outside.L_lib_2256.targetOf
    have htargets_card : targets.card = asked.card :=
      Finset.card_image_of_injective asked PEqualNP.Outside.L_lib_2256.targetOf_inj
    have hcls_surj : ∀ t : Fin 4, ∃ i : Fin N, cls i = t := by
      intro t
      fin_cases t
      · rcases h12.1 false false with ⟨i, h0, h1⟩; exact ⟨i, by simp [cls, PEqualNP.Outside.L_lib_2256.classOf, h0, h1]⟩
      · rcases h12.1 false true with ⟨i, h0, h1⟩; exact ⟨i, by simp [cls, PEqualNP.Outside.L_lib_2256.classOf, h0, h1]⟩
      · rcases h12.1 true false with ⟨i, h0, h1⟩; exact ⟨i, by simp [cls, PEqualNP.Outside.L_lib_2256.classOf, h0, h1]⟩
      · rcases h12.1 true true with ⟨i, h0, h1⟩; exact ⟨i, by simp [cls, PEqualNP.Outside.L_lib_2256.classOf, h0, h1]⟩
    have htwo : ∀ f ∈ targets, ∃ t1 t2 : Fin 4, t1 ≠ t2 ∧ f t1 = true ∧ f t2 = true := by
      intro f hf
      rcases Finset.mem_image.mp hf with ⟨⟨o, p⟩, _, rfl⟩
      fin_cases o <;> cases p
      · exact ⟨2, 3, by decide, rfl, rfl⟩
      · exact ⟨0, 1, by decide, rfl, rfl⟩
      · exact ⟨1, 3, by decide, rfl, rfl⟩
      · exact ⟨0, 2, by decide, rfl, rfl⟩
    have hfalse : ∀ f ∈ targets, ∃ t : Fin 4, f t = false := by
      intro f hf
      rcases Finset.mem_image.mp hf with ⟨⟨o, p⟩, _, rfl⟩
      fin_cases o <;> cases p
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    have hcov : ∀ t : Fin 4, ∃ f ∈ targets, f t = true := by
      -- Since asked.card >= 3, at least one owner o has BOTH (o, false) and (o, true) in asked!
      have hcard3 : 3 ≤ asked.card := by
        rcases h12.2 with h | ⟨_, h⟩
        · have heq : asked.card = 4 := h; omega
        · have heq : asked.card = 3 := h; omega
      have hboth : (∃ o : Fin 2, (o, false) ∈ asked ∧ (o, true) ∈ asked) := by
        by_contra hno
        push Not at hno
        have hsub : asked.card ≤ 2 := by
          let p0 : Fin 2 × Bool := if ((0 : Fin 2), false) ∈ asked then (0, false) else (0, true)
          let p1 : Fin 2 × Bool := if ((1 : Fin 2), false) ∈ asked then (1, false) else (1, true)
          have hsub' : asked ⊆ {p0, p1} := by
            intro ⟨o, p⟩ hop
            have ho : o = 0 ∨ o = 1 := by omega
            rcases ho with rfl | rfl <;> cases p <;> simp only [Finset.mem_insert, Finset.mem_singleton, p0, p1]
            · left; simp [hop]
            · left; by_cases hf : ((0 : Fin 2), false) ∈ asked
              · exact absurd hop (hno 0 hf)
              · simp [hf]
            · right; simp [hop]
            · right; by_cases hf : ((1 : Fin 2), false) ∈ asked
              · exact absurd hop (hno 1 hf)
              · simp [hf]
          exact le_trans (Finset.card_le_card hsub') Finset.card_le_two
        omega
      rcases hboth with ⟨o, hof, hot⟩
      intro t
      cases hval : PEqualNP.Outside.L_lib_2256.targetOf (o, false) t with
      | true => exact ⟨_, Finset.mem_image_of_mem _ hof, hval⟩
      | false =>
        refine ⟨_, Finset.mem_image_of_mem _ hot, ?_⟩
        fin_cases o <;> fin_cases t <;> simp [PEqualNP.Outside.L_lib_2256.targetOf] at hval ⊢
    have hcomp_t : ∀ f ∈ targets, ∃ w < N + C.size, ∀ i : Fin N,
        (C.wires (PEqualNP.Outside.L_lib_2256.oneHot N i)).getD w false = f (cls i) := by
      intro f hf
      rcases Finset.mem_image.mp hf with ⟨op, hop, rfl⟩
      rcases Finset.mem_image.mp hop with ⟨c, hc_kept, hcop⟩
      rcases hcomp c hc_kept with ⟨w, hw_lt, hw_eq⟩
      refine ⟨w, hw_lt, fun i => ?_⟩
      change (C.wires (List.ofFn (fun j : Fin N => decide (j = i)))).getD w false = _
      rw [hw_eq i, ← hcop]
      exact (PEqualNP.Outside.L_lib_2256.targetOf_eq_xor row (owner c) (pol c) i).symm
    have hlb := PEqualNP.Outside.L_lib_2256.circuit_lower_bound N cls hcls_surj targets htwo hfalse hcov C hM hB hcomp_t
    rw [htargets_card] at hlb
    omega
  · intro hk
    rcases PEqualNP.Outside.L_lib_2256.circuit_upper_bound N row h12.1 asked with ⟨C, hM, hB, hsz, hcomp⟩
    refine ⟨C, hM, hB, by omega, ?_⟩
    intro c hc_kept
    have hop : (owner c, pol c) ∈ asked := Finset.mem_image_of_mem _ hc_kept
    rcases hcomp (owner c, pol c) hop with ⟨w, hw_lt, hw_eq⟩
    exact ⟨w, hw_lt, hw_eq⟩
