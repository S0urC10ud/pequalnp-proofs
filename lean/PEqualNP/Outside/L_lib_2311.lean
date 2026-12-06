import PEqualNP.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Represents
open scoped BigOperators

namespace PEqualNP.Outside.L_lib_2311

-- =========================================================================
-- SECTION 1: ZMod 2 inner product and GF(2) elementary linear algebra
-- =========================================================================

private def dot (d : Nat) (x y : Fin d → ZMod 2) : ZMod 2 :=
  ∑ j : Fin d, x j * y j

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

private lemma zmod2_ne_zero_iff (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

private lemma dot_comm (d : Nat) (x y : Fin d → ZMod 2) : dot d x y = dot d y x := by
  dsimp only [dot]
  exact Finset.sum_congr rfl (fun j _ => mul_comm (x j) (y j))

private lemma dot_zero_left (d : Nat) (y : Fin d → ZMod 2) : dot d 0 y = 0 := by
  simp [dot]

private lemma dot_zero_right (d : Nat) (x : Fin d → ZMod 2) : dot d x 0 = 0 := by
  simp [dot]

private lemma dot_add_left (d : Nat) (x1 x2 y : Fin d → ZMod 2) :
    dot d (x1 + x2) y = dot d x1 y + dot d x2 y := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma dot_add_right (d : Nat) (x y1 y2 : Fin d → ZMod 2) :
    dot d x (y1 + y2) = dot d x y1 + dot d x y2 := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma dot_smul_left (d : Nat) (c : ZMod 2) (x y : Fin d → ZMod 2) :
    dot d (c • x) y = c * dot d x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma dot_smul_right (d : Nat) (c : ZMod 2) (x y : Fin d → ZMod 2) :
    dot d x (c • y) = c * dot d x y := by
  rw [dot_comm, dot_smul_left, dot_comm]

private lemma dot_self_eq_dot_allOnes (d : Nat) (x : Fin d → ZMod 2) :
    dot d x x = dot d x (fun _ => 1) := by
  dsimp only [dot]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [zmod2_mul_self, mul_one]

private lemma dot_allOnes_self (d : Nat) :
    dot d (fun _ => 1) (fun _ => 1) = (d : ZMod 2) := by
  simp [dot]

private lemma even_iff_zmod2_zero (d : Nat) : Even d ↔ (d : ZMod 2) = 0 := by
  constructor
  · rintro ⟨k, rfl⟩
    push_cast
    exact zmod2_add_self (k : ZMod 2)
  · intro h
    have h2 : 2 ∣ d := (ZMod.natCast_eq_zero_iff d 2).mp h
    rcases h2 with ⟨k, rfl⟩
    exact ⟨k, by omega⟩

private lemma exists_dot_one {d : Nat} (v : Fin d → ZMod 2) (hv : v ≠ 0) :
    ∃ x : Fin d → ZMod 2, dot d x v = 1 := by
  have hex : ∃ j : Fin d, v j ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  rcases hex with ⟨j, hj⟩
  have hvj : v j = 1 := (zmod2_ne_zero_iff (v j)).mp hj
  refine ⟨fun i => if i = j then 1 else 0, ?_⟩
  dsimp only [dot]
  rw [Finset.sum_eq_single j]
  · simp [hvj]
  · intro b _ hbj; simp [hbj]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma dot_eq_zero_forall_imp_zero {d : Nat} (v : Fin d → ZMod 2)
    (h : ∀ x : Fin d → ZMod 2, dot d x v = 0) : v = 0 := by
  by_contra hv
  rcases exists_dot_one v hv with ⟨x, hx⟩
  rw [h x] at hx
  exact zero_ne_one hx

private lemma exists_dot_diff_avoiding {d : Nat} (hd : 2 ≤ d)
    (a1 a2 : Fin d → ZMod 2) (hne : a1 ≠ a2) (b_excl : Fin d → ZMod 2) :
    ∃ b : Fin d → ZMod 2, b ≠ b_excl ∧ dot d a1 b ≠ dot d a2 b := by
  let diff := a1 + a2
  have hdiff : diff ≠ 0 := by
    intro h0
    apply hne
    funext j
    have hj := congrFun h0 j
    dsimp only [diff, Pi.add_apply, Pi.zero_apply] at hj
    have h1 := zmod2_add_self (a2 j)
    have : a1 j + (a2 j + a2 j) = a2 j := by
      calc a1 j + (a2 j + a2 j) = (a1 j + a2 j) + a2 j := by ring
      _ = 0 + a2 j := by rw [hj]
      _ = a2 j := zero_add _
    rwa [h1, add_zero] at this
  have hex : ∃ j1 : Fin d, diff j1 = 1 := by
    by_contra hall; push Not at hall
    apply hdiff; funext j
    rcases zmod2_eq_zero_or_one (diff j) with h0 | h1
    · exact h0
    · exact absurd h1 (hall j)
  rcases hex with ⟨j1, hj1⟩
  have hex2 : ∃ j2 : Fin d, j2 ≠ j1 := by
    by_cases h0 : j1.val = 0
    · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
      have := congrArg Fin.val h; simp at this; omega
    · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
      have := congrArg Fin.val h; simp at this; omega
  rcases hex2 with ⟨j2, hj2⟩
  let b0 : Fin d → ZMod 2 := fun j => if j = j1 then 1 else 0
  let w : Fin d → ZMod 2 :=
    if diff j2 = 0 then (fun j => if j = j2 then 1 else 0)
    else (fun j => if j = j1 ∨ j = j2 then 1 else 0)
  have hb0 : dot d diff b0 = 1 := by
    dsimp only [dot, b0]
    rw [Finset.sum_eq_single j1]
    · simp [hj1]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ j1) h
  have hw_ne : w ≠ 0 := by
    intro h0
    have h := congrFun h0 j2
    dsimp only [w] at h
    split_ifs at h <;> simp at h
  have hw_dot : dot d diff w = 0 := by
    dsimp only [dot, w]
    split_ifs with h2
    · rw [Finset.sum_eq_single j2]
      · simp [h2]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ j2) h
    · have h21 : diff j2 = 1 := (zmod2_ne_zero_iff (diff j2)).mp h2
      have hsub : ∀ b ∈ Finset.univ, b ∉ ({j1, j2} : Finset (Fin d)) →
          diff b * (if b = j1 ∨ b = j2 then 1 else 0) = 0 := by
        intro b _ hb
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
        simp [hb.1, hb.2]
      rw [← Finset.sum_subset (Finset.subset_univ {j1, j2}) hsub]
      rw [Finset.sum_pair hj2.symm]
      simp [hj1, h21]
      decide
  have hne_b : b0 ≠ b0 + w := by
    intro h
    apply hw_ne
    funext j
    have hj := congrFun h j
    simp only [Pi.add_apply, Pi.zero_apply] at hj ⊢
    have h1 := zmod2_add_self (b0 j)
    have : w j = b0 j + (b0 j + w j) := by
      calc w j = 0 + w j := (zero_add _).symm
      _ = (b0 j + b0 j) + w j := by rw [h1]
      _ = b0 j + (b0 j + w j) := by ring
    rw [this, ← hj, h1]
  have hdot_neq : ∀ b : Fin d → ZMod 2, dot d diff b = 1 → dot d a1 b ≠ dot d a2 b := by
    intro b hb heq
    have h0 : dot d diff b = 0 := by
      dsimp only [diff]; rw [dot_add_left, heq, zmod2_add_self]
    rw [h0] at hb; exact zero_ne_one hb
  by_cases heq : b0 = b_excl
  · refine ⟨b0 + w, fun h => hne_b (heq.trans h.symm), hdot_neq (b0 + w) ?_⟩
    rw [dot_add_right, hb0, hw_dot, add_zero]
  · exact ⟨b0, heq, hdot_neq b0 hb0⟩

private lemma exists_two_dot {d : Nat} (v1 v2 : Fin d → ZMod 2)
    (h1 : v1 ≠ 0) (h2 : v2 ≠ 0) (hne : v1 ≠ v2) (c1 c2 : ZMod 2) :
    ∃ x : Fin d → ZMod 2, dot d x v1 = c1 ∧ dot d x v2 = c2 := by
  rcases exists_dot_one v1 h1 with ⟨x1, hx1⟩
  have hex_y2 : ∃ y2 : Fin d → ZMod 2, dot d y2 v1 = 0 ∧ dot d y2 v2 = 1 := by
    by_contra hall; push Not at hall
    have h0 : ∀ y : Fin d → ZMod 2, dot d y v1 = 0 → dot d y v2 = 0 := by
      intro y hy
      rcases zmod2_eq_zero_or_one (dot d y v2) with h | h
      · exact h
      · exact absurd h (hall y hy)
    have hcomb : ∀ x : Fin d → ZMod 2, dot d x (v2 + (dot d x1 v2) • v1) = 0 := by
      intro x
      let y := x + (dot d x v1) • x1
      have hy1 : dot d y v1 = 0 := by
        dsimp only [y]
        rw [dot_add_left, dot_smul_left, hx1, mul_one, zmod2_add_self]
      have hy2 := h0 y hy1
      dsimp only [y] at hy2
      rw [dot_add_left, dot_smul_left] at hy2
      rw [dot_add_right, dot_smul_right]
      calc dot d x v2 + dot d x1 v2 * dot d x v1
          = dot d x v2 + dot d x v1 * dot d x1 v2 := by ring
        _ = 0 := hy2
    have hlin := dot_eq_zero_forall_imp_zero _ hcomb
    rcases zmod2_eq_zero_or_one (dot d x1 v2) with h0' | h1'
    · rw [h0', zero_smul, add_zero] at hlin
      exact h2 hlin
    · rw [h1', one_smul] at hlin
      apply hne
      funext j
      have hj := congrFun hlin j
      simp only [Pi.add_apply, Pi.zero_apply] at hj
      have hself := zmod2_add_self (v2 j)
      calc v1 j = 0 + v1 j := (zero_add _).symm
        _ = (v2 j + v2 j) + v1 j := by rw [hself]
        _ = v2 j + (v2 j + v1 j) := by ring
        _ = v2 j + 0 := by rw [hj]
        _ = v2 j := add_zero _
  rcases hex_y2 with ⟨y2, hy2_1, hy2_2⟩
  let y1 := x1 + (dot d x1 v2) • y2
  have hy1_1 : dot d y1 v1 = 1 := by
    dsimp only [y1]; rw [dot_add_left, dot_smul_left, hx1, hy2_1, mul_zero, add_zero]
  have hy1_2 : dot d y1 v2 = 0 := by
    dsimp only [y1]; rw [dot_add_left, dot_smul_left, hy2_2, mul_one, zmod2_add_self]
  refine ⟨c1 • y1 + c2 • y2, ?_, ?_⟩
  · rw [dot_add_left, dot_smul_left, dot_smul_left, hy1_1, hy2_1, mul_one, mul_zero, add_zero]
  · rw [dot_add_left, dot_smul_left, dot_smul_left, hy1_2, hy2_2, mul_zero, mul_one, zero_add]

-- Hyperplane cardinality: for v ≠ 0, {x | dot x v = 0}.card = 2^(d-1)!
private lemma card_hyperplane {d : Nat} (v : Fin d → ZMod 2) (hv : v ≠ 0) :
    2 * (Finset.univ.filter (fun x : Fin d → ZMod 2 => dot d x v = 0)).card = 2 ^ d := by
  rcases exists_dot_one v hv with ⟨e, he⟩
  let H0 := Finset.univ.filter (fun x : Fin d → ZMod 2 => dot d x v = 0)
  let H1 := Finset.univ.filter (fun x : Fin d → ZMod 2 => dot d x v = 1)
  have hcard_eq : H0.card = H1.card := by
    refine Finset.card_bij (fun x _ => x + e) ?_ ?_ ?_
    · intro x hx
      simp only [H0, H1, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [dot_add_left, hx, he, zero_add]
    · intro x1 _ x2 _ h
      funext j
      have hj := congrFun h j
      simp only [Pi.add_apply] at hj
      have hself := zmod2_add_self (e j)
      calc x1 j = x1 j + 0 := (add_zero _).symm
        _ = x1 j + (e j + e j) := by rw [hself]
        _ = (x1 j + e j) + e j := by ring
        _ = (x2 j + e j) + e j := by rw [hj]
        _ = x2 j + (e j + e j) := by ring
        _ = x2 j + 0 := by rw [hself]
        _ = x2 j := add_zero _
    · intro y hy
      simp only [H0, H1, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨y + e, ?_, ?_⟩
      · rw [dot_add_left, hy, he, zmod2_add_self]
      · funext j; simp only [Pi.add_apply]
        calc y j + e j + e j = y j + (e j + e j) := by ring
          _ = y j + 0 := by rw [zmod2_add_self]
          _ = y j := add_zero _
  have hsum : H0.card + H1.card = 2 ^ d := by
    rw [← Finset.card_union_of_disjoint]
    · have hu : H0 ∪ H1 = Finset.univ := by
        ext x; simp only [H0, H1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact zmod2_eq_zero_or_one (dot d x v)
      rw [hu, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    · rw [Finset.disjoint_left]
      intro x hx0 hx1
      simp only [H0, H1, Finset.mem_filter] at hx0 hx1
      rw [hx0.2] at hx1; exact zero_ne_one hx1.2
  dsimp only [H0] at hcard_eq hsum; omega

private lemma exists_in_large_zero_free_dot_one {d : Nat} (S : Finset (Fin d → ZMod 2))
    (h0 : (0 : Fin d → ZMod 2) ∉ S) (hcard : 2 ^ d ≤ 2 * S.card)
    (v : Fin d → ZMod 2) (hv : v ≠ 0) :
    ∃ x ∈ S, dot d x v = 1 := by
  by_contra hall; push Not at hall
  let H0 := Finset.univ.filter (fun x : Fin d → ZMod 2 => dot d x v = 0)
  have hsub : insert (0 : Fin d → ZMod 2) S ⊆ H0 := by
    intro x hx
    simp only [Finset.mem_insert] at hx
    simp only [H0, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | hxS
    · exact dot_zero_left d v
    · rcases zmod2_eq_zero_or_one (dot d x v) with h | h
      · exact h
      · exact absurd h (hall x hxS)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem h0] at hle
  have hH0 := card_hyperplane v hv
  dsimp only [H0] at hle; omega


private lemma exists_dot_Q_diff_avoiding {d : Nat} (hd : 2 ≤ d)
    (Q : (Fin d → ZMod 2) → ZMod 2) (a1 a2 : Fin d → ZMod 2) (hne : a1 ≠ a2)
    (b_excl : Fin d → ZMod 2) :
    ∃ y : Fin d → ZMod 2, y ≠ b_excl ∧ dot d a1 y + Q a1 ≠ dot d a2 y + Q a2 := by
  have hv : a1 + a2 ≠ 0 := by
    intro h0; apply hne; funext j
    have hj := congrFun h0 j; simp only [Pi.add_apply, Pi.zero_apply] at hj
    have hs := zmod2_add_self (a2 j)
    calc a1 j = a1 j + (a2 j + a2 j) := by rw [hs, add_zero]
      _ = (a1 j + a2 j) + a2 j := by ring
      _ = 0 + a2 j := by rw [hj]
      _ = a2 j := zero_add _
  let c : ZMod 2 := Q a1 + Q a2
  let S : Finset (Fin d → ZMod 2) := Finset.univ.filter (fun y => dot d (a1 + a2) y = c + 1)
  have hH0 : (Finset.univ.filter (fun y => dot d (a1 + a2) y = 0)).card = 2 ^ (d - 1) := by
    have hEq : Finset.univ.filter (fun y => dot d (a1 + a2) y = 0) =
        Finset.univ.filter (fun y => dot d y (a1 + a2) = 0) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [dot_comm]
    have h2 := card_hyperplane (a1 + a2) hv
    have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
      cases d with
      | zero => omega
      | succ m => simp [pow_succ, mul_comm]
    rw [hEq]; omega
  have hScard : S.card = 2 ^ (d - 1) := by
    rcases zmod2_eq_zero_or_one (c + 1) with hc | hc
    · have hEq : S = Finset.univ.filter (fun y => dot d (a1 + a2) y = 0) := by
        ext y; simp only [S, hc, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hEq]; exact hH0
    · have hpart : S = Finset.univ \ (Finset.univ.filter (fun y => dot d (a1 + a2) y = 0)) := by
        ext y; simp only [S, hc, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact (zmod2_ne_zero_iff (dot d (a1 + a2) y)).symm
      rw [hpart, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, ZMod.card, hH0]
      have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
        cases d with
        | zero => omega
        | succ m => simp [pow_succ, mul_comm]
      omega
  have h2le : 2 ≤ S.card := by
    rw [hScard]
    have h1 : 1 ≤ d - 1 := by omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by omega) h1
  have hneS : (S.erase b_excl).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have hcard0 : (S.erase b_excl).card = 0 := by rw [he]; rfl
    have hle : S.card - 1 ≤ (S.erase b_excl).card := Finset.pred_card_le_card_erase
    omega
  rcases hneS with ⟨y, hy⟩
  have hy_ne : y ≠ b_excl := (Finset.mem_erase.mp hy).1
  have hyS : dot d (a1 + a2) y = c + 1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2
  refine ⟨y, hy_ne, ?_⟩
  intro hEq
  rw [dot_add_left] at hyS
  have h0 : dot d a1 y + dot d a2 y + c = 0 := by
    dsimp only [c]
    have hs := zmod2_add_self (dot d a2 y + Q a2)
    calc dot d a1 y + dot d a2 y + (Q a1 + Q a2)
        = (dot d a1 y + Q a1) + (dot d a2 y + Q a2) := by ring
      _ = (dot d a2 y + Q a2) + (dot d a2 y + Q a2) := by rw [hEq]
      _ = 0 := hs
  rw [hyS] at h0
  have h1 : (c + 1) + c = 1 := by
    calc (c + 1) + c = (c + c) + 1 := by ring
      _ = 0 + 1 := by rw [zmod2_add_self]
      _ = 1 := zero_add _
  rw [h1] at h0
  exact one_ne_zero h0

-- =========================================================================
-- SECTION 2: GF(2) symmetric non-degenerate bilinear form parity theorem
-- =========================================================================

-- Characteristic vector parity: for any finite-dimensional GF(2) subspace W with a
-- symmetric non-degenerate bilinear form B on W and characteristic vector c ∈ W
-- (∀ x ∈ W, B x x = B c x), we have B c c = (finrank W : ZMod 2)!
private lemma gf2_sym_form_parity {d : Nat}
    (B : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hsym : ∀ x y, B x y = B y x) :
    ∀ (m : Nat) (W : Submodule (ZMod 2) (Fin d → ZMod 2)),
      Module.finrank (ZMod 2) W = m →
      (∀ x ∈ W, (∀ y ∈ W, B x y = 0) → x = 0) →
      ∀ c ∈ W, (∀ x ∈ W, B x x = B c x) →
      B c c = (m : ZMod 2) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro W hdim hnd c hc hchar
    by_cases hm0 : m = 0
    · subst hm0
      have hW0 : W = ⊥ := Submodule.finrank_eq_zero.mp hdim
      rw [hW0] at hc
      have hc0 : c = 0 := (Submodule.mem_bot (R := ZMod 2)).mp hc
      rw [hc0]; simp
    · by_cases hex1 : ∃ v ∈ W, B v v = 1
      · -- Non-alternating step: split off v with B v v = 1!
        rcases hex1 with ⟨v, hvW, hvv⟩
        let f : W →ₗ[ZMod 2] ZMod 2 :=
          { toFun := fun x => B v x.1
            map_add' := fun x y => by simp
            map_smul' := fun r x => by simp }
        let W' : Submodule (ZMod 2) (Fin d → ZMod 2) :=
          Submodule.map W.subtype (LinearMap.ker f)
        have hmemW' : ∀ x, x ∈ W' ↔ x ∈ W ∧ B v x = 0 := by
          intro x; constructor
          · rintro ⟨⟨y, hyW⟩, hyker, rfl⟩
            exact ⟨hyW, LinearMap.mem_ker.mp hyker⟩
          · rintro ⟨hxW, hvx⟩
            exact ⟨⟨x, hxW⟩, LinearMap.mem_ker.mpr hvx, rfl⟩
        have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker f) + 1 = m := by
          have hrn := LinearMap.finrank_range_add_finrank_ker f
          have hsurj : LinearMap.range f = ⊤ := by
            rw [Submodule.eq_top_iff']
            intro a
            refine ⟨⟨a • v, W.smul_mem a hvW⟩, ?_⟩
            dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
            rw [map_smul, smul_eq_mul, hvv, mul_one]
          rw [hsurj, finrank_top, Module.finrank_self, hdim] at hrn
          omega
        have hW'_dim : Module.finrank (ZMod 2) W' = m - 1 := by
          have hinj : Function.Injective W.subtype := Subtype.val_injective
          have heq := (Submodule.equivMapOfInjective W.subtype hinj (LinearMap.ker f)).finrank_eq
          dsimp only [W']
          rw [← heq]; omega
        have hW'_nd : ∀ x ∈ W', (∀ y ∈ W', B x y = 0) → x = 0 := by
          intro x hxW' hxy
          rcases (hmemW' x).mp hxW' with ⟨hxW, hvx⟩
          refine hnd x hxW (fun y hyW => ?_)
          let y' := y + (B v y) • v
          have hy'W' : y' ∈ W' := (hmemW' y').mpr ⟨W.add_mem hyW (W.smul_mem _ hvW), by
            dsimp only [y']; rw [map_add, map_smul, smul_eq_mul, hvv, mul_one, zmod2_add_self]⟩
          have h1 := hxy y' hy'W'
          dsimp only [y'] at h1
          rw [map_add, map_smul, smul_eq_mul, hsym x v, hvx, mul_zero, add_zero] at h1
          exact h1
        let c' := c + v
        have hc'W' : c' ∈ W' := (hmemW' c').mpr ⟨W.add_mem hc hvW, by
          dsimp only [c']; rw [map_add, hsym v c, ← hchar v hvW, hvv, zmod2_add_self]⟩
        have hc'_char : ∀ x ∈ W', B x x = B c' x := by
          intro x hxW'
          rcases (hmemW' x).mp hxW' with ⟨hxW, hvx⟩
          dsimp only [c']
          rw [map_add, LinearMap.add_apply, hchar x hxW, hvx, add_zero]
        have hih := ih (m - 1) (by omega) W' hW'_dim hW'_nd c' hc'W' hc'_char
        have hc_eq : c = c' + v := by
          dsimp only [c']
          funext j; simp only [Pi.add_apply]
          calc c j = c j + 0 := (add_zero _).symm
            _ = c j + (v j + v j) := by rw [zmod2_add_self]
            _ = (c j + v j) + v j := by ring
        have hvc' : B v c' = 0 := ((hmemW' c').mp hc'W').2
        have hBcc : B c c = B c' c' + B v v := by
          calc B c c = B (c' + v) (c' + v) := by rw [hc_eq]
            _ = (B c' + B v) (c' + v) := by rw [map_add B c' v]
            _ = B c' (c' + v) + B v (c' + v) := LinearMap.add_apply _ _ _
            _ = (B c' c' + B c' v) + (B v c' + B v v) := by rw [map_add (B c') c' v, map_add (B v) c' v]
            _ = B c' c' + B v v := by rw [hsym c' v, hvc']; ring
        rw [hBcc, hvv, hih]
        have hm1 : (m - 1 : Nat) + 1 = m := by omega
        calc ((m - 1 : Nat) : ZMod 2) + 1 = (((m - 1 : Nat) + 1 : Nat) : ZMod 2) := by push_cast; rfl
          _ = (m : ZMod 2) := by rw [hm1]
      · -- Alternating step: B x x = 0 for all x ∈ W! Split off a hyperbolic pair (v, u)!
        push Not at hex1
        have halt : ∀ x ∈ W, B x x = 0 := by
          intro x hxW
          rcases zmod2_eq_zero_or_one (B x x) with h0 | h1
          · exact h0
          · exact absurd h1 (hex1 x hxW)
        have hc0 : c = 0 := hnd c hc (fun y hyW => by rw [← hchar y hyW, halt y hyW])
        have hWne : W ≠ ⊥ := fun h => hm0 (by rw [← hdim, h, finrank_bot])
        rcases Submodule.exists_mem_ne_zero_of_ne_bot hWne with ⟨v, hvW, hv0⟩
        have hex_u : ∃ u ∈ W, B v u = 1 := by
          by_contra hno; push Not at hno
          apply hv0
          refine hnd v hvW (fun y hyW => ?_)
          rcases zmod2_eq_zero_or_one (B v y) with h0 | h1
          · exact h0
          · exact absurd h1 (hno y hyW)
        rcases hex_u with ⟨u, huW, hvu⟩
        let f : W →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
          { toFun := fun x => (B v x.1, B u x.1)
            map_add' := fun x y => by simp
            map_smul' := fun r x => by simp }
        let W' : Submodule (ZMod 2) (Fin d → ZMod 2) :=
          Submodule.map W.subtype (LinearMap.ker f)
        have hmemW' : ∀ x, x ∈ W' ↔ x ∈ W ∧ B v x = 0 ∧ B u x = 0 := by
          intro x; constructor
          · rintro ⟨⟨y, hyW⟩, hyker, rfl⟩
            have := LinearMap.mem_ker.mp hyker
            exact ⟨hyW, congrArg Prod.fst this, congrArg Prod.snd this⟩
          · rintro ⟨hxW, hvx, hux⟩
            exact ⟨⟨x, hxW⟩, LinearMap.mem_ker.mpr (Prod.ext hvx hux), rfl⟩
        have hsurj : LinearMap.range f = ⊤ := by
          rw [Submodule.eq_top_iff']
          rintro ⟨a, b⟩
          refine ⟨⟨b • v + a • u, W.add_mem (W.smul_mem b hvW) (W.smul_mem a huW)⟩, ?_⟩
          dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
          apply Prod.ext
          · simp only [map_add, map_smul, smul_eq_mul, halt v hvW, hvu, mul_zero, mul_one, zero_add]
          · simp only [map_add, map_smul, smul_eq_mul, hsym u v, hvu, halt u huW, mul_one, mul_zero, add_zero]
        have hrn := LinearMap.finrank_range_add_finrank_ker f
        rw [hsurj, finrank_top, Module.finrank_prod, Module.finrank_self, hdim] at hrn
        have hm2 : 2 ≤ m := by omega
        have hW'_dim : Module.finrank (ZMod 2) W' = m - 2 := by
          have hinj : Function.Injective W.subtype := Subtype.val_injective
          have heq := (Submodule.equivMapOfInjective W.subtype hinj (LinearMap.ker f)).finrank_eq
          dsimp only [W']
          rw [← heq]; omega
        have hW'_nd : ∀ x ∈ W', (∀ y ∈ W', B x y = 0) → x = 0 := by
          intro x hxW' hxy
          rcases (hmemW' x).mp hxW' with ⟨hxW, hvx, hux⟩
          refine hnd x hxW (fun y hyW => ?_)
          let y' := y + (B u y) • v + (B v y) • u
          have hy'W' : y' ∈ W' := (hmemW' y').mpr ⟨
            W.add_mem (W.add_mem hyW (W.smul_mem _ hvW)) (W.smul_mem _ huW),
            by dsimp only [y']; rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
                 halt v hvW, hvu, mul_zero, mul_one, add_zero, zmod2_add_self],
            by dsimp only [y']; rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
                 hsym u v, hvu, halt u huW, mul_one, mul_zero, add_zero, zmod2_add_self]⟩
          have h1 := hxy y' hy'W'
          dsimp only [y'] at h1
          rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
              hsym x v, hvx, hsym x u, hux, mul_zero, mul_zero, add_zero, add_zero] at h1
          exact h1
        have hih := ih (m - 2) (by omega) W' hW'_dim hW'_nd 0 W'.zero_mem
          (fun x hx => by simp [halt x ((hmemW' x).mp hx).1])
        rw [hc0]; simp only [map_zero, LinearMap.zero_apply] at hih ⊢
        have hm_eq : (m - 2 : Nat) + 2 = m := by omega
        calc (0 : ZMod 2) = ((m - 2 : Nat) : ZMod 2) := hih
          _ = ((m - 2 : Nat) : ZMod 2) + (2 : ZMod 2) := by
                have h2 : (2 : ZMod 2) = 0 := by decide
                rw [h2, add_zero]
          _ = (((m - 2 : Nat) + 2 : Nat) : ZMod 2) := by push_cast; rfl
          _ = (m : ZMod 2) := by rw [hm_eq]

-- Extract a linear basis of (Fin d → ZMod 2) inside any zero-free set S with 2*S.card >= 2^d!
private lemma large_zero_free_span_eq_top {d : Nat} (S : Finset (Fin d → ZMod 2))
    (h0 : (0 : Fin d → ZMod 2) ∉ S) (hcard : 2 ^ d ≤ 2 * S.card) :
    Submodule.span (ZMod 2) (S : Set (Fin d → ZMod 2)) = ⊤ := by
  classical
  by_contra hne
  let W := Submodule.span (ZMod 2) (S : Set (Fin d → ZMod 2))
  have hlt : Module.finrank (ZMod 2) W < d := by
    have hle := Submodule.finrank_le W
    rw [Module.finrank_fin_fun] at hle
    by_contra hge
    have heq : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) (Fin d → ZMod 2) := by
      rw [Module.finrank_fin_fun]; omega
    exact hne (Submodule.eq_top_of_finrank_eq heq)
  have hcardW : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := W)
    simpa [ZMod.card] using h
  have hpow_le : 2 * 2 ^ Module.finrank (ZMod 2) W ≤ 2 ^ d := by
    have : 2 ^ (Module.finrank (ZMod 2) W + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ'] at this; exact this
  have hsub : insert (0 : Fin d → ZMod 2) S ⊆ (W : Set (Fin d → ZMod 2)).toFinset := by
    intro x hx
    rw [Set.mem_toFinset]
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | hxS
    · exact W.zero_mem
    · exact Submodule.subset_span hxS
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem h0] at hle
  have htofin : (W : Set (Fin d → ZMod 2)).toFinset.card = Fintype.card W := by
    rw [Set.toFinset_card]; exact Fintype.card_congr (Equiv.refl _)
  rw [htofin, hcardW] at hle
  omega

-- Core algebraic consequence of a large symmetric matching!

-- =========================================================================
-- SECTION 2B: Matching forces p & parity for N <= 2*g (L-lib-2311)
-- =========================================================================

private lemma matching_forces_p_parity {d : Nat} (_hd : 2 ≤ d)
    (Q : (Fin d → ZMod 2) → ZMod 2) (α β : Fin d → ZMod 2) (S : Finset (Fin d → ZMod 2))
    (hα_not : α ∉ S) (hcard : 2 ^ d ≤ 2 * S.card)
    (φ : (Fin d → ZMod 2) → (Fin d → ZMod 2))
    (hβ_not : ∀ a ∈ S, φ a ≠ β)
    (hinj : Set.InjOn φ (S : Set (Fin d → ZMod 2)))
    (h1 : ∀ a ∈ S,
      dot d a β + Q a = dot d α (φ a) + Q α ∧
      dot d a β + Q a = dot d a (φ a) + Q a)
    (h2 : ∀ a1 ∈ S, ∀ a2 ∈ S,
      dot d a1 (φ a2) + Q a1 = dot d a2 (φ a1) + Q a2) :
    ∃ p : Fin d → ZMod 2,
      ((α = 0 ∧ p = 0 ∧ Even d) ∨ (α ≠ 0 ∧ p ≠ 0 ∧ dot d α p = (d : ZMod 2))) ∧
      S.card < (Finset.univ.filter (fun x : Fin d → ZMod 2 =>
        Q x + Q α = dot d (β + p) (x + α))).card := by
  let S' : Finset (Fin d → ZMod 2) := S.image (fun a => a + α)
  let ψ : (Fin d → ZMod 2) → (Fin d → ZMod 2) := fun x => φ (x + α) + β
  have hadd_inv : ∀ x : Fin d → ZMod 2, (x + α) + α = x := fun x => by
    funext j; simp only [Pi.add_apply]
    calc x j + α j + α j = x j + (α j + α j) := by ring
      _ = x j + 0 := by rw [zmod2_add_self]
      _ = x j := add_zero _
  have hS'_mem : ∀ x, x ∈ S' ↔ x + α ∈ S := by
    intro x; simp only [S', Finset.mem_image]; constructor
    · rintro ⟨a, ha, rfl⟩; rwa [hadd_inv]
    · intro h; exact ⟨x + α, h, hadd_inv x⟩
  have hS'_card : S'.card = S.card := by
    refine Finset.card_image_of_injective S (fun a1 a2 h => ?_)
    have := congrArg (fun z => z + α) h
    simpa [hadd_inv] using this
  have h0_not_S' : (0 : Fin d → ZMod 2) ∉ S' := by
    rw [hS'_mem, zero_add]; exact hα_not
  have hQ_eq : ∀ a ∈ S, Q a + Q α = dot d (a + α) β + dot d α (φ a + β) := by
    intro a ha
    have h1a := (h1 a ha).1
    rw [dot_add_left, dot_add_right]
    have h0 : dot d a β + Q a + (dot d α (φ a) + Q α) = 0 := by
      rw [h1a]; exact zmod2_add_self _
    have hs1 := zmod2_add_self (dot d α β)
    have hs2 := zmod2_add_self (dot d a β)
    have hs3 := zmod2_add_self (dot d α (φ a))
    calc Q a + Q α
        = (dot d a β + Q a + (dot d α (φ a) + Q α)) + (dot d a β + dot d α (φ a)) + (dot d α β + dot d α β) := by
            calc Q a + Q α = Q a + Q α + (dot d a β + dot d a β) + (dot d α (φ a) + dot d α (φ a)) + (dot d α β + dot d α β) := by
                  rw [hs2, hs3, hs1]; ring
              _ = (dot d a β + Q a + (dot d α (φ a) + Q α)) + (dot d a β + dot d α (φ a)) + (dot d α β + dot d α β) := by ring
      _ = 0 + (dot d a β + dot d α (φ a)) + (dot d α β + dot d α β) := by rw [h0]
      _ = dot d a β + dot d α β + (dot d α (φ a) + dot d α β) := by ring
  have hψ_sym : ∀ x ∈ S', ∀ y ∈ S', dot d x (ψ y) = dot d y (ψ x) := by
    intro x hx y hy
    have hstep : ∀ a1 a2 : Fin d → ZMod 2, a1 ∈ S → a2 ∈ S →
        dot d (a1 + α) (φ a2 + β) = dot d (a2 + α) (φ a1 + β) := by
      intro a1 a2 ha1 ha2
      have h1a1 := (h1 a1 ha1).1
      have h1a2 := (h1 a2 ha2).1
      have h12 := h2 a1 ha1 a2 ha2
      have hd1 : dot d a1 β + dot d α (φ a1) = Q a1 + Q α := by
        have h0 : dot d a1 β + Q a1 + (dot d α (φ a1) + Q α) = 0 := by rw [h1a1]; exact zmod2_add_self _
        calc dot d a1 β + dot d α (φ a1)
            = (dot d a1 β + Q a1 + (dot d α (φ a1) + Q α)) + (Q a1 + Q α) := by
                have s1 := zmod2_add_self (Q a1); have s2 := zmod2_add_self (Q α)
                calc dot d a1 β + dot d α (φ a1)
                    = dot d a1 β + dot d α (φ a1) + (Q a1 + Q a1) + (Q α + Q α) := by rw [s1, s2]; ring
                  _ = dot d a1 β + Q a1 + (dot d α (φ a1) + Q α) + (Q a1 + Q α) := by ring
          _ = 0 + (Q a1 + Q α) := by rw [h0]
          _ = Q a1 + Q α := zero_add _
      have hd2 : dot d a2 β + dot d α (φ a2) = Q a2 + Q α := by
        have h0 : dot d a2 β + Q a2 + (dot d α (φ a2) + Q α) = 0 := by rw [h1a2]; exact zmod2_add_self _
        calc dot d a2 β + dot d α (φ a2)
            = (dot d a2 β + Q a2 + (dot d α (φ a2) + Q α)) + (Q a2 + Q α) := by
                have s1 := zmod2_add_self (Q a2); have s2 := zmod2_add_self (Q α)
                calc dot d a2 β + dot d α (φ a2)
                    = dot d a2 β + dot d α (φ a2) + (Q a2 + Q a2) + (Q α + Q α) := by rw [s1, s2]; ring
                  _ = dot d a2 β + Q a2 + (dot d α (φ a2) + Q α) + (Q a2 + Q α) := by ring
          _ = 0 + (Q a2 + Q α) := by rw [h0]
          _ = Q a2 + Q α := zero_add _
      have hdiff0 : dot d (a1 + α) (φ a2 + β) + dot d (a2 + α) (φ a1 + β) = 0 := by
        rw [dot_add_right, dot_add_right, dot_add_left, dot_add_left, dot_add_left, dot_add_left]
        have hs0 : dot d a1 (φ a2) + Q a1 + (dot d a2 (φ a1) + Q a2) = 0 := by rw [h12]; exact zmod2_add_self _
        have sαβ := zmod2_add_self (dot d α β)
        have sQα := zmod2_add_self (Q α)
        calc (dot d a1 (φ a2) + dot d α (φ a2) + (dot d a1 β + dot d α β)) +
             (dot d a2 (φ a1) + dot d α (φ a1) + (dot d a2 β + dot d α β))
            = (dot d a1 (φ a2) + dot d a2 (φ a1)) + (dot d a1 β + dot d α (φ a1)) +
              (dot d a2 β + dot d α (φ a2)) + (dot d α β + dot d α β) := by ring
          _ = (dot d a1 (φ a2) + dot d a2 (φ a1)) + (Q a1 + Q α) + (Q a2 + Q α) + 0 := by
                rw [hd1, hd2, sαβ]
          _ = (dot d a1 (φ a2) + Q a1 + (dot d a2 (φ a1) + Q a2)) + (Q α + Q α) := by ring
          _ = 0 + 0 := by rw [hs0, sQα]
          _ = 0 := add_zero _
      have hs := zmod2_add_self (dot d (a2 + α) (φ a1 + β))
      calc dot d (a1 + α) (φ a2 + β)
          = dot d (a1 + α) (φ a2 + β) + (dot d (a2 + α) (φ a1 + β) + dot d (a2 + α) (φ a1 + β)) := by
              rw [hs, add_zero]
        _ = (dot d (a1 + α) (φ a2 + β) + dot d (a2 + α) (φ a1 + β)) + dot d (a2 + α) (φ a1 + β) := by ring
        _ = 0 + dot d (a2 + α) (φ a1 + β) := by rw [hdiff0]
        _ = dot d (a2 + α) (φ a1 + β) := zero_add _
    have hres := hstep (x + α) (y + α) ((hS'_mem x).mp hx) ((hS'_mem y).mp hy)
    simpa only [ψ, hadd_inv] using hres
  have hψ_diag : ∀ x ∈ S', dot d x (ψ x) = dot d α (ψ x) := by
    intro x hx
    have ha : x + α ∈ S := (hS'_mem x).mp hx
    have h1a := add_right_cancel (h1 (x + α) ha).2
    have h0 : dot d (x + α) (ψ x) = 0 := by
      dsimp only [ψ]
      rw [dot_add_right, ← h1a, zmod2_add_self]
    rw [dot_add_left] at h0
    have hs := zmod2_add_self (dot d α (ψ x))
    calc dot d x (ψ x) = dot d x (ψ x) + (dot d α (ψ x) + dot d α (ψ x)) := by rw [hs, add_zero]
      _ = (dot d x (ψ x) + dot d α (ψ x)) + dot d α (ψ x) := by ring
      _ = 0 + dot d α (ψ x) := by rw [h0]
      _ = dot d α (ψ x) := zero_add _
  have hspan : Submodule.span (ZMod 2) (S' : Set (Fin d → ZMod 2)) = ⊤ :=
    large_zero_free_span_eq_top S' h0_not_S' (by rw [hS'_card]; exact hcard)
  have hgen : ∃ (e : Fin d → (Fin d → ZMod 2)), (∀ i, e i ∈ S') ∧
      LinearIndependent (ZMod 2) e ∧ Submodule.span (ZMod 2) (Set.range e) = ⊤ := by
    rcases exists_linearIndependent (ZMod 2) (S' : Set (Fin d → ZMod 2)) with ⟨t, ht_sub, ht_sp, ht_li⟩
    rw [hspan] at ht_sp
    haveI : Fintype t := Set.Finite.fintype (S'.finite_toSet.subset ht_sub)
    let b := Module.Basis.mk ht_li (le_of_eq (by rw [Subtype.range_coe]; exact ht_sp.symm))
    have hcard_t : Fintype.card t = d := by
      have h1' := Module.finrank_eq_card_basis b
      rw [Module.finrank_fin_fun] at h1'
      exact h1'.symm
    let eqv : Fin d ≃ t := (Fintype.equivFinOfCardEq hcard_t).symm
    refine ⟨fun i => (eqv i).1, fun i => ht_sub (eqv i).2, ?_, ?_⟩
    · exact ht_li.comp eqv eqv.injective
    · have hrg : Set.range (fun i => (eqv i).1) = t := by
        ext x; constructor
        · rintro ⟨i, rfl⟩; exact (eqv i).2
        · intro hx; exact ⟨eqv.symm ⟨x, hx⟩, by simp⟩
      rw [hrg]; exact ht_sp
  rcases hgen with ⟨e, heS', he_li, he_sp⟩
  let b := Module.Basis.mk he_li (le_of_eq he_sp.symm)
  let A : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) := b.constr (ZMod 2) (fun i => ψ (e i))
  have hAe : ∀ i : Fin d, A (e i) = ψ (e i) := fun i => by
    have hbi : b i = e i := Module.Basis.mk_apply he_li _ i
    dsimp only [A]; conv_lhs => rw [← hbi]
    exact Module.Basis.constr_basis b (ZMod 2) (fun k => ψ (e k)) i
  have hA_sym : ∀ u w : Fin d → ZMod 2, dot d u (A w) = dot d w (A u) := by
    intro u
    have hbasis : ∀ i j : Fin d, dot d (e i) (A (e j)) = dot d (e j) (A (e i)) := by
      intro i j; rw [hAe i, hAe j]; exact hψ_sym (e i) (heS' i) (e j) (heS' j)
    have hu_span : ∀ w : Fin d → ZMod 2,
        (∀ i : Fin d, dot d (e i) (A w) = dot d w (A (e i))) → dot d u (A w) = dot d w (A u) := by
      intro w hw
      have hu_mem : u ∈ Submodule.span (ZMod 2) (Set.range e) := by rw [he_sp]; trivial
      induction hu_mem using Submodule.span_induction with
      | mem x hx => rcases hx with ⟨i, rfl⟩; exact hw i
      | zero => simp [dot]
      | add x1 x2 _ _ ih1 ih2 =>
        calc dot d (x1 + x2) (A w) = dot d x1 (A w) + dot d x2 (A w) := dot_add_left _ _ _ _
          _ = dot d w (A x1) + dot d w (A x2) := by rw [ih1, ih2]
          _ = dot d w (A (x1 + x2)) := by rw [map_add, dot_add_right]
      | smul c x _ ih =>
        calc dot d (c • x) (A w) = c * dot d x (A w) := dot_smul_left _ _ _ _
          _ = c * dot d w (A x) := by rw [ih]
          _ = dot d w (A (c • x)) := by rw [map_smul, dot_smul_right]
    intro w
    refine hu_span w (fun i => ?_)
    have hw_mem : w ∈ Submodule.span (ZMod 2) (Set.range e) := by rw [he_sp]; trivial
    induction hw_mem using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨j, rfl⟩; exact hbasis i j
    | zero => simp [dot]
    | add x1 x2 _ _ ih1 ih2 =>
      calc dot d (e i) (A (x1 + x2)) = dot d (e i) (A x1) + dot d (e i) (A x2) := by rw [map_add, dot_add_right]
        _ = dot d x1 (A (e i)) + dot d x2 (A (e i)) := by rw [ih1, ih2]
        _ = dot d (x1 + x2) (A (e i)) := (dot_add_left _ _ _ _).symm
    | smul c x _ ih =>
      calc dot d (e i) (A (c • x)) = c * dot d (e i) (A x) := by rw [map_smul, dot_smul_right]
        _ = c * dot d x (A (e i)) := by rw [ih]
        _ = dot d (c • x) (A (e i)) := (dot_smul_left _ _ _ _).symm
  have hA_eq_ψ : ∀ x ∈ S', A x = ψ x := by
    intro x hx
    have hdiff0 : ∀ w : Fin d → ZMod 2, dot d w (A x + ψ x) = 0 := by
      intro w
      have hw_mem : w ∈ Submodule.span (ZMod 2) (Set.range e) := by rw [he_sp]; trivial
      induction hw_mem using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨i, rfl⟩
        rw [dot_add_right, hA_sym (e i) x, hAe i, hψ_sym x hx (e i) (heS' i), dot_comm, zmod2_add_self]
      | zero => exact dot_zero_left d _
      | add y1 y2 _ _ ih1 ih2 => rw [dot_add_left, ih1, ih2, add_zero]
      | smul c y _ ih => rw [dot_smul_left, ih, mul_zero]
    have hz := dot_eq_zero_forall_imp_zero _ hdiff0
    funext j
    have hj := congrFun hz j
    simp only [Pi.add_apply, Pi.zero_apply] at hj
    have hself := zmod2_add_self (ψ x j)
    calc A x j = A x j + (ψ x j + ψ x j) := by rw [hself, add_zero]
      _ = (A x j + ψ x j) + ψ x j := by ring
      _ = 0 + ψ x j := by rw [hj]
      _ = ψ x j := zero_add _
  have hA_inj : ∀ u : Fin d → ZMod 2, A u = 0 → u = 0 := by
    intro u hu
    by_contra hu0
    let T' : Finset (Fin d → ZMod 2) := S'.image ψ
    have h0_not_T' : (0 : Fin d → ZMod 2) ∉ T' := by
      simp only [T', Finset.mem_image, not_exists, not_and]
      intro x hx h0'
      have ha : x + α ∈ S := (hS'_mem x).mp hx
      apply hβ_not (x + α) ha
      funext j
      have hj := congrFun h0' j
      dsimp only [ψ] at hj; simp only [Pi.add_apply, Pi.zero_apply] at hj
      have hself := zmod2_add_self (β j)
      calc φ (x + α) j = φ (x + α) j + (β j + β j) := by rw [hself, add_zero]
        _ = (φ (x + α) j + β j) + β j := by ring
        _ = 0 + β j := by rw [hj]
        _ = β j := zero_add _
    have hT'_card : T'.card = S.card := by
      rw [← hS'_card]
      refine Finset.card_image_of_injOn (fun x1 hx1 x2 hx2 h => ?_)
      have ha1 : x1 + α ∈ S := (hS'_mem x1).mp hx1
      have ha2 : x2 + α ∈ S := (hS'_mem x2).mp hx2
      have hφ : φ (x1 + α) = φ (x2 + α) := by
        funext j; have hj := congrFun h j; dsimp only [ψ] at hj; simp only [Pi.add_apply] at hj
        have hself := zmod2_add_self (β j)
        calc φ (x1 + α) j = φ (x1 + α) j + (β j + β j) := by rw [hself, add_zero]
          _ = (φ (x1 + α) j + β j) + β j := by ring
          _ = (φ (x2 + α) j + β j) + β j := by rw [hj]
          _ = φ (x2 + α) j + (β j + β j) := by ring
          _ = φ (x2 + α) j := by rw [hself, add_zero]
      have ha_eq := hinj ha1 ha2 hφ
      have := congrArg (fun z => z + α) ha_eq
      simpa [hadd_inv] using this
    rcases exists_in_large_zero_free_dot_one T' h0_not_T' (by rw [hT'_card]; exact hcard) u hu0 with ⟨y, hyT', hy1⟩
    rcases Finset.mem_image.mp hyT' with ⟨x, hxS', rfl⟩
    rw [← hA_eq_ψ x hxS', dot_comm, hA_sym u x, hu, dot_zero_right] at hy1
    exact zero_ne_one hy1
  have hchar : ∀ w : Fin d → ZMod 2, dot d w (A w) = dot d α (A w) := by
    intro w
    have hw_mem : w ∈ Submodule.span (ZMod 2) (Set.range e) := by rw [he_sp]; trivial
    induction hw_mem using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩
      rw [hAe i]; exact hψ_diag (e i) (heS' i)
    | zero => simp [dot]
    | add x1 x2 _ _ ih1 ih2 =>
      rw [map_add, dot_add_left, dot_add_right, dot_add_right, dot_add_right, ih1, ih2, hA_sym x2 x1]
      calc dot d α (A x1) + dot d x1 (A x2) + (dot d x1 (A x2) + dot d α (A x2))
          = dot d α (A x1) + (dot d x1 (A x2) + dot d x1 (A x2)) + dot d α (A x2) := by ring
        _ = dot d α (A x1) + 0 + dot d α (A x2) := by rw [zmod2_add_self]
        _ = dot d α (A x1) + dot d α (A x2) := by ring
    | smul c x _ ih =>
      rw [map_smul, dot_smul_left, dot_smul_right, dot_smul_right, ← mul_assoc, zmod2_mul_self, ih]
  let B : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x =>
        { toFun := fun y => dot d x (A y)
          map_add' := fun y1 y2 => by rw [map_add, dot_add_right]
          map_smul' := fun r y => by rw [map_smul, dot_smul_right]; rfl }
      map_add' := fun x1 x2 => LinearMap.ext (fun y => dot_add_left d x1 x2 (A y))
      map_smul' := fun r x => LinearMap.ext (fun y => dot_smul_left d r x (A y)) }
  have hB_nd : ∀ x ∈ (⊤ : Submodule (ZMod 2) (Fin d → ZMod 2)),
      (∀ y ∈ (⊤ : Submodule (ZMod 2) (Fin d → ZMod 2)), B x y = 0) → x = 0 := by
    intro x _ hxy
    have hAx0 : A x = 0 := dot_eq_zero_forall_imp_zero (A x) (fun y => by
      have := hxy y trivial; dsimp only [B, LinearMap.coe_mk, AddHom.coe_mk] at this
      rw [hA_sym y x]; exact this)
    exact hA_inj x hAx0
  have hdim_top : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin d → ZMod 2)) = d := by
    rw [finrank_top, Module.finrank_fin_fun]
  have hpar := gf2_sym_form_parity B (fun x y => hA_sym x y) d ⊤ hdim_top hB_nd α trivial (fun x _ => hchar x)
  dsimp only [B, LinearMap.coe_mk, AddHom.coe_mk] at hpar
  let p : Fin d → ZMod 2 := A α
  refine ⟨p, ?_, ?_⟩
  · by_cases hα0 : α = 0
    · left
      have hp0 : p = 0 := by dsimp only [p]; rw [hα0, map_zero]
      have hd0 : (d : ZMod 2) = 0 := by
        have hpar' := hpar; rw [hα0, dot_zero_left] at hpar'; exact hpar'.symm
      exact ⟨hα0, hp0, (even_iff_zmod2_zero d).mpr hd0⟩
    · right
      have hp0 : p ≠ 0 := fun hp => hα0 (hA_inj α hp)
      exact ⟨hα0, hp0, hpar⟩
  · have hsub : insert α S ⊆ Finset.univ.filter (fun x : Fin d → ZMod 2 =>
        Q x + Q α = dot d (β + p) (x + α)) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · have hxx : x + x = 0 := funext (fun j => zmod2_add_self (x j))
        rw [hxx, dot_zero_right, zmod2_add_self]
      · have hxS' : x + α ∈ S' := (hS'_mem (x + α)).mpr (by rwa [hadd_inv])
        have hAx : A (x + α) = φ x + β := by
          have := hA_eq_ψ (x + α) hxS'; dsimp only [ψ] at this; rwa [hadd_inv] at this
        dsimp only [p]
        rw [hQ_eq x hxS, ← hAx, hA_sym α (x + α), dot_add_left d β (A α) (x + α), dot_comm d β (x + α), dot_comm d (A α) (x + α)]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hα_not] at hle
    omega

-- =========================================================================
-- SECTION 2C: Existence of symmetric invertible A with A α = p, diag(A) = p
-- =========================================================================

private def symp (m : Nat) (hm : Even m) (x y : Fin m → ZMod 2) : ZMod 2 :=
  ∑ t : Fin (m / 2),
    (x ⟨2 * t.val, by rcases hm with ⟨r, hr⟩; omega⟩ *
     y ⟨2 * t.val + 1, by rcases hm with ⟨r, hr⟩; omega⟩ +
     x ⟨2 * t.val + 1, by rcases hm with ⟨r, hr⟩; omega⟩ *
     y ⟨2 * t.val, by rcases hm with ⟨r, hr⟩; omega⟩)

private lemma symp_sym (m : Nat) (hm : Even m) (x y : Fin m → ZMod 2) :
    symp m hm x y = symp m hm y x := by
  dsimp only [symp]
  refine Finset.sum_congr rfl (fun t _ => by ring)

private lemma symp_self (m : Nat) (hm : Even m) (x : Fin m → ZMod 2) :
    symp m hm x x = 0 := by
  dsimp only [symp]
  refine Finset.sum_eq_zero (fun t _ => ?_)
  rw [mul_comm (x ⟨2 * t.val + 1, _⟩) (x ⟨2 * t.val, _⟩)]
  exact zmod2_add_self _

private lemma symp_add_left (m : Nat) (hm : Even m) (x1 x2 y : Fin m → ZMod 2) :
    symp m hm (x1 + x2) y = symp m hm x1 y + symp m hm x2 y := by
  dsimp only [symp]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun t _ => by simp only [Pi.add_apply]; ring)

private lemma symp_add_right (m : Nat) (hm : Even m) (x y1 y2 : Fin m → ZMod 2) :
    symp m hm x (y1 + y2) = symp m hm x y1 + symp m hm x y2 := by
  rw [symp_sym m hm x (y1 + y2), symp_add_left, symp_sym m hm y1 x, symp_sym m hm y2 x]

private lemma symp_smul_left (m : Nat) (hm : Even m) (c : ZMod 2) (x y : Fin m → ZMod 2) :
    symp m hm (c • x) y = c * symp m hm x y := by
  dsimp only [symp]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

private lemma symp_smul_right (m : Nat) (hm : Even m) (c : ZMod 2) (x y : Fin m → ZMod 2) :
    symp m hm x (c • y) = c * symp m hm x y := by
  rw [symp_sym, symp_smul_left, symp_sym]

private lemma symp_nd (m : Nat) (hm : Even m) (y : Fin m → ZMod 2)
    (hy : ∀ x, symp m hm x y = 0) : y = 0 := by
  funext i
  rcases hm with ⟨r, hr⟩
  have ht_lt : i.val / 2 < m / 2 := by omega
  let t0 : Fin (m / 2) := ⟨i.val / 2, ht_lt⟩
  by_cases hev : i.val % 2 = 0
  · let k : Fin m := ⟨2 * t0.val + 1, by omega⟩
    let ek : Fin m → ZMod 2 := Pi.single k 1
    have h0 := hy ek
    dsimp only [symp] at h0
    have hsingle : ∑ t : Fin (m / 2),
        (ek ⟨2 * t.val, by omega⟩ * y ⟨2 * t.val + 1, by omega⟩ +
         ek ⟨2 * t.val + 1, by omega⟩ * y ⟨2 * t.val, by omega⟩) =
        y ⟨2 * t0.val, by omega⟩ := by
      rw [Finset.sum_eq_single t0]
      · have hne : (⟨2 * t0.val, by omega⟩ : Fin m) ≠ k := by intro h; have := congrArg Fin.val h; dsimp [k] at this; omega
        have h1 : ek ⟨2 * t0.val, by omega⟩ = 0 := Pi.single_eq_of_ne hne 1
        have h2 : ek ⟨2 * t0.val + 1, by omega⟩ = 1 := Pi.single_eq_same k 1
        rw [h1, h2]; ring
      · intro t _ htne
        have htval : t.val ≠ t0.val := fun h => htne (Fin.ext h)
        have hne1 : (⟨2 * t.val, by omega⟩ : Fin m) ≠ k := by intro h; have := congrArg Fin.val h; dsimp [k] at this; omega
        have hne2 : (⟨2 * t.val + 1, by omega⟩ : Fin m) ≠ k := by intro h; have := congrArg Fin.val h; dsimp [k] at this; omega
        rw [show ek ⟨2 * t.val, by omega⟩ = 0 from Pi.single_eq_of_ne hne1 1,
            show ek ⟨2 * t.val + 1, by omega⟩ = 0 from Pi.single_eq_of_ne hne2 1]; ring
      · intro h; exact absurd (Finset.mem_univ t0) h
    rw [hsingle] at h0
    have hi_eq : (⟨2 * t0.val, by omega⟩ : Fin m) = i := Fin.ext (by dsimp [t0]; omega)
    rw [hi_eq] at h0; exact h0
  · let k : Fin m := ⟨2 * t0.val, by omega⟩
    let ek : Fin m → ZMod 2 := Pi.single k 1
    have h0 := hy ek
    dsimp only [symp] at h0
    have hsingle : ∑ t : Fin (m / 2),
        (ek ⟨2 * t.val, by omega⟩ * y ⟨2 * t.val + 1, by omega⟩ +
         ek ⟨2 * t.val + 1, by omega⟩ * y ⟨2 * t.val, by omega⟩) =
        y ⟨2 * t0.val + 1, by omega⟩ := by
      rw [Finset.sum_eq_single t0]
      · have hne : (⟨2 * t0.val + 1, by omega⟩ : Fin m) ≠ k := by intro h; have := congrArg Fin.val h; dsimp [k] at this; omega
        have h1 : ek ⟨2 * t0.val, by omega⟩ = 1 := Pi.single_eq_same k 1
        have h2 : ek ⟨2 * t0.val + 1, by omega⟩ = 0 := Pi.single_eq_of_ne hne 1
        rw [h1, h2]; ring
      · intro t _ htne
        have htval : t.val ≠ t0.val := fun h => htne (Fin.ext h)
        have hne1 : (⟨2 * t.val, by omega⟩ : Fin m) ≠ k := by intro h; have := congrArg Fin.val h; dsimp [k] at this; omega
        have hne2 : (⟨2 * t.val + 1, by omega⟩ : Fin m) ≠ k := by intro h; have := congrArg Fin.val h; dsimp [k] at this; omega
        rw [show ek ⟨2 * t.val, by omega⟩ = 0 from Pi.single_eq_of_ne hne1 1,
            show ek ⟨2 * t.val + 1, by omega⟩ = 0 from Pi.single_eq_of_ne hne2 1]; ring
      · intro h; exact absurd (Finset.mem_univ t0) h
    rw [hsingle] at h0
    have hi_eq : (⟨2 * t0.val + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp [t0]; omega)
    rw [hi_eq] at h0; exact h0

private def dotLin (d : Nat) (v : Fin d → ZMod 2) : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  { toFun := fun x => dot d x v
    map_add' := fun x1 x2 => dot_add_left d x1 x2 v
    map_smul' := fun c x => by simp only [RingHom.id_apply, smul_eq_mul]; exact dot_smul_left d c x v }

private lemma form_to_sym_map {d : Nat}
    (B : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hB_sym : ∀ x y, B x y = B y x)
    (hB_nd : ∀ y, (∀ x, B x y = 0) → y = 0) :
    ∃ A : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2),
      (∀ x y, dot d x (A y) = B x y) ∧
      (∀ x y, dot d x (A y) = dot d y (A x)) ∧
      (∀ y, A y = 0 → y = 0) := by
  let A : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) :=
    { toFun := fun y i => B (Pi.single i 1) y
      map_add' := fun y1 y2 => by funext i; simp only [map_add, Pi.add_apply]
      map_smul' := fun c y => by funext i; simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  have hdot : ∀ x y, dot d x (A y) = B x y := by
    intro x y
    have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : ZMod 2) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    conv_rhs => rw [hx]
    rw [map_sum, LinearMap.sum_apply]
    dsimp only [dot, A, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine ⟨A, hdot, fun x y => by rw [hdot, hdot, hB_sym], fun y hy => ?_⟩
  refine hB_nd y (fun x => ?_)
  rw [← hdot x y, hy, dot_zero_right]

private lemma exists_sym_inv_with_diag {d : Nat} (hd : 2 ≤ d)
    (α p : Fin d → ZMod 2)
    (hcond : (α = 0 ∧ p = 0 ∧ Even d) ∨ (α ≠ 0 ∧ p ≠ 0 ∧ dot d α p = (d : ZMod 2))) :
    ∃ A : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2),
      (∀ x y, dot d x (A y) = dot d y (A x)) ∧
      (∀ x, A x = 0 → x = 0) ∧
      A α = p ∧
      (∀ x, dot d x (A x) = dot d p x) := by
  rcases hcond with ⟨rfl, rfl, hev⟩ | ⟨hα0, hp0, hpar⟩
  · let B : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x =>
          { toFun := fun y => symp d hev x y
            map_add' := fun y1 y2 => symp_add_right d hev x y1 y2
            map_smul' := fun c y => by simp only [RingHom.id_apply, smul_eq_mul]; exact symp_smul_right d hev c x y }
        map_add' := fun x1 x2 => LinearMap.ext (fun y => symp_add_left d hev x1 x2 y)
        map_smul' := fun c x => LinearMap.ext (fun y => by simp only [LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; exact symp_smul_left d hev c x y) }
    rcases form_to_sym_map B (symp_sym d hev) (symp_nd d hev) with ⟨A, hdot, hsym, hinj⟩
    refine ⟨A, hsym, hinj, map_zero A, fun x => ?_⟩
    rw [hdot, dot_zero_left]; exact symp_self d hev x
  · let H : Submodule (ZMod 2) (Fin d → ZMod 2) := LinearMap.ker (dotLin d p)
    have hH_dim : Module.finrank (ZMod 2) H = d - 1 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (dotLin d p)
      rw [Module.finrank_fin_fun] at h1
      rcases exists_dot_one p hp0 with ⟨u, hu⟩
      have hrg : LinearMap.range (dotLin d p) = ⊤ := by
        rw [eq_top_iff]; intro c _
        refine ⟨c • u, ?_⟩
        simp only [dotLin, LinearMap.coe_mk, AddHom.coe_mk, dot_smul_left, hu, mul_one]
      have hrg_dim : Module.finrank (ZMod 2) (LinearMap.range (dotLin d p)) = 1 := by
        rw [hrg, finrank_top, Module.finrank_self]
      rw [hrg_dim] at h1
      dsimp only [H]; omega
    by_cases hev : Even d
    · have hαp : dot d α p = 0 := by rw [hpar]; exact (even_iff_zmod2_zero d).mp hev
      rcases exists_dot_one p hp0 with ⟨w, hwp⟩
      rcases exists_dot_one α hα0 with ⟨q, hqα⟩
      have hαq : dot d α q = 1 := by rw [dot_comm]; exact hqα
      let w' : Fin d → ZMod 2 := w + (dot d w q) • α
      have hw'p : dot d w' p = 1 := by
        dsimp only [w']; rw [dot_add_left, dot_smul_left, hαp, mul_zero, add_zero]; exact hwp
      have hw'q : dot d w' q = 0 := by
        dsimp only [w']; rw [dot_add_left, dot_smul_left, hαq, mul_one, zmod2_add_self]
      let f : H →ₗ[ZMod 2] ZMod 2 := (dotLin d q).comp H.subtype
      let K : Submodule (ZMod 2) H := LinearMap.ker f
      have hαH : α ∈ H := hαp
      have hK_dim : Module.finrank (ZMod 2) K = d - 2 := by
        have h1 := LinearMap.finrank_range_add_finrank_ker f
        rw [hH_dim] at h1
        have hrg : LinearMap.range f = ⊤ := by
          rw [eq_top_iff]; intro c _
          refine ⟨c • ⟨α, hαH⟩, ?_⟩
          simp only [f, LinearMap.comp_apply, Submodule.coe_subtype, map_smul, dotLin,
            LinearMap.coe_mk, AddHom.coe_mk, hαq, smul_eq_mul, mul_one]
        have hrg_dim : Module.finrank (ZMod 2) (LinearMap.range f) = 1 := by
          rw [hrg, finrank_top, Module.finrank_self]
        rw [hrg_dim] at h1
        dsimp only [K]; omega
      have hev2 : Even (d - 2) := by rcases hev with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
      classical
      haveI : Module.Free (ZMod 2) K := Module.Free.of_divisionRing (ZMod 2) K
      let bK := Module.finBasisOfFinrankEq (ZMod 2) K hK_dim
      let eK : K →ₗ[ZMod 2] (Fin (d - 2) → ZMod 2) := bK.equivFun.toLinearMap
      have hk_memH : ∀ x : Fin d → ZMod 2, x + (dot d x q) • α + (dot d x p) • w' ∈ H := by
        intro x
        change dot d (x + (dot d x q) • α + (dot d x p) • w') p = 0
        rw [dot_add_left, dot_add_left, dot_smul_left, dot_smul_left, hαp, hw'p, mul_zero, add_zero, mul_one, zmod2_add_self]
      have hk_memK : ∀ x : Fin d → ZMod 2, (⟨x + (dot d x q) • α + (dot d x p) • w', hk_memH x⟩ : H) ∈ K := by
        intro x
        change dot d (x + (dot d x q) • α + (dot d x p) • w') q = 0
        rw [dot_add_left, dot_add_left, dot_smul_left, dot_smul_left, hαq, hw'q, mul_one, mul_zero, add_zero, zmod2_add_self]
      let projK : (Fin d → ZMod 2) →ₗ[ZMod 2] K :=
        { toFun := fun x => ⟨⟨x + (dot d x q) • α + (dot d x p) • w', hk_memH x⟩, hk_memK x⟩
          map_add' := fun x1 x2 => by
            apply Subtype.ext; apply Subtype.ext; simp only [Submodule.coe_add, dot_add_left, add_smul]
            funext j; simp only [Pi.add_apply, Pi.smul_apply]; ring
          map_smul' := fun c x => by
            apply Subtype.ext; apply Subtype.ext; simp only [SetLike.val_smul, RingHom.id_apply, dot_smul_left, mul_smul]
            funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring }
      let B : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun x =>
            { toFun := fun y =>
                dot d x q * dot d y p + dot d x p * dot d y q + dot d x p * dot d y p +
                symp (d - 2) hev2 (eK (projK x)) (eK (projK y))
              map_add' := fun y1 y2 => by
                rw [dot_add_left, dot_add_left, map_add, map_add, symp_add_right]; ring
              map_smul' := fun c y => by
                simp only [RingHom.id_apply, smul_eq_mul, dot_smul_left, map_smul, symp_smul_right]; ring }
          map_add' := fun x1 x2 => LinearMap.ext (fun y => by
            simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, dot_add_left, map_add, symp_add_left]; ring)
          map_smul' := fun c x => LinearMap.ext (fun y => by
            simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, smul_eq_mul,
              dot_smul_left, map_smul, symp_smul_left]; ring) }
      have hB_sym : ∀ x y, B x y = B y x := fun x y => by
        dsimp only [B, LinearMap.coe_mk, AddHom.coe_mk]
        rw [symp_sym]; ring
      have hprojα : projK α = 0 := by
        apply Subtype.ext; apply Subtype.ext
        change α + (dot d α q) • α + (dot d α p) • w' = 0
        rw [hαq, hαp, one_smul, zero_smul, add_zero]
        funext j; exact zmod2_add_self (α j)
      have hprojw' : projK w' = 0 := by
        apply Subtype.ext; apply Subtype.ext
        change w' + (dot d w' q) • α + (dot d w' p) • w' = 0
        rw [hw'q, hw'p, zero_smul, add_zero, one_smul]
        funext j; exact zmod2_add_self (w' j)
      have hB_nd : ∀ y, (∀ x, B x y = 0) → y = 0 := by
        intro y hy
        have hyp : dot d y p = 0 := by
          have h1 := hy α
          dsimp only [B, LinearMap.coe_mk, AddHom.coe_mk] at h1
          rw [hαq, hαp, hprojα, map_zero, symp_sym] at h1
          have hz : symp (d - 2) hev2 (eK (projK y)) 0 = 0 := by
            have := symp_smul_right (d - 2) hev2 0 (eK (projK y)) 0; simpa using this
          rw [hz] at h1; simpa using h1
        have hyq : dot d y q = 0 := by
          have h1 := hy w'
          dsimp only [B, LinearMap.coe_mk, AddHom.coe_mk] at h1
          rw [hw'q, hw'p, hyp, hprojw', map_zero, symp_sym] at h1
          have hz : symp (d - 2) hev2 (eK (projK y)) 0 = 0 := by
            have := symp_smul_right (d - 2) hev2 0 (eK (projK y)) 0; simpa using this
          rw [hz] at h1; simpa using h1
        have heKy : eK (projK y) = 0 := by
          refine symp_nd (d - 2) hev2 (eK (projK y)) (fun z => ?_)
          let kz : K := bK.equivFun.symm z
          have hkz_p : dot d kz.1.1 p = 0 := kz.1.2
          have hkz_q : dot d kz.1.1 q = 0 := kz.2
          have hproj_kz : projK kz.1.1 = kz := by
            apply Subtype.ext; apply Subtype.ext
            change kz.1.1 + (dot d kz.1.1 q) • α + (dot d kz.1.1 p) • w' = kz.1.1
            rw [hkz_q, hkz_p, zero_smul, zero_smul, add_zero, add_zero]
          have h1 := hy kz.1.1
          dsimp only [B, LinearMap.coe_mk, AddHom.coe_mk] at h1
          rw [hkz_q, hkz_p, hyp, hyq, hproj_kz] at h1
          have hek : eK kz = z := bK.equivFun.apply_symm_apply z
          rw [hek] at h1; simpa using h1
        have hprojy0 : projK y = 0 := bK.equivFun.injective (by simpa [eK] using heKy)
        have hyval : y + (dot d y q) • α + (dot d y p) • w' = 0 := congrArg (fun t : K => t.1.1) hprojy0
        rw [hyq, hyp, zero_smul, zero_smul, add_zero, add_zero] at hyval
        exact hyval
      rcases form_to_sym_map B hB_sym hB_nd with ⟨A, hdot, hsym, hinj⟩
      refine ⟨A, hsym, hinj, ?_, ?_⟩
      · have hdiff : ∀ x, dot d x (A α + p) = 0 := by
          intro x
          rw [dot_add_right, hdot x α]
          dsimp only [B, LinearMap.coe_mk, AddHom.coe_mk]
          rw [hαq, hαp, hprojα, map_zero]
          have hz : symp (d - 2) hev2 (eK (projK x)) 0 = 0 := by
            have := symp_smul_right (d - 2) hev2 0 (eK (projK x)) 0; simpa using this
          rw [hz]; simp only [mul_zero, mul_one, zero_add, add_zero]; exact zmod2_add_self _
        have hz := dot_eq_zero_forall_imp_zero _ hdiff
        funext j; have hj := congrFun hz j; simp only [Pi.add_apply, Pi.zero_apply] at hj
        have hs := zmod2_add_self (p j)
        calc A α j = A α j + (p j + p j) := by rw [hs, add_zero]
          _ = (A α j + p j) + p j := by ring
          _ = 0 + p j := by rw [hj]
          _ = p j := zero_add _
      · intro x
        rw [hdot, dot_comm d p x]
        dsimp only [B, LinearMap.coe_mk, AddHom.coe_mk]
        rw [symp_self, add_zero, mul_comm (dot d x p) (dot d x q), zmod2_add_self, zero_add, zmod2_mul_self]
    · have hαp : dot d α p = 1 := by
        rw [hpar]
        exact (zmod2_ne_zero_iff (d : ZMod 2)).mp (fun h0 => hev ((even_iff_zmod2_zero d).mpr h0))
      have hev1 : Even (d - 1) := by
        rcases Nat.even_or_odd d with h | ⟨r, hr⟩
        · exact absurd h hev
        · exact ⟨r, by omega⟩
      let bH := Module.finBasisOfFinrankEq (ZMod 2) H hH_dim
      let eH : H →ₗ[ZMod 2] (Fin (d - 1) → ZMod 2) := bH.equivFun.toLinearMap
      have hh_mem : ∀ x : Fin d → ZMod 2, x + (dot d x p) • α ∈ H := by
        intro x
        change dot d (x + (dot d x p) • α) p = 0
        rw [dot_add_left, dot_smul_left, hαp, mul_one, zmod2_add_self]
      let projH : (Fin d → ZMod 2) →ₗ[ZMod 2] H :=
        { toFun := fun x => ⟨x + (dot d x p) • α, hh_mem x⟩
          map_add' := fun x1 x2 => by
            apply Subtype.ext; simp only [Submodule.coe_add, dot_add_left, add_smul]
            funext j; simp only [Pi.add_apply, Pi.smul_apply]; ring
          map_smul' := fun c x => by
            apply Subtype.ext; simp only [SetLike.val_smul, RingHom.id_apply, dot_smul_left, mul_smul]
            funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring }
      let B : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun x =>
            { toFun := fun y => dot d x p * dot d y p + symp (d - 1) hev1 (eH (projH x)) (eH (projH y))
              map_add' := fun y1 y2 => by rw [dot_add_left, map_add, map_add, symp_add_right]; ring
              map_smul' := fun c y => by
                simp only [RingHom.id_apply, smul_eq_mul, dot_smul_left, map_smul, symp_smul_right]; ring }
          map_add' := fun x1 x2 => LinearMap.ext (fun y => by
            simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, dot_add_left, map_add, symp_add_left]; ring)
          map_smul' := fun c x => LinearMap.ext (fun y => by
            simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, smul_eq_mul,
              dot_smul_left, map_smul, symp_smul_left]; ring) }
      have hB_sym : ∀ x y, B x y = B y x := fun x y => by
        dsimp only [B, LinearMap.coe_mk, AddHom.coe_mk]
        rw [symp_sym, mul_comm]
      have hprojα : projH α = 0 := by
        apply Subtype.ext
        change α + (dot d α p) • α = 0
        rw [hαp, one_smul]; funext j; exact zmod2_add_self (α j)
      have hB_nd : ∀ y, (∀ x, B x y = 0) → y = 0 := by
        intro y hy
        have hyp : dot d y p = 0 := by
          have h1 := hy α
          dsimp only [B, LinearMap.coe_mk, AddHom.coe_mk] at h1
          rw [hαp, hprojα, map_zero, symp_sym] at h1
          have hz : symp (d - 1) hev1 (eH (projH y)) 0 = 0 := by
            have := symp_smul_right (d - 1) hev1 0 (eH (projH y)) 0; simpa using this
          rw [hz] at h1; simpa using h1
        have heHy : eH (projH y) = 0 := by
          refine symp_nd (d - 1) hev1 (eH (projH y)) (fun z => ?_)
          let hz : H := bH.equivFun.symm z
          have hzp : dot d hz.1 p = 0 := hz.2
          have hproj_hz : projH hz.1 = hz := by
            apply Subtype.ext; change hz.1 + (dot d hz.1 p) • α = hz.1
            rw [hzp, zero_smul, add_zero]
          have h1 := hy hz.1
          dsimp only [B, LinearMap.coe_mk, AddHom.coe_mk] at h1
          rw [hzp, hyp, hproj_hz] at h1
          have heh : eH hz = z := bH.equivFun.apply_symm_apply z
          rw [heh] at h1; simpa using h1
        have hprojy0 : projH y = 0 := bH.equivFun.injective (by simpa [eH] using heHy)
        have hyval : y + (dot d y p) • α = 0 := congrArg (fun t : H => t.1) hprojy0
        rw [hyp, zero_smul, add_zero] at hyval
        exact hyval
      rcases form_to_sym_map B hB_sym hB_nd with ⟨A, hdot, hsym, hinj⟩
      refine ⟨A, hsym, hinj, ?_, ?_⟩
      · have hdiff : ∀ x, dot d x (A α + p) = 0 := by
          intro x
          rw [dot_add_right, hdot x α]
          dsimp only [B, LinearMap.coe_mk, AddHom.coe_mk]
          rw [hαp, hprojα, map_zero]
          have hz : symp (d - 1) hev1 (eH (projH x)) 0 = 0 := by
            have := symp_smul_right (d - 1) hev1 0 (eH (projH x)) 0; simpa using this
          rw [hz]; simp only [mul_one, add_zero]; exact zmod2_add_self _
        have hz := dot_eq_zero_forall_imp_zero _ hdiff
        funext j; have hj := congrFun hz j; simp only [Pi.add_apply, Pi.zero_apply] at hj
        have hs := zmod2_add_self (p j)
        calc A α j = A α j + (p j + p j) := by rw [hs, add_zero]
          _ = (A α j + p j) + p j := by ring
          _ = 0 + p j := by rw [hj]
          _ = p j := zero_add _
      · intro x
        rw [hdot, dot_comm d p x]
        dsimp only [B, LinearMap.coe_mk, AddHom.coe_mk]
        rw [symp_self, add_zero, zmod2_mul_self]

-- =========================================================================
-- SECTION 3: Circuit wires helpers and Tight Monotone Encoder classification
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

private lemma oneEach_length {N : Nat} (i j : Fin N) : (oneEach i j).length = N + N := by
  simp [oneEach]

private lemma oneEach_getD_left {N : Nat} (i j : Fin N) (a : Fin N) :
    (oneEach i j).getD a.val false = decide (a = i) := by
  dsimp only [oneEach]
  simp only [List.getD_eq_getElem?_getD,
             List.getElem?_append_left (by rw [List.length_ofFn]; exact a.isLt : a.val < (List.ofFn (fun x : Fin N => decide (x = i))).length),
             List.getElem?_ofFn, a.isLt, ↓reduceDIte, Option.getD_some]

private lemma oneEach_getD_right {N : Nat} (i j : Fin N) (b : Fin N) :
    (oneEach i j).getD (N + b.val) false = decide (b = j) := by
  dsimp only [oneEach]
  simp only [List.getD_eq_getElem?_getD,
             List.getElem?_append_right (by rw [List.length_ofFn]; omega : (List.ofFn (fun x : Fin N => decide (x = i))).length ≤ N + b.val),
             List.length_ofFn, Nat.add_sub_cancel_left, List.getElem?_ofFn, b.isLt, ↓reduceDIte, Option.getD_some]

-- Backward reachability (liveness) from a set of taps in a circuit on `W` inputs!
private def isLive (W : Nat) (C : Circuit) (k : Nat) (tap : Fin k → Nat) : Nat → Prop
  | w => ∃ steps : Nat, Nat.rec
      (fun u => ∃ h : Fin k, tap h = u)
      (fun _ prev u => prev u ∨ ∃ j : Fin C.size, prev (W + j.val) ∧ u ∈ (C.gates[j.val]'j.isLt).inputs)
      steps w

private lemma isLive_tap {W : Nat} {C : Circuit} {k : Nat} {tap : Fin k → Nat} (h : Fin k) :
    isLive W C k tap (tap h) :=
  ⟨0, h, rfl⟩

private lemma isLive_gate_input {W : Nat} {C : Circuit} {k : Nat} {tap : Fin k → Nat}
    (j : Fin C.size) (hj : isLive W C k tap (W + j.val)) (u : Nat)
    (hu : u ∈ (C.gates[j.val]'j.isLt).inputs) :
    isLive W C k tap u := by
  rcases hj with ⟨s, hs⟩
  exact ⟨s + 1, Or.inr ⟨j, hs, hu⟩⟩

private lemma isLive_elim {W : Nat} {C : Circuit} {k : Nat} {tap : Fin k → Nat} (w : Nat)
    (hw : isLive W C k tap w) :
    (∃ h : Fin k, tap h = w) ∨ (∃ j : Fin C.size, isLive W C k tap (W + j.val) ∧ w ∈ (C.gates[j.val]'j.isLt).inputs) := by
  rcases hw with ⟨s, hs⟩
  induction s with
  | zero => exact Or.inl hs
  | succ s ih =>
    rcases hs with hprev | ⟨j, hj, hmem⟩
    · exact ih hprev
    · exact Or.inr ⟨j, ⟨s, hj⟩, hmem⟩

private lemma wires_eq_on_live {W : Nat} (C : Circuit) (hB : ReadsBack W C)
    (k : Nat) (tap : Fin k → Nat) (x y : List Bool) (hx : x.length = W) (hy : y.length = W)
    (hin : ∀ u < W, isLive W C k tap u → x.getD u false = y.getD u false) :
    ∀ w < W + C.size, isLive W C k tap w → (C.wires x).getD w false = (C.wires y).getD w false := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hlive
    by_cases hwW : w < W
    · rw [wires_input_getD C x w (by omega), wires_input_getD C y w (by omega)]
      exact hin w hwW hlive
    · let j := w - W
      have hj : j < C.size := by omega
      have hweq : w = W + j := by omega
      rw [hweq, wires_gate_getD C W hB x hx j hj, wires_gate_getD C W hB y hy j hj]
      congr 1
      refine List.map_congr_left (fun i hi => ?_)
      have hi_lt : i < W + j := by
        have := hB j hj i
        have hgd : gateAt C j = C.gates[j]'hj := by
          simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        rw [hgd] at this; exact this hi
      have hi_live : isLive W C k tap i :=
        isLive_gate_input ⟨j, hj⟩ (by rwa [← hweq]) i hi
      exact ih i (by omega) (by omega) hi_live

-- Tight Monotone Encoder Classification Theorem!
-- For dot(label i, label j) = 1 with d >= 2, g < N, g + k + 2 = 2*N:
-- Every valid monotone encoder has:
--   - C.size = g
--   - unique omitted row u and unique omitted col v
--   - g pairwise disjoint OR-gates `x_{a_r} ∨ y_{b_r}` (a_r ≠ u, b_r ≠ v)
--   - k taps partitioning `{0..g-1}` (the g gate wires), `N - 1 - g` unmatched rows, `N - 1 - g` unmatched cols!
private lemma tight_mono_encoder_structure_Q {d : Nat} (hd : 2 ≤ d)
    (label : Fin (2 ^ d) ≃ (Fin d → ZMod 2)) (Q : (Fin d → ZMod 2) → ZMod 2) (g k : Nat)
    (hgk : g + k + 2 = 2 * 2 ^ d)
    (C : Circuit) (tap : Fin k → Nat) (L : (Fin k → Bool) → Bool)
    (hsz : C.size ≤ g) (hM : Monotone2 C) (hB : ReadsBack (2 ^ d + 2 ^ d) C)
    (htap_lt : ∀ h, tap h < 2 ^ d + 2 ^ d + C.size)
    (heval : ∀ i j : Fin (2 ^ d),
      L (fun h => (C.wires (oneEach i j)).getD (tap h) false) =
        decide (dot d (label i) (label j) + Q (label i) = 1)) :
    ∃ (u v : Fin (2 ^ d)) (rowOf : Fin g → Fin (2 ^ d)) (colOf : Fin g → Fin (2 ^ d)),
      C.size = g ∧
      (∀ i : Fin (2 ^ d), ¬ isLive (2 ^ d + 2 ^ d) C k tap i.val → i = u) ∧
      (∀ j : Fin (2 ^ d), ¬ isLive (2 ^ d + 2 ^ d) C k tap (2 ^ d + j.val) → j = v) ∧
      Function.Injective rowOf ∧ Function.Injective colOf ∧
      (∀ r, rowOf r ≠ u) ∧ (∀ r, colOf r ≠ v) ∧
      (∀ r : Fin g, ∀ i j : Fin (2 ^ d),
        (C.wires (oneEach i j)).getD (2 ^ d + 2 ^ d + r.val) false = (decide (i = rowOf r) || decide (j = colOf r))) ∧
      (∀ r : Fin g, ∃! h : Fin k, tap h = 2 ^ d + 2 ^ d + r.val) ∧
      (∀ i : Fin (2 ^ d), i ≠ u → (∀ r, rowOf r ≠ i) → ∃! h : Fin k, tap h = i.val) ∧
      (∀ j : Fin (2 ^ d), j ≠ v → (∀ r, colOf r ≠ j) → ∃! h : Fin k, tap h = 2 ^ d + j.val) ∧
      (∀ h : Fin k,
        (∃ r : Fin g, tap h = 2 ^ d + 2 ^ d + r.val) ∨
        (∃ i : Fin (2 ^ d), i ≠ u ∧ (∀ r, rowOf r ≠ i) ∧ tap h = i.val) ∨
        (∃ j : Fin (2 ^ d), j ≠ v ∧ (∀ r, colOf r ≠ j) ∧ tap h = 2 ^ d + j.val)) := by
  classical
  let N := 2 ^ d
  let W := N + N
  let liveIn : Finset (Fin W) := Finset.univ.filter (fun x : Fin W => isLive W C k tap x.val)
  let liveG : Finset (Fin C.size) := Finset.univ.filter (fun j : Fin C.size => isLive W C k tap (W + j.val))
  -- Step 1: At most 1 dead row and 1 dead col, so 2*N - 2 <= liveIn.card!
  have hdead_row : ∀ u1 u2 : Fin N,
      ¬ isLive W C k tap u1.val → ¬ isLive W C k tap u2.val → u1 = u2 := by
    intro u1 u2 h1 h2
    by_contra hne
    rcases exists_dot_Q_diff_avoiding hd Q (label u1) (label u2) (fun h => hne (label.injective h)) 0 with ⟨y, _, hy⟩
    let j := label.symm y
    have htap_eq : (fun h => (C.wires (oneEach u1 j)).getD (tap h) false) =
        (fun h => (C.wires (oneEach u2 j)).getD (tap h) false) := by
      funext h
      refine wires_eq_on_live C hB k tap (oneEach u1 j) (oneEach u2 j)
        (oneEach_length u1 j) (oneEach_length u2 j) (fun w hw hlive => ?_)
        (tap h) (htap_lt h) (isLive_tap h)
      by_cases hwN : w < N
      · rw [oneEach_getD_left u1 j ⟨w, hwN⟩, oneEach_getD_left u2 j ⟨w, hwN⟩]
        have hne1 : (⟨w, hwN⟩ : Fin N) ≠ u1 := fun h => h1 (by have hv : w = u1.val := congrArg Fin.val h; rwa [← hv])
        have hne2 : (⟨w, hwN⟩ : Fin N) ≠ u2 := fun h => h2 (by have hv : w = u2.val := congrArg Fin.val h; rwa [← hv])
        simp [hne1, hne2]
      · have hw_eq : w = N + (w - N) := by omega
        have hlt : w - N < N := by omega
        rw [hw_eq, oneEach_getD_right u1 j ⟨w - N, hlt⟩, oneEach_getD_right u2 j ⟨w - N, hlt⟩]
    have hL := congrArg L htap_eq
    rw [heval u1 j, heval u2 j] at hL
    have hj : label j = y := label.apply_symm_apply y
    rw [hj] at hL
    rcases zmod2_eq_zero_or_one (dot d (label u1) y + Q (label u1)) with h1' | h1' <;>
    rcases zmod2_eq_zero_or_one (dot d (label u2) y + Q (label u2)) with h2' | h2'
    · exact hy (h1'.trans h2'.symm)
    · simp [h1', h2'] at hL
    · simp [h1', h2'] at hL
    · exact hy (h1'.trans h2'.symm)
  have hdead_col : ∀ v1 v2 : Fin N,
      ¬ isLive W C k tap (N + v1.val) → ¬ isLive W C k tap (N + v2.val) → v1 = v2 := by
    intro v1 v2 h1 h2
    by_contra hne
    rcases exists_dot_diff_avoiding hd (label v1) (label v2) (fun h => hne (label.injective h)) 0 with ⟨x, _, hx⟩
    let i := label.symm x
    have htap_eq : (fun h => (C.wires (oneEach i v1)).getD (tap h) false) =
        (fun h => (C.wires (oneEach i v2)).getD (tap h) false) := by
      funext h
      refine wires_eq_on_live C hB k tap (oneEach i v1) (oneEach i v2)
        (oneEach_length i v1) (oneEach_length i v2) (fun w hw hlive => ?_)
        (tap h) (htap_lt h) (isLive_tap h)
      by_cases hwN : w < N
      · rw [oneEach_getD_left i v1 ⟨w, hwN⟩, oneEach_getD_left i v2 ⟨w, hwN⟩]
      · have hw_eq : w = N + (w - N) := by omega
        have hlt : w - N < N := by omega
        rw [hw_eq, oneEach_getD_right i v1 ⟨w - N, hlt⟩, oneEach_getD_right i v2 ⟨w - N, hlt⟩]
        have hne1 : (⟨w - N, hlt⟩ : Fin N) ≠ v1 := fun h => h1 (by
          have hv : w - N = v1.val := congrArg Fin.val h
          have heq : N + v1.val = w := by omega
          rwa [heq])
        have hne2 : (⟨w - N, hlt⟩ : Fin N) ≠ v2 := fun h => h2 (by
          have hv : w - N = v2.val := congrArg Fin.val h
          have heq : N + v2.val = w := by omega
          rwa [heq])
        simp [hne1, hne2]
    have hL := congrArg L htap_eq
    rw [heval i v1, heval i v2] at hL
    have hi : label i = x := label.apply_symm_apply x
    rw [hi, dot_comm d x (label v1), dot_comm d x (label v2)] at hL
    have hxQ : dot d (label v1) x + Q x ≠ dot d (label v2) x + Q x := fun h => hx (add_right_cancel h)
    rcases zmod2_eq_zero_or_one (dot d (label v1) x + Q x) with h1' | h1' <;>
    rcases zmod2_eq_zero_or_one (dot d (label v2) x + Q x) with h2' | h2'
    · exact hxQ (h1'.trans h2'.symm)
    · simp [h1', h2'] at hL
    · simp [h1', h2'] at hL
    · exact hxQ (h1'.trans h2'.symm)
  let deadRows : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => ¬ isLive W C k tap i.val)
  let deadCols : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => ¬ isLive W C k tap (N + j.val))
  have hdeadR_le : deadRows.card ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb =>
    hdead_row a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
  have hdeadC_le : deadCols.card ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb =>
    hdead_col a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
  have hliveIn_ge : 2 * N - 2 ≤ liveIn.card := by
    let deadAll : Finset (Fin W) := Finset.univ.filter (fun x : Fin W => ¬ isLive W C k tap x.val)
    have hpart : liveIn.card + deadAll.card = W := by
      rw [← Finset.card_union_of_disjoint]
      · have hu : liveIn ∪ deadAll = Finset.univ := by
          ext x; simp [liveIn, deadAll, em]
        rw [hu, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_left]; intro x h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hdead_le : deadAll.card ≤ deadRows.card + deadCols.card := by
      let f : Fin W → Fin N ⊕ Fin N := fun x =>
        if h : x.val < N then Sum.inl ⟨x.val, h⟩ else Sum.inr ⟨x.val - N, by omega⟩
      have hsub : deadAll.image f ⊆ deadRows.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          deadCols.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        have hnl : ¬ isLive W C k tap x.val := (Finset.mem_filter.mp hx).2
        dsimp only [f]; split_ifs with hlt
        · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨x.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnl⟩, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨x.val - N, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have heq : N + (x.val - N) = x.val := by omega
              simpa only [Fin.val_mk, heq] using hnl⟩, rfl⟩)
      have hinj : Function.Injective f := by
        intro a b hab; dsimp only [f] at hab
        by_cases ha : a.val < N <;> by_cases hb : b.val < N
        · rw [dif_pos ha, dif_pos hb] at hab; simp only [Sum.inl.injEq, Fin.mk.injEq] at hab; exact Fin.ext hab
        · rw [dif_pos ha, dif_neg hb] at hab; cases hab
        · rw [dif_neg ha, dif_pos hb] at hab; cases hab
        · rw [dif_neg ha, dif_neg hb] at hab; simp only [Sum.inr.injEq, Fin.mk.injEq] at hab; exact Fin.ext (by omega)
      calc deadAll.card = (deadAll.image f).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (deadRows.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ deadCols.map ⟨Sum.inr, Sum.inr_injective⟩).card :=
            Finset.card_le_card hsub
        _ ≤ (deadRows.map ⟨Sum.inl, Sum.inl_injective⟩).card + (deadCols.map ⟨Sum.inr, Sum.inr_injective⟩).card :=
            Finset.card_union_le _ _
        _ = deadRows.card + deadCols.card := by simp
    omega
  -- Step 2: Live slot counting!
  -- Every live wire in `liveWires := (liveIn.image Fin.val) ∪ (liveG.image (W + ·))` is hit by
  -- some slot in `slots := (Fin k) ⊕ (Σ j : liveG, Fin (C.gates[j].inputs.length))`!
  let liveWires : Finset Nat := liveIn.image Fin.val ∪ liveG.image (fun j => W + j.val)
  have hdisj : Disjoint (liveIn.image Fin.val) (liveG.image (fun j => W + j.val)) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, _, hEq⟩
    omega
  have hliveWires_card : liveWires.card = liveIn.card + liveG.card := by
    rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Fin.val_injective,
        Finset.card_image_of_injective _ (fun a b h => Fin.ext (by omega))]
  -- Define slot type and slot target function `slotTarget : Slot → Nat`!
  let Slot := Fin k ⊕ (Σ j : {j : Fin C.size // j ∈ liveG}, Fin (C.gates[j.1.val]'j.1.isLt).inputs.length)
  let slotTarget : Slot → Nat := fun s => match s with
    | Sum.inl h => tap h
    | Sum.inr ⟨j, idx⟩ => (C.gates[j.1.val]'j.1.isLt).inputs[idx.val]'idx.isLt
  have hlive_sub_img : liveWires ⊆ Finset.univ.image slotTarget := by
    intro w hw
    have hlive : isLive W C k tap w := by
      rcases Finset.mem_union.mp hw with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2
      · rcases Finset.mem_image.mp h2 with ⟨j, hj, rfl⟩; exact (Finset.mem_filter.mp hj).2
    rcases isLive_elim w hlive with ⟨h, rfl⟩ | ⟨j, hj_live, hmem⟩
    · exact Finset.mem_image.mpr ⟨Sum.inl h, Finset.mem_univ _, rfl⟩
    · rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, rfl⟩
      have hjG : j ∈ liveG := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_live⟩
      exact Finset.mem_image.mpr ⟨Sum.inr ⟨⟨j, hjG⟩, ⟨idx, hidx⟩⟩, Finset.mem_univ _, rfl⟩
  have hslot_card : Fintype.card Slot = k + ∑ j ∈ liveG, (C.gates[j.val]'j.isLt).inputs.length := by
    dsimp only [Slot]
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    congr 1
    exact Finset.sum_coe_sort liveG (fun j => (C.gates[j.val]'j.isLt).inputs.length)
  have hslot_le : Fintype.card Slot ≤ k + 2 * liveG.card := by
    rw [hslot_card]
    have hsum_le : ∑ j ∈ liveG, (C.gates[j.val]'j.isLt).inputs.length ≤ ∑ _j ∈ liveG, 2 := by
      refine Finset.sum_le_sum (fun j _ => (hM _ (List.getElem_mem j.isLt)).2)
    rw [Finset.sum_const, smul_eq_mul] at hsum_le
    omega
  have hcard_chain : liveIn.card + liveG.card ≤ (Finset.univ.image slotTarget).card := by
    rw [← hliveWires_card]; exact Finset.card_le_card hlive_sub_img
  have himg_le : (Finset.univ.image slotTarget).card ≤ Fintype.card Slot := by
    calc (Finset.univ.image slotTarget).card ≤ Finset.univ.card := Finset.card_image_le
      _ = Fintype.card Slot := Finset.card_univ
  have hliveG_le : liveG.card ≤ C.size := by
    calc liveG.card ≤ (Finset.univ : Finset (Fin C.size)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = C.size := Fintype.card_fin C.size
  -- SQUEEZE ALL EQUALITIES!
  have hCsize_eq : C.size = g := by omega
  have hliveIn_eq : liveIn.card = 2 * N - 2 := by omega
  have hliveG_eq : liveG.card = C.size := by omega
  have hslot_eq : Fintype.card Slot = k + 2 * liveG.card := by omega
  have himg_eq : (Finset.univ.image slotTarget).card = Fintype.card Slot := by omega
  have hlive_eq_img : liveWires = Finset.univ.image slotTarget :=
    Finset.eq_of_subset_of_card_le hlive_sub_img (by omega)
  have hdeadR_eq : deadRows.card = 1 := by
    -- If deadRows.card = 0, then deadCols.card <= 1, so liveIn.card >= 2*N - 1, contradiction!
    have hpart_r : (Finset.univ.filter (fun i : Fin N => isLive W C k tap i.val)).card + deadRows.card = N := by
      rw [← Finset.card_union_of_disjoint]
      · have : Finset.univ.filter (fun i : Fin N => isLive W C k tap i.val) ∪ deadRows = Finset.univ := by
          ext i; simp [deadRows, em]
        rw [this, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_left]; intro i h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hpart_c : (Finset.univ.filter (fun j : Fin N => isLive W C k tap (N + j.val))).card + deadCols.card = N := by
      rw [← Finset.card_union_of_disjoint]
      · have : Finset.univ.filter (fun j : Fin N => isLive W C k tap (N + j.val)) ∪ deadCols = Finset.univ := by
          ext j; simp [deadCols, em]
        rw [this, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_left]; intro j h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hlive_split : liveIn.card =
        (Finset.univ.filter (fun i : Fin N => isLive W C k tap i.val)).card +
        (Finset.univ.filter (fun j : Fin N => isLive W C k tap (N + j.val))).card := by
      let f : Fin N ⊕ Fin N → Fin W := fun s => match s with
        | Sum.inl i => ⟨i.val, by omega⟩
        | Sum.inr j => ⟨N + j.val, by omega⟩
      have hinj : Function.Injective f := by
        intro a b hab; rcases a with i | j <;> rcases b with i' | j' <;>
          simp only [f, Fin.mk.injEq] at hab
        · exact congrArg Sum.inl (Fin.ext hab)
        · omega
        · omega
        · exact congrArg Sum.inr (Fin.ext (by omega))
      let LR := Finset.univ.filter (fun i : Fin N => isLive W C k tap i.val)
      let LC := Finset.univ.filter (fun j : Fin N => isLive W C k tap (N + j.val))
      have heq : (LR.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ LC.map ⟨Sum.inr, Sum.inr_injective⟩).image f = liveIn := by
        ext x; simp only [Finset.mem_image, Finset.mem_union, Finset.mem_map, LR, LC, liveIn,
                          Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨s, ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩, rfl⟩
          · exact hi
          · exact hj
        · intro hx
          by_cases hlt : x.val < N
          · exact ⟨Sum.inl ⟨x.val, hlt⟩, Or.inl ⟨⟨x.val, hlt⟩, hx, rfl⟩, Fin.ext rfl⟩
          · refine ⟨Sum.inr ⟨x.val - N, by omega⟩, Or.inr ⟨⟨x.val - N, by omega⟩, ?_, rfl⟩, Fin.ext (by dsimp [f]; omega)⟩
            have hadd : N + (x.val - N) = x.val := by omega
            simpa only [Fin.val_mk, hadd] using hx
      rw [← heq, Finset.card_image_of_injective _ hinj, Finset.card_union_of_disjoint]
      · simp only [Finset.card_map]; rfl
      · rw [Finset.disjoint_left]; intro s h1 h2
        rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩; cases h
    omega
  have hdeadC_eq : deadCols.card = 1 := by
    have hpart_r : (Finset.univ.filter (fun i : Fin N => isLive W C k tap i.val)).card + deadRows.card = N := by
      rw [← Finset.card_union_of_disjoint]
      · have : Finset.univ.filter (fun i : Fin N => isLive W C k tap i.val) ∪ deadRows = Finset.univ := by
          ext i; simp [deadRows, em]
        rw [this, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_left]; intro i h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hpart_c : (Finset.univ.filter (fun j : Fin N => isLive W C k tap (N + j.val))).card + deadCols.card = N := by
      rw [← Finset.card_union_of_disjoint]
      · have : Finset.univ.filter (fun j : Fin N => isLive W C k tap (N + j.val)) ∪ deadCols = Finset.univ := by
          ext j; simp [deadCols, em]
        rw [this, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_left]; intro j h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hlive_split : liveIn.card =
        (Finset.univ.filter (fun i : Fin N => isLive W C k tap i.val)).card +
        (Finset.univ.filter (fun j : Fin N => isLive W C k tap (N + j.val))).card := by
      let f : Fin N ⊕ Fin N → Fin W := fun s => match s with
        | Sum.inl i => ⟨i.val, by omega⟩
        | Sum.inr j => ⟨N + j.val, by omega⟩
      have hinj : Function.Injective f := by
        intro a b hab; rcases a with i | j <;> rcases b with i' | j' <;>
          simp only [f, Fin.mk.injEq] at hab
        · exact congrArg Sum.inl (Fin.ext hab)
        · omega
        · omega
        · exact congrArg Sum.inr (Fin.ext (by omega))
      let LR := Finset.univ.filter (fun i : Fin N => isLive W C k tap i.val)
      let LC := Finset.univ.filter (fun j : Fin N => isLive W C k tap (N + j.val))
      have heq : (LR.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ LC.map ⟨Sum.inr, Sum.inr_injective⟩).image f = liveIn := by
        ext x; simp only [Finset.mem_image, Finset.mem_union, Finset.mem_map, LR, LC, liveIn,
                          Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨s, ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩, rfl⟩
          · exact hi
          · exact hj
        · intro hx
          by_cases hlt : x.val < N
          · exact ⟨Sum.inl ⟨x.val, hlt⟩, Or.inl ⟨⟨x.val, hlt⟩, hx, rfl⟩, Fin.ext rfl⟩
          · refine ⟨Sum.inr ⟨x.val - N, by omega⟩, Or.inr ⟨⟨x.val - N, by omega⟩, ?_, rfl⟩, Fin.ext (by dsimp [f]; omega)⟩
            have hadd : N + (x.val - N) = x.val := by omega
            simpa only [Fin.val_mk, hadd] using hx
      rw [← heq, Finset.card_image_of_injective _ hinj, Finset.card_union_of_disjoint]
      · simp only [Finset.card_map]; rfl
      · rw [Finset.disjoint_left]; intro s h1 h2
        rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩; cases h
    omega
  rcases Finset.card_eq_one.mp hdeadR_eq with ⟨u, hu_eq⟩
  rcases Finset.card_eq_one.mp hdeadC_eq with ⟨v, hv_eq⟩
  have hu_dead : ¬ isLive W C k tap u.val := by
    have hm : u ∈ deadRows := by rw [hu_eq]; exact Finset.mem_singleton_self u
    exact (Finset.mem_filter.mp hm).2
  have hv_dead : ¬ isLive W C k tap (N + v.val) := by
    have hm : v ∈ deadCols := by rw [hv_eq]; exact Finset.mem_singleton_self v
    exact (Finset.mem_filter.mp hm).2
  have hrow_live : ∀ i : Fin N, i ≠ u → isLive W C k tap i.val := fun i hi => by
    by_contra hnl
    have : i ∈ deadRows := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnl⟩
    rw [hu_eq, Finset.mem_singleton] at this; exact hi this
  have hcol_live : ∀ j : Fin N, j ≠ v → isLive W C k tap (N + j.val) := fun j hj => by
    by_contra hnl
    have : j ∈ deadCols := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnl⟩
    rw [hv_eq, Finset.mem_singleton] at this; exact hj this
  have hall_liveG : ∀ j : Fin C.size, j ∈ liveG := by
    have heq : liveG = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    intro j; rw [heq]; exact Finset.mem_univ j
  have hgate_len2 : ∀ j : Fin C.size, (C.gates[j.val]'j.isLt).inputs.length = 2 := by
    intro j
    by_contra hne
    have hlt : (C.gates[j.val]'j.isLt).inputs.length < 2 := by
      have := (hM _ (List.getElem_mem j.isLt)).2; omega
    have hsum_lt : ∑ j' ∈ liveG, (C.gates[j'.val]'j'.isLt).inputs.length < ∑ _j' ∈ liveG, 2 :=
      Finset.sum_lt_sum (fun j' _ => (hM _ (List.getElem_mem j'.isLt)).2) ⟨j, hall_liveG j, hlt⟩
    rw [Finset.sum_const, smul_eq_mul] at hsum_lt
    omega
  -- `slotTarget` is INJECTIVE on `Slot`!
  have hslot_inj : Function.Injective slotTarget := by
    have hcard_eq : (Finset.univ.image slotTarget).card = (Finset.univ : Finset Slot).card := by
      rw [Finset.card_univ]; exact himg_eq
    intro s1 s2 h
    exact (Finset.card_image_iff.mp hcard_eq) (Finset.mem_univ s1) (Finset.mem_univ s2) h
  -- Every live wire is hit by a UNIQUE slot!
  have hslot_uniq : ∀ w ∈ liveWires, ∃! s : Slot, slotTarget s = w := by
    intro w hw
    rw [hlive_eq_img] at hw
    rcases Finset.mem_image.mp hw with ⟨s, _, rfl⟩
    exact ⟨s, rfl, fun s' hs' => hslot_inj hs'⟩
  -- Key consequence: changing any live wire `w` that feeds into slot `s` CANNOT change any wire NOT downstream of `s`!
  -- Even simpler: if a gate `m` evaluates to the same value on two inputs `x, y` that agree on all inputs EXCEPT
  -- inputs whose UNIQUE outgoing slot is inside gate `m` (and its inputs!), then `C.wires x` and `C.wires y`
  -- agree on ALL wires outside those private inputs!
  -- Specifically, prove by strong induction on `m < C.size`:
  -- EVERY gate `m < C.size` has `op = GateOp.or` and its two inputs are one row `a ≠ u` and one col `b ≠ v`!
  have hgate_form : ∀ (m : Nat) (hm : m < C.size),
      (C.gates[m]'hm).op = GateOp.or ∧
      ∃ (a b : Fin N), a ≠ u ∧ b ≠ v ∧
        ((C.gates[m]'hm).inputs = [a.val, N + b.val] ∨ (C.gates[m]'hm).inputs = [N + b.val, a.val]) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      let gm := C.gates[m]'hm
      have hlen2 : gm.inputs.length = 2 := hgate_len2 ⟨m, hm⟩
      rcases List.length_eq_two.mp hlen2 with ⟨p, q, hpq⟩
      have hp_lt : p < W + m := by
        have := hB m hm p
        have hgd : gateAt C m = gm := by simp [gateAt, gm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
        rw [hgd, hpq] at this; exact this List.mem_cons_self
      have hq_lt : q < W + m := by
        have := hB m hm q
        have hgd : gateAt C m = gm := by simp [gateAt, gm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
        rw [hgd, hpq] at this; exact this (List.mem_cons_of_mem p List.mem_cons_self)
      have hp_ne_q : p ≠ q := by
        intro hEq
        let s0 : Slot := Sum.inr ⟨⟨⟨m, hm⟩, hall_liveG ⟨m, hm⟩⟩, ⟨0, by rw [hpq]; simp⟩⟩
        let s1 : Slot := Sum.inr ⟨⟨⟨m, hm⟩, hall_liveG ⟨m, hm⟩⟩, ⟨1, by rw [hpq]; simp⟩⟩
        have ht : slotTarget s0 = slotTarget s1 := by
          dsimp only [slotTarget, s0, s1]
          have h0 : (C.gates[m]'hm).inputs[0]'(by rw [hpq]; simp) = p := by simp [gm] at hpq; simp [hpq]
          have h1 : (C.gates[m]'hm).inputs[1]'(by rw [hpq]; simp) = q := by simp [gm] at hpq; simp [hpq]
          rw [h0, h1, hEq]
        have hs : s0 = s1 := hslot_inj ht
        have := Sigma.mk.inj_iff.mp (Sum.inr.inj hs)
        have hfin : (⟨0, by rw [hpq]; simp⟩ : Fin (C.gates[m]'hm).inputs.length) =
            ⟨1, by rw [hpq]; simp⟩ := eq_of_heq this.2
        have := congrArg Fin.val hfin; simp at this
      have hp_live : isLive W C k tap p :=
        isLive_gate_input ⟨m, hm⟩ (Finset.mem_filter.mp (hall_liveG ⟨m, hm⟩)).2 p (by rw [hpq]; exact List.mem_cons_self)
      have hq_live : isLive W C k tap q :=
        isLive_gate_input ⟨m, hm⟩ (Finset.mem_filter.mp (hall_liveG ⟨m, hm⟩)).2 q (by rw [hpq]; exact List.mem_cons_of_mem p List.mem_cons_self)
      -- Helper: characterize any wire `w < W + m` that is live!
      -- Either a live row `a ≠ u`, a live col `b ≠ v`, or a depth-1 OR gate `x_a ∨ y_b`!
      have hwire_eval : ∀ w < W + m, isLive W C k tap w →
          (∃ a : Fin N, a ≠ u ∧ w = a.val ∧ ∀ i j : Fin N, (C.wires (oneEach i j)).getD w false = decide (i = a)) ∨
          (∃ b : Fin N, b ≠ v ∧ w = N + b.val ∧ ∀ i j : Fin N, (C.wires (oneEach i j)).getD w false = decide (j = b)) ∨
          (∃ (r : Fin C.size) (a b : Fin N), r.val < m ∧ a ≠ u ∧ b ≠ v ∧ w = W + r.val ∧
            ((C.gates[r.val]'r.isLt).inputs = [a.val, N + b.val] ∨ (C.gates[r.val]'r.isLt).inputs = [N + b.val, a.val]) ∧
            ∀ i j : Fin N, (C.wires (oneEach i j)).getD w false = (decide (i = a) || decide (j = b))) := by
        intro w hw hlw
        by_cases hwN : w < N
        · left
          refine ⟨⟨w, hwN⟩, fun h => hu_dead (by have hv : w = u.val := congrArg Fin.val h; rwa [← hv]), rfl, fun i j => ?_⟩
          rw [wires_input_getD C _ w (by rw [oneEach_length]; omega), oneEach_getD_left i j ⟨w, hwN⟩]
          exact decide_eq_decide.mpr eq_comm
        · by_cases hwW : w < W
          · right; left
            refine ⟨⟨w - N, by omega⟩, fun h => hv_dead (by
              have hv : w - N = v.val := congrArg Fin.val h
              have heq : N + v.val = w := by omega
              rwa [heq]), by dsimp only; omega, fun i j => ?_⟩
            rw [wires_input_getD C _ w (by rw [oneEach_length]; omega)]
            have hweq : w = N + (w - N) := by omega
            conv_lhs => rw [hweq]
            rw [oneEach_getD_right i j ⟨w - N, by omega⟩]; exact decide_eq_decide.mpr eq_comm
          · right; right
            let r := w - W
            have hrm : r < m := by omega
            have hrC : r < C.size := by omega
            rcases ih r hrm hrC with ⟨hop_r, a, b, hau, hbv, hin_r⟩
            refine ⟨⟨r, hrC⟩, a, b, hrm, hau, hbv, by dsimp only [r]; omega, hin_r, fun i j => ?_⟩
            have hweq : w = W + r := by omega
            rw [hweq, wires_gate_getD C W hB (oneEach i j) (oneEach_length i j) r hrC, hop_r]
            rcases hin_r with h | h <;> rw [h]
            · simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
              rw [wires_input_getD C _ a.val (by rw [oneEach_length]; omega),
                  wires_input_getD C _ (N + b.val) (by rw [oneEach_length]; omega),
                  oneEach_getD_left, oneEach_getD_right]
              congr 1 <;> exact decide_eq_decide.mpr eq_comm
            · simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
              rw [wires_input_getD C _ a.val (by rw [oneEach_length]; omega),
                  wires_input_getD C _ (N + b.val) (by rw [oneEach_length]; omega),
                  oneEach_getD_left, oneEach_getD_right]
              rw [Bool.or_comm]; congr 1 <;> exact decide_eq_decide.mpr eq_comm
      -- Helper: if `x` and `y` have the same value on wire `W + m`, AND agree on every live input NOT in the
      -- private support `Supp` of `{p, q}` (i.e. inputs whose ONLY slot is in gate `m` or in a gate `p`/`q`),
      -- then `x` and `y` agree on EVERY tap!!
      -- More concretely: define `privWire (w : Nat) : Prop` = `w = p ∨ w = q ∨ (p ≥ W ∧ w ∈ inputs(p-W)) ∨ (q ≥ W ∧ w ∈ inputs(q-W))`.
      -- Any wire `z` with `¬ privWire z` agrees on `x` and `y` whenever `x, y` agree on `W + m` and on all non-private inputs!
      have hagree_outside : ∀ (x y : List Bool) (hx : x.length = W) (hy : y.length = W),
          (∀ w < W, isLive W C k tap w →
            w ≠ p → w ≠ q →
            (∀ r : Fin C.size, W + r.val = p → w ∉ (C.gates[r.val]'r.isLt).inputs) →
            (∀ r : Fin C.size, W + r.val = q → w ∉ (C.gates[r.val]'r.isLt).inputs) →
            x.getD w false = y.getD w false) →
          (C.wires x).getD (W + m) false = (C.wires y).getD (W + m) false →
          ∀ h : Fin k, (C.wires x).getD (tap h) false = (C.wires y).getD (tap h) false := by
        intro x y hx hy hin_eq hgm_eq
        -- Show every wire `z < W + C.size` that is live and NOT in `{p, q}` and NOT an input of `p` or `q` agrees on `x` and `y`!
        let isPriv : Nat → Prop := fun z =>
          z = p ∨ z = q ∨
          (∃ r : Fin C.size, W + r.val = p ∧ z ∈ (C.gates[r.val]'r.isLt).inputs) ∨
          (∃ r : Fin C.size, W + r.val = q ∧ z ∈ (C.gates[r.val]'r.isLt).inputs)
        have hno_tap_priv : ∀ h : Fin k, ¬ isPriv (tap h) := by
          intro h hpv
          have hslot_ne : ∀ (j : Fin C.size) (idx : Fin (C.gates[j.val]'j.isLt).inputs.length),
              tap h ≠ (C.gates[j.val]'j.isLt).inputs[idx.val]'idx.isLt := by
            intro j idx hEq
            have := hslot_inj (a₁ := Sum.inl h) (a₂ := Sum.inr ⟨⟨j, hall_liveG j⟩, idx⟩) hEq
            cases this
          rcases hpv with h1 | h1 | ⟨r, _, hmem⟩ | ⟨r, _, hmem⟩
          · exact hslot_ne ⟨m, hm⟩ ⟨0, by rw [hpq]; simp⟩ (by simpa [gm, hpq] using h1)
          · exact hslot_ne ⟨m, hm⟩ ⟨1, by rw [hpq]; simp⟩ (by simpa [gm, hpq] using h1)
          · rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, hEq⟩
            exact hslot_ne r ⟨idx, hidx⟩ hEq.symm
          · rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, hEq⟩
            exact hslot_ne r ⟨idx, hidx⟩ hEq.symm
        have hwire_eq : ∀ z < W + C.size, isLive W C k tap z → ¬ isPriv z →
            (C.wires x).getD z false = (C.wires y).getD z false := by
          intro z
          induction z using Nat.strong_induction_on with
          | ind z ihz =>
            intro hz hlive hnp
            by_cases hzW : z < W
            · rw [wires_input_getD C x z (by omega), wires_input_getD C y z (by omega)]
              exact hin_eq z hzW hlive (fun h => hnp (Or.inl h)) (fun h => hnp (Or.inr (Or.inl h)))
                (fun r hr hmem => hnp (Or.inr (Or.inr (Or.inl ⟨r, hr, hmem⟩))))
                (fun r hr hmem => hnp (Or.inr (Or.inr (Or.inr ⟨r, hr, hmem⟩))))
            · by_cases hzm : z = W + m
              · rw [hzm]; exact hgm_eq
              · let j := z - W
                have hj : j < C.size := by omega
                have hzeq : z = W + j := by omega
                have hjm : j ≠ m := fun h => hzm (by omega)
                rw [hzeq, wires_gate_getD C W hB x hx j hj, wires_gate_getD C W hB y hy j hj]
                congr 1
                refine List.map_congr_left (fun i hi => ?_)
                have hi_lt : i < W + j := by
                  have := hB j hj i
                  have hgd : gateAt C j = C.gates[j]'hj := by
                    simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
                  rw [hgd] at this; exact this hi
                have hi_live : isLive W C k tap i :=
                  isLive_gate_input ⟨j, hj⟩ (by rwa [← hzeq]) i hi
                -- `i` cannot be private, because its unique slot is in gate `j ≠ m, p-W, q-W`!
                have hi_np : ¬ isPriv i := by
                  rcases List.mem_iff_getElem.mp hi with ⟨idx, hidx, hEq⟩
                  intro hip
                  have hslot_eq_chk : ∀ (j2 : Fin C.size) (idx2 : Fin (C.gates[j2.val]'j2.isLt).inputs.length),
                      (C.gates[j2.val]'j2.isLt).inputs[idx2.val]'idx2.isLt = i → j2.val = j := by
                    intro j2 idx2 h2
                    have hs := hslot_inj (a₁ := Sum.inr ⟨⟨j2, hall_liveG j2⟩, idx2⟩)
                      (a₂ := Sum.inr ⟨⟨⟨j, hj⟩, hall_liveG ⟨j, hj⟩⟩, ⟨idx, hidx⟩⟩) (h2.trans hEq.symm)
                    have hsig := Sigma.mk.inj_iff.mp (Sum.inr.inj hs)
                    exact congrArg (fun x => x.1.val) hsig.1
                  rcases hip with h1 | h1 | ⟨r, hr, hmem⟩ | ⟨r, hr, hmem⟩
                  · exact hjm (hslot_eq_chk ⟨m, hm⟩ ⟨0, by rw [hpq]; simp⟩ (by simpa [gm, hpq] using h1.symm)).symm
                  · exact hjm (hslot_eq_chk ⟨m, hm⟩ ⟨1, by rw [hpq]; simp⟩ (by simpa [gm, hpq] using h1.symm)).symm
                  · rcases List.mem_iff_getElem.mp hmem with ⟨idx2, hidx2, hEq2⟩
                    have hrj := hslot_eq_chk r ⟨idx2, hidx2⟩ hEq2
                    exact hnp (Or.inl (by omega))
                  · rcases List.mem_iff_getElem.mp hmem with ⟨idx2, hidx2, hEq2⟩
                    have hrj := hslot_eq_chk r ⟨idx2, hidx2⟩ hEq2
                    exact hnp (Or.inr (Or.inl (by omega)))
                exact ihz i (by omega) (by omega) hi_live hi_np
        intro h
        exact hwire_eq (tap h) (htap_lt h) (isLive_tap h) (hno_tap_priv h)
      -- Helper: show two rows `a1 ≠ a2` CANNOT agree on `oneEach a1 j` and `oneEach a2 j` on all taps for all `j ≠ b_excl`!
      have hno_row_pair : ∀ (a1 a2 : Fin N) (b_excl : Fin N), a1 ≠ a2 →
          (∀ j : Fin N, j ≠ b_excl →
            ∀ h : Fin k, (C.wires (oneEach a1 j)).getD (tap h) false = (C.wires (oneEach a2 j)).getD (tap h) false) →
          False := by
        intro a1 a2 b_excl hne hall
        rcases exists_dot_Q_diff_avoiding hd Q (label a1) (label a2) (fun h => hne (label.injective h)) (label b_excl) with ⟨y, hy_ne, hy_diff⟩
        let j := label.symm y
        have hj_ne : j ≠ b_excl := fun h => hy_ne (by rw [← h, label.apply_symm_apply])
        have htap_eq : (fun h => (C.wires (oneEach a1 j)).getD (tap h) false) =
            (fun h => (C.wires (oneEach a2 j)).getD (tap h) false) := funext (hall j hj_ne)
        have hL := congrArg L htap_eq
        rw [heval a1 j, heval a2 j, label.apply_symm_apply] at hL
        rcases zmod2_eq_zero_or_one (dot d (label a1) y + Q (label a1)) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (dot d (label a2) y + Q (label a2)) with h2 | h2
        · exact hy_diff (h1.trans h2.symm)
        · simp [h1, h2] at hL
        · simp [h1, h2] at hL
        · exact hy_diff (h1.trans h2.symm)
      have hno_col_pair : ∀ (b1 b2 : Fin N) (a_excl : Fin N), b1 ≠ b2 →
          (∀ i : Fin N, i ≠ a_excl →
            ∀ h : Fin k, (C.wires (oneEach i b1)).getD (tap h) false = (C.wires (oneEach i b2)).getD (tap h) false) →
          False := by
        intro b1 b2 a_excl hne hall
        rcases exists_dot_diff_avoiding hd (label b1) (label b2) (fun h => hne (label.injective h)) (label a_excl) with ⟨x, hx_ne, hx_diff⟩
        let i := label.symm x
        have hi_ne : i ≠ a_excl := fun h => hx_ne (by rw [← h, label.apply_symm_apply])
        have htap_eq : (fun h => (C.wires (oneEach i b1)).getD (tap h) false) =
            (fun h => (C.wires (oneEach i b2)).getD (tap h) false) := funext (hall i hi_ne)
        have hL := congrArg L htap_eq
        rw [heval i b1, heval i b2, label.apply_symm_apply, dot_comm d x (label b1), dot_comm d x (label b2)] at hL
        have hxQ : dot d (label b1) x + Q x ≠ dot d (label b2) x + Q x := fun h => hx_diff (add_right_cancel h)
        rcases zmod2_eq_zero_or_one (dot d (label b1) x + Q x) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (dot d (label b2) x + Q x) with h2 | h2
        · exact hxQ (h1.trans h2.symm)
        · simp [h1, h2] at hL
        · simp [h1, h2] at hL
        · exact hxQ (h1.trans h2.symm)
      -- Helper: `oneEach a1 j` and `oneEach a2 j` agree on every wire `w < W` with `w ≠ a1.val` and `w ≠ a2.val`!
      have hrow_diff_in : ∀ (a1 a2 j : Fin N) (w : Nat) (hw : w < W),
          w ≠ a1.val → w ≠ a2.val → (oneEach a1 j).getD w false = (oneEach a2 j).getD w false := by
        intro a1 a2 j w hw h1 h2
        by_cases hwN : w < N
        · rw [oneEach_getD_left a1 j ⟨w, hwN⟩, oneEach_getD_left a2 j ⟨w, hwN⟩]
          have hn1 : (⟨w, hwN⟩ : Fin N) ≠ a1 := fun h => h1 (congrArg Fin.val h)
          have hn2 : (⟨w, hwN⟩ : Fin N) ≠ a2 := fun h => h2 (congrArg Fin.val h)
          simp [hn1, hn2]
        · have hweq : w = N + (w - N) := by omega
          rw [hweq, oneEach_getD_right a1 j ⟨w - N, by omega⟩, oneEach_getD_right a2 j ⟨w - N, by omega⟩]
      have hcol_diff_in : ∀ (i b1 b2 : Fin N) (w : Nat) (hw : w < W),
          w ≠ N + b1.val → w ≠ N + b2.val → (oneEach i b1).getD w false = (oneEach i b2).getD w false := by
        intro i b1 b2 w hw h1 h2
        by_cases hwN : w < N
        · rw [oneEach_getD_left i b1 ⟨w, hwN⟩, oneEach_getD_left i b2 ⟨w, hwN⟩]
        · have hweq : w = N + (w - N) := by omega
          rw [hweq, oneEach_getD_right i b1 ⟨w - N, by omega⟩, oneEach_getD_right i b2 ⟨w - N, by omega⟩]
          have hn1 : (⟨w - N, by omega⟩ : Fin N) ≠ b1 := fun h => h1 (by have hv : w - N = b1.val := congrArg Fin.val h; omega)
          have hn2 : (⟨w - N, by omega⟩ : Fin N) ≠ b2 := fun h => h2 (by have hv : w - N = b2.val := congrArg Fin.val h; omega)
          simp [hn1, hn2]
      -- Now evaluate gate `m` via `wires_gate_getD` and rule out EVERY invalid combination!
      have hgm_op := (hM gm (List.getElem_mem hm)).1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgm_op
      have hgm_eval : ∀ i j : Fin N,
          (C.wires (oneEach i j)).getD (W + m) false =
          gm.op.eval [(C.wires (oneEach i j)).getD p false, (C.wires (oneEach i j)).getD q false] := by
        intro i j
        rw [wires_gate_getD C W hB (oneEach i j) (oneEach_length i j) m hm]
        change gm.op.eval (gm.inputs.map _) = _
        rw [hpq]; rfl
      -- Classify p and q!
      rcases hwire_eval p hp_lt hp_live with
        ⟨ap, hap_u, hp_eq, hp_ev⟩ | ⟨bp, hbp_v, hp_eq, hp_ev⟩ | ⟨rp, ap, bp, hrp_lt, hap_u, hbp_v, hp_eq, hp_in, hp_ev⟩ <;>
      rcases hwire_eval q hq_lt hq_live with
        ⟨aq, haq_u, hq_eq, hq_ev⟩ | ⟨bq, hbq_v, hq_eq, hq_ev⟩ | ⟨rq, aq, bq, hrq_lt, haq_u, hbq_v, hq_eq, hq_in, hq_ev⟩
      · -- (row ap, row aq): impossible for both AND and OR!
        have hne : ap ≠ aq := fun h => hp_ne_q (by rw [hp_eq, hq_eq, h])
        exfalso
        rcases hgm_op with hop | hop
        · -- AND: always false! Compare ap vs u!
          refine hno_row_pair ap u v hap_u (fun j _ => hagree_outside _ _ (oneEach_length _ _) (oneEach_length _ _) ?_ ?_)
          · intro w hw hlw hwp _ _ _; exact hrow_diff_in ap u j w hw (fun h => hwp (h.trans hp_eq.symm)) (fun h => hu_dead (by simpa [h] using hlw))
          · rw [hgm_eval, hgm_eval, hop, hp_ev, hp_ev, hq_ev, hq_ev]
            simp [GateOp.eval, hne, hap_u, hap_u.symm]
        · -- OR: true on both ap and aq for all j!
          refine hno_row_pair ap aq v hne (fun j _ => hagree_outside _ _ (oneEach_length _ _) (oneEach_length _ _) ?_ ?_)
          · intro w hw _ hwp hwq _ _; exact hrow_diff_in ap aq j w hw (fun h => hwp (h.trans hp_eq.symm)) (fun h => hwq (h.trans hq_eq.symm))
          · rw [hgm_eval, hgm_eval, hop, hp_ev, hp_ev, hq_ev, hq_ev]
            simp [GateOp.eval]
      · -- (row ap, col bq): ONLY valid if op = OR!
        rcases hgm_op with hop | hop
        · -- AND: false for all j ≠ bq, matches u!
          exfalso
          refine hno_row_pair ap u bq hap_u (fun j hj => hagree_outside _ _ (oneEach_length _ _) (oneEach_length _ _) ?_ ?_)
          · intro w hw hlw hwp _ _ _; exact hrow_diff_in ap u j w hw (fun h => hwp (h.trans hp_eq.symm)) (fun h => hu_dead (by simpa [h] using hlw))
          · rw [hgm_eval, hgm_eval, hop, hp_ev, hp_ev, hq_ev, hq_ev]
            simp [GateOp.eval, hj]
        · exact ⟨hop, ap, bq, hap_u, hbq_v, Or.inl (by rw [hpq, hp_eq, hq_eq])⟩
      · -- (row ap, gate (aq ∨ bq)): impossible for both AND and OR!
        exfalso
        have hne_a : ap ≠ aq := by
          intro hEq
          have hmem_aq : aq.val ∈ (C.gates[rq.val]'rq.isLt).inputs := by
            rcases hq_in with h | h <;> rw [h] <;> simp
          rcases List.mem_iff_getElem.mp hmem_aq with ⟨idx, hidx, hidx_eq⟩
          have hs := hslot_inj (a₁ := Sum.inr ⟨⟨⟨m, hm⟩, hall_liveG ⟨m, hm⟩⟩, ⟨0, by rw [hpq]; simp⟩⟩)
            (a₂ := Sum.inr ⟨⟨rq, hall_liveG rq⟩, ⟨idx, hidx⟩⟩)
            (by
              dsimp only [slotTarget]
              have h0 : (C.gates[m]'hm).inputs[0]'(by rw [hpq]; simp) = p := by simp [gm] at hpq; simp [hpq]
              rw [h0, hidx_eq, hp_eq, hEq])
          have hsig := Sigma.mk.inj_iff.mp (Sum.inr.inj hs)
          have : m = rq.val := congrArg (fun x => x.1.val) hsig.1
          omega
        rcases hgm_op with hop | hop
        · -- AND: on ap vs u, for j ≠ bq, gate q is false (since ap ≠ aq and u ≠ aq)!
          refine hno_row_pair ap u bq hap_u (fun j hj => hagree_outside _ _ (oneEach_length _ _) (oneEach_length _ _) ?_ ?_)
          · intro w hw hlw hwp _ _ _; exact hrow_diff_in ap u j w hw (fun h => hwp (h.trans hp_eq.symm)) (fun h => hu_dead (by simpa [h] using hlw))
          · rw [hgm_eval, hgm_eval, hop, hp_ev, hp_ev, hq_ev, hq_ev]
            simp [GateOp.eval, hne_a, hj, hap_u.symm]
        · -- OR: on ap vs aq, true for all j!
          refine hno_row_pair ap aq v hne_a (fun j _ => hagree_outside _ _ (oneEach_length _ _) (oneEach_length _ _) ?_ ?_)
          · intro w hw _ hwp _ _ hrq_n
            have hmem_aq : aq.val ∈ (C.gates[rq.val]'rq.isLt).inputs := by rcases hq_in with h | h <;> rw [h] <;> simp
            exact hrow_diff_in ap aq j w hw (fun h => hwp (h.trans hp_eq.symm)) (fun h => hrq_n rq hq_eq.symm (h ▸ hmem_aq))
          · rw [hgm_eval, hgm_eval, hop, hp_ev, hp_ev, hq_ev, hq_ev]
            simp [GateOp.eval]
      · -- (col bp, row aq): ONLY valid if op = OR!
        rcases hgm_op with hop | hop
        · exfalso
          refine hno_row_pair aq u bp haq_u (fun j hj => hagree_outside _ _ (oneEach_length _ _) (oneEach_length _ _) ?_ ?_)
          · intro w hw hlw _ hwq _ _; exact hrow_diff_in aq u j w hw (fun h => hwq (h.trans hq_eq.symm)) (fun h => hu_dead (by simpa [h] using hlw))
          · rw [hgm_eval, hgm_eval, hop, hp_ev, hp_ev, hq_ev, hq_ev]
            simp [GateOp.eval, hj]
        · exact ⟨hop, aq, bp, haq_u, hbp_v, Or.inr (by rw [hpq, hp_eq, hq_eq])⟩
      · -- (col bp, col bq): impossible for both AND and OR!
        have hne : bp ≠ bq := fun h => hp_ne_q (by rw [hp_eq, hq_eq, h])
        exfalso
        rcases hgm_op with hop | hop
        · refine hno_col_pair bp v u hbp_v (fun i _ => hagree_outside _ _ (oneEach_length _ _) (oneEach_length _ _) ?_ ?_)
          · intro w hw hlw hwp _ _ _; exact hcol_diff_in i bp v w hw (fun h => hwp (h.trans hp_eq.symm)) (fun h => hv_dead (by simpa [h] using hlw))
          · rw [hgm_eval, hgm_eval, hop, hp_ev, hp_ev, hq_ev, hq_ev]
            simp [GateOp.eval, hne, hbp_v, hbp_v.symm]
        · refine hno_col_pair bp bq u hne (fun i _ => hagree_outside _ _ (oneEach_length _ _) (oneEach_length _ _) ?_ ?_)
          · intro w hw _ hwp hwq _ _; exact hcol_diff_in i bp bq w hw (fun h => hwp (h.trans hp_eq.symm)) (fun h => hwq (h.trans hq_eq.symm))
          · rw [hgm_eval, hgm_eval, hop, hp_ev, hp_ev, hq_ev, hq_ev]
            simp [GateOp.eval]
      · -- (col bp, gate (aq ∨ bq)): impossible!
        exfalso
        have hne_b : bp ≠ bq := by
          intro hEq
          have hmem_bq : N + bq.val ∈ (C.gates[rq.val]'rq.isLt).inputs := by
            rcases hq_in with h | h <;> rw [h] <;> simp
          rcases List.mem_iff_getElem.mp hmem_bq with ⟨idx, hidx, hidx_eq⟩
          have hs := hslot_inj (a₁ := Sum.inr ⟨⟨⟨m, hm⟩, hall_liveG ⟨m, hm⟩⟩, ⟨0, by rw [hpq]; simp⟩⟩)
            (a₂ := Sum.inr ⟨⟨rq, hall_liveG rq⟩, ⟨idx, hidx⟩⟩)
            (by
              dsimp only [slotTarget]
              have h0 : (C.gates[m]'hm).inputs[0]'(by rw [hpq]; simp) = p := by simp [gm] at hpq; simp [hpq]
              rw [h0, hidx_eq, hp_eq, hEq])
          have hsig := Sigma.mk.inj_iff.mp (Sum.inr.inj hs)
          have : m = rq.val := congrArg (fun x => x.1.val) hsig.1
          omega
        rcases hgm_op with hop | hop
        · refine hno_col_pair bp v aq hbp_v (fun i hi => hagree_outside _ _ (oneEach_length _ _) (oneEach_length _ _) ?_ ?_)
          · intro w hw hlw hwp _ _ _; exact hcol_diff_in i bp v w hw (fun h => hwp (h.trans hp_eq.symm)) (fun h => hv_dead (by simpa [h] using hlw))
          · rw [hgm_eval, hgm_eval, hop, hp_ev, hp_ev, hq_ev, hq_ev]
            simp [GateOp.eval, hi, hne_b, hbp_v.symm]
        · refine hno_col_pair bp bq u hne_b (fun i _ => hagree_outside _ _ (oneEach_length _ _) (oneEach_length _ _) ?_ ?_)
          · intro w hw _ hwp _ _ hrq_n
            have hmem_bq : N + bq.val ∈ (C.gates[rq.val]'rq.isLt).inputs := by rcases hq_in with h | h <;> rw [h] <;> simp
            exact hcol_diff_in i bp bq w hw (fun h => hwp (h.trans hp_eq.symm)) (fun h => hrq_n rq hq_eq.symm (h ▸ hmem_bq))
          · rw [hgm_eval, hgm_eval, hop, hp_ev, hp_ev, hq_ev, hq_ev]
            simp [GateOp.eval]
      · -- (gate (ap ∨ bp), row aq): impossible!
        exfalso
        have hne_a : ap ≠ aq := by
          intro hEq
          have hmem_ap : ap.val ∈ (C.gates[rp.val]'rp.isLt).inputs := by rcases hp_in with h | h <;> rw [h] <;> simp
          rcases List.mem_iff_getElem.mp hmem_ap with ⟨idx, hidx, hidx_eq⟩
          have hs := hslot_inj (a₁ := Sum.inr ⟨⟨⟨m, hm⟩, hall_liveG ⟨m, hm⟩⟩, ⟨1, by rw [hpq]; simp⟩⟩)
            (a₂ := Sum.inr ⟨⟨rp, hall_liveG rp⟩, ⟨idx, hidx⟩⟩)
            (by
              dsimp only [slotTarget]
              have h1 : (C.gates[m]'hm).inputs[1]'(by rw [hpq]; simp) = q := by simp [gm] at hpq; simp [hpq]
              rw [h1, hidx_eq, hq_eq, hEq])
          have hsig := Sigma.mk.inj_iff.mp (Sum.inr.inj hs)
          have : m = rp.val := congrArg (fun x => x.1.val) hsig.1
          omega
        rcases hgm_op with hop | hop
        · refine hno_row_pair aq u bp haq_u (fun j hj => hagree_outside _ _ (oneEach_length _ _) (oneEach_length _ _) ?_ ?_)
          · intro w hw hlw _ hwq _ _; exact hrow_diff_in aq u j w hw (fun h => hwq (h.trans hq_eq.symm)) (fun h => hu_dead (by simpa [h] using hlw))
          · rw [hgm_eval, hgm_eval, hop, hp_ev, hp_ev, hq_ev, hq_ev]
            simp [GateOp.eval, hne_a.symm, hj, haq_u.symm]
        · refine hno_row_pair ap aq v hne_a (fun j _ => hagree_outside _ _ (oneEach_length _ _) (oneEach_length _ _) ?_ ?_)
          · intro w hw _ _ hwq hrp_n _
            have hmem_ap : ap.val ∈ (C.gates[rp.val]'rp.isLt).inputs := by rcases hp_in with h | h <;> rw [h] <;> simp
            exact hrow_diff_in ap aq j w hw (fun h => hrp_n rp hp_eq.symm (h ▸ hmem_ap)) (fun h => hwq (h.trans hq_eq.symm))
          · rw [hgm_eval, hgm_eval, hop, hp_ev, hp_ev, hq_ev, hq_ev]
            simp [GateOp.eval]
      · -- (gate (ap ∨ bp), col bq): impossible!
        exfalso
        have hne_b : bp ≠ bq := by
          intro hEq
          have hmem_bp : N + bp.val ∈ (C.gates[rp.val]'rp.isLt).inputs := by rcases hp_in with h | h <;> rw [h] <;> simp
          rcases List.mem_iff_getElem.mp hmem_bp with ⟨idx, hidx, hidx_eq⟩
          have hs := hslot_inj (a₁ := Sum.inr ⟨⟨⟨m, hm⟩, hall_liveG ⟨m, hm⟩⟩, ⟨1, by rw [hpq]; simp⟩⟩)
            (a₂ := Sum.inr ⟨⟨rp, hall_liveG rp⟩, ⟨idx, hidx⟩⟩)
            (by
              dsimp only [slotTarget]
              have h1 : (C.gates[m]'hm).inputs[1]'(by rw [hpq]; simp) = q := by simp [gm] at hpq; simp [hpq]
              rw [h1, hidx_eq, hq_eq, hEq])
          have hsig := Sigma.mk.inj_iff.mp (Sum.inr.inj hs)
          have : m = rp.val := congrArg (fun x => x.1.val) hsig.1
          omega
        rcases hgm_op with hop | hop
        · refine hno_col_pair bq v ap hbq_v (fun i hi => hagree_outside _ _ (oneEach_length _ _) (oneEach_length _ _) ?_ ?_)
          · intro w hw hlw _ hwq _ _; exact hcol_diff_in i bq v w hw (fun h => hwq (h.trans hq_eq.symm)) (fun h => hv_dead (by simpa [h] using hlw))
          · rw [hgm_eval, hgm_eval, hop, hp_ev, hp_ev, hq_ev, hq_ev]
            simp [GateOp.eval, hi, hne_b.symm, hbq_v.symm]
        · refine hno_col_pair bp bq u hne_b (fun i _ => hagree_outside _ _ (oneEach_length _ _) (oneEach_length _ _) ?_ ?_)
          · intro w hw _ _ hwq hrp_n _
            have hmem_bp : N + bp.val ∈ (C.gates[rp.val]'rp.isLt).inputs := by rcases hp_in with h | h <;> rw [h] <;> simp
            exact hcol_diff_in i bp bq w hw (fun h => hrp_n rp hp_eq.symm (h ▸ hmem_bp)) (fun h => hwq (h.trans hq_eq.symm))
          · rw [hgm_eval, hgm_eval, hop, hp_ev, hp_ev, hq_ev, hq_ev]
            simp [GateOp.eval]
      · -- (gate (ap ∨ bp), gate (aq ∨ bq)): impossible!
        exfalso
        have hrp_ne_rq : rp ≠ rq := fun h => hp_ne_q (by rw [hp_eq, hq_eq, h])
        have hne_a : ap ≠ aq := by
          intro hEq
          have hmem_ap : ap.val ∈ (C.gates[rp.val]'rp.isLt).inputs := by rcases hp_in with h | h <;> rw [h] <;> simp
          have hmem_aq : aq.val ∈ (C.gates[rq.val]'rq.isLt).inputs := by rcases hq_in with h | h <;> rw [h] <;> simp
          rcases List.mem_iff_getElem.mp hmem_ap with ⟨i1, hi1, he1⟩
          rcases List.mem_iff_getElem.mp hmem_aq with ⟨i2, hi2, he2⟩
          have hs := hslot_inj (a₁ := Sum.inr ⟨⟨rp, hall_liveG rp⟩, ⟨i1, hi1⟩⟩)
            (a₂ := Sum.inr ⟨⟨rq, hall_liveG rq⟩, ⟨i2, hi2⟩⟩) (by dsimp [slotTarget]; rw [he1, he2, hEq])
          have hsig := Sigma.mk.inj_iff.mp (Sum.inr.inj hs)
          exact hrp_ne_rq (congrArg Subtype.val hsig.1)
        rcases hgm_op with hop | hop
        · -- AND: on ap vs u, for j ≠ bq, gate q is false (since ap ≠ aq and u ≠ aq)!
          refine hno_row_pair ap u bq hap_u (fun j hj => hagree_outside _ _ (oneEach_length _ _) (oneEach_length _ _) ?_ ?_)
          · intro w hw hlw _ _ hrp_n _
            have hmem_ap : ap.val ∈ (C.gates[rp.val]'rp.isLt).inputs := by rcases hp_in with h | h <;> rw [h] <;> simp
            exact hrow_diff_in ap u j w hw (fun h => hrp_n rp hp_eq.symm (h ▸ hmem_ap)) (fun h => hu_dead (by simpa [h] using hlw))
          · rw [hgm_eval, hgm_eval, hop, hp_ev, hp_ev, hq_ev, hq_ev]
            simp [GateOp.eval, hne_a, hj, haq_u.symm]
        · -- OR: on ap vs aq, true for all j!
          refine hno_row_pair ap aq v hne_a (fun j _ => hagree_outside _ _ (oneEach_length _ _) (oneEach_length _ _) ?_ ?_)
          · intro w hw _ _ _ hrp_n hrq_n
            have hmem_ap : ap.val ∈ (C.gates[rp.val]'rp.isLt).inputs := by rcases hp_in with h | h <;> rw [h] <;> simp
            have hmem_aq : aq.val ∈ (C.gates[rq.val]'rq.isLt).inputs := by rcases hq_in with h | h <;> rw [h] <;> simp
            exact hrow_diff_in ap aq j w hw (fun h => hrp_n rp hp_eq.symm (h ▸ hmem_ap)) (fun h => hrq_n rq hq_eq.symm (h ▸ hmem_aq))
          · rw [hgm_eval, hgm_eval, hop, hp_ev, hp_ev, hq_ev, hq_ev]
            simp [GateOp.eval]
  -- Extract rowOf, colOf : Fin g → Fin N!
  have hCglen : C.gates.length = g := hCsize_eq
  let rowOf : Fin g → Fin N := fun r => (hgate_form r.val (by omega)).2.choose
  let colOf : Fin g → Fin N := fun r => (hgate_form r.val (by omega)).2.choose_spec.choose
  have hrc : ∀ (r : Fin g) (hr : r.val < C.gates.length),
      (C.gates[r.val]'hr).op = GateOp.or ∧
      rowOf r ≠ u ∧ colOf r ≠ v ∧
      ((C.gates[r.val]'hr).inputs = [(rowOf r).val, N + (colOf r).val] ∨
       (C.gates[r.val]'hr).inputs = [N + (colOf r).val, (rowOf r).val]) := by
    intro r hr
    exact ⟨(hgate_form r.val hr).1, (hgate_form r.val hr).2.choose_spec.choose_spec⟩
  have hrow_in_gate : ∀ (r : Fin g) (hr : r.val < C.gates.length), (rowOf r).val ∈ (C.gates[r.val]'hr).inputs := by
    intro r hr; rcases (hrc r hr).2.2.2 with h | h <;> rw [h] <;> simp
  have hcol_in_gate : ∀ (r : Fin g) (hr : r.val < C.gates.length), N + (colOf r).val ∈ (C.gates[r.val]'hr).inputs := by
    intro r hr; rcases (hrc r hr).2.2.2 with h | h <;> rw [h] <;> simp
  have hrow_inj : Function.Injective rowOf := by
    intro r1 r2 hEq
    have hr1 : r1.val < C.size := by omega
    have hr2 : r2.val < C.size := by omega
    rcases List.mem_iff_getElem.mp (hrow_in_gate r1 hr1) with ⟨i1, hi1, he1⟩
    rcases List.mem_iff_getElem.mp (hrow_in_gate r2 hr2) with ⟨i2, hi2, he2⟩
    have hs := hslot_inj
      (a₁ := Sum.inr ⟨⟨⟨r1.val, hr1⟩, hall_liveG ⟨r1.val, hr1⟩⟩, ⟨i1, hi1⟩⟩)
      (a₂ := Sum.inr ⟨⟨⟨r2.val, hr2⟩, hall_liveG ⟨r2.val, hr2⟩⟩, ⟨i2, hi2⟩⟩)
      (by dsimp only [slotTarget]; exact he1.trans (by rw [hEq]; exact he2.symm))
    have hsig := Sigma.mk.inj_iff.mp (Sum.inr.inj hs)
    exact Fin.ext (congrArg (fun x => x.1.val) hsig.1)
  have hcol_inj : Function.Injective colOf := by
    intro r1 r2 hEq
    have hr1 : r1.val < C.size := by omega
    have hr2 : r2.val < C.size := by omega
    rcases List.mem_iff_getElem.mp (hcol_in_gate r1 hr1) with ⟨i1, hi1, he1⟩
    rcases List.mem_iff_getElem.mp (hcol_in_gate r2 hr2) with ⟨i2, hi2, he2⟩
    have hs := hslot_inj
      (a₁ := Sum.inr ⟨⟨⟨r1.val, hr1⟩, hall_liveG ⟨r1.val, hr1⟩⟩, ⟨i1, hi1⟩⟩)
      (a₂ := Sum.inr ⟨⟨⟨r2.val, hr2⟩, hall_liveG ⟨r2.val, hr2⟩⟩, ⟨i2, hi2⟩⟩)
      (by dsimp only [slotTarget]; exact he1.trans (by rw [hEq]; exact he2.symm))
    have hsig := Sigma.mk.inj_iff.mp (Sum.inr.inj hs)
    exact Fin.ext (congrArg (fun x => x.1.val) hsig.1)
  -- No gate wire is an input to ANY gate (since all gate inputs are < W)!
  have hgate_not_input : ∀ (r : Fin g) (j : Fin C.size), W + r.val ∉ (C.gates[j.val]'j.isLt).inputs := by
    intro r j hmem
    have hlt : W + r.val < W := by
      rcases (hrc ⟨j.val, by omega⟩ j.isLt).2.2.2 with h | h <;> rw [h] at hmem <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem <;>
        rcases hmem with h1 | h1 <;> omega
    omega
  refine ⟨u, v, rowOf, colOf, hCsize_eq, fun i hi => hdead_row i u hi hu_dead, fun j hj => hdead_col j v hj hv_dead, hrow_inj, hcol_inj,
          fun r => (hrc r (by omega)).2.1, fun r => (hrc r (by omega)).2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · -- Gate evaluation: wire `W + r` = `(i == rowOf r) || (j == colOf r)`!
    intro r i j
    have hrC : r.val < C.size := by omega
    rw [wires_gate_getD C W hB (oneEach i j) (oneEach_length i j) r.val hrC, (hrc r hrC).1]
    rcases (hrc r hrC).2.2.2 with h | h <;> rw [h]
    · simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
      rw [wires_input_getD C _ (rowOf r).val (by rw [oneEach_length]; omega),
          wires_input_getD C _ (N + (colOf r).val) (by rw [oneEach_length]; omega),
          oneEach_getD_left, oneEach_getD_right]
      congr 1 <;> exact decide_eq_decide.mpr eq_comm
    · simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
      rw [wires_input_getD C _ (rowOf r).val (by rw [oneEach_length]; omega),
          wires_input_getD C _ (N + (colOf r).val) (by rw [oneEach_length]; omega),
          oneEach_getD_left, oneEach_getD_right]
      rw [Bool.or_comm]; congr 1 <;> exact decide_eq_decide.mpr eq_comm
  · -- Every gate wire `W + r` is a UNIQUE tap!
    intro r
    have hmem : W + r.val ∈ liveWires :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨r.val, by omega⟩, hall_liveG ⟨r.val, by omega⟩, rfl⟩)
    rcases hslot_uniq (W + r.val) hmem with ⟨s, hs_eq, hs_uniq⟩
    cases s with
    | inl h =>
      exact ⟨h, hs_eq, fun h' hh' => Sum.inl.inj (hs_uniq (Sum.inl h') hh')⟩
    | inr p =>
      exfalso
      exact hgate_not_input r p.1.1 (by rw [← hs_eq]; exact List.getElem_mem p.2.isLt)
  · -- Every unmatched live row `i ≠ u` is a UNIQUE tap!
    intro i hiu hnom
    have hmem : i.val ∈ liveWires :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrow_live i hiu⟩, rfl⟩)
    rcases hslot_uniq i.val hmem with ⟨s, hs_eq, hs_uniq⟩
    cases s with
    | inl h =>
      exact ⟨h, hs_eq, fun h' hh' => Sum.inl.inj (hs_uniq (Sum.inl h') hh')⟩
    | inr p =>
      exfalso
      have hmin : i.val ∈ (C.gates[p.1.1.val]'p.1.1.isLt).inputs := by rw [← hs_eq]; exact List.getElem_mem p.2.isLt
      let r : Fin g := ⟨p.1.1.val, by omega⟩
      rcases (hrc r p.1.1.isLt).2.2.2 with h | h <;> rw [h] at hmin <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmin
      · rcases hmin with h1 | h1
        · exact hnom r (Fin.ext h1.symm)
        · omega
      · rcases hmin with h1 | h1
        · omega
        · exact hnom r (Fin.ext h1.symm)
  · -- Every unmatched live col `j ≠ v` is a UNIQUE tap!
    intro j hjv hnom
    have hmem : N + j.val ∈ liveWires :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨N + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol_live j hjv⟩, rfl⟩)
    rcases hslot_uniq (N + j.val) hmem with ⟨s, hs_eq, hs_uniq⟩
    cases s with
    | inl h =>
      exact ⟨h, hs_eq, fun h' hh' => Sum.inl.inj (hs_uniq (Sum.inl h') hh')⟩
    | inr p =>
      exfalso
      have hmin : N + j.val ∈ (C.gates[p.1.1.val]'p.1.1.isLt).inputs := by rw [← hs_eq]; exact List.getElem_mem p.2.isLt
      let r : Fin g := ⟨p.1.1.val, by omega⟩
      rcases (hrc r p.1.1.isLt).2.2.2 with h | h <;> rw [h] at hmin <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmin
      · rcases hmin with h1 | h1
        · omega
        · exact hnom r (Fin.ext (by omega))
      · rcases hmin with h1 | h1
        · exact hnom r (Fin.ext (by omega))
        · omega
  · -- Every tap `h` is one of the 3 types!
    intro h
    have hlt := htap_lt h
    by_cases h1 : tap h < N
    · right; left
      let i : Fin N := ⟨tap h, h1⟩
      have hiu : i ≠ u := fun hEq => hu_dead (by rw [← hEq]; exact isLive_tap h)
      have hnom : ∀ r : Fin g, rowOf r ≠ i := by
        intro r hEq
        have hrC : r.val < C.size := by omega
        rcases List.mem_iff_getElem.mp (hrow_in_gate r hrC) with ⟨idx, hidx, hidx_eq⟩
        have hs := hslot_inj (a₁ := Sum.inl h)
          (a₂ := Sum.inr ⟨⟨⟨r.val, hrC⟩, hall_liveG ⟨r.val, hrC⟩⟩, ⟨idx, hidx⟩⟩)
          (by dsimp only [slotTarget]; rw [hidx_eq, hEq])
        cases hs
      exact ⟨i, hiu, hnom, rfl⟩
    · by_cases h2 : tap h < W
      · right; right
        let j : Fin N := ⟨tap h - N, by omega⟩
        have hjv : j ≠ v := fun hEq => hv_dead (by
          have hv : tap h - N = v.val := congrArg Fin.val hEq
          have heq : N + v.val = tap h := by omega
          rw [heq]; exact isLive_tap h)
        have hnom : ∀ r : Fin g, colOf r ≠ j := by
          intro r hEq
          have hrC : r.val < C.size := by omega
          rcases List.mem_iff_getElem.mp (hcol_in_gate r hrC) with ⟨idx, hidx, hidx_eq⟩
          have hs := hslot_inj (a₁ := Sum.inl h)
            (a₂ := Sum.inr ⟨⟨⟨r.val, hrC⟩, hall_liveG ⟨r.val, hrC⟩⟩, ⟨idx, hidx⟩⟩)
            (by dsimp only [slotTarget]; rw [hidx_eq, hEq]; dsimp only [j]; omega)
          cases hs
        exact ⟨j, hjv, hnom, by dsimp [j]; omega⟩
      · left
        exact ⟨⟨tap h - W, by omega⟩, by dsimp only; omega⟩

private lemma build_matching_encoder_Q {d : Nat} (label : Fin (2 ^ d) ≃ (Fin d → ZMod 2))
    (Q : (Fin d → ZMod 2) → ZMod 2)
    (g k : Nat) (hgN : g < 2 ^ d) (hgk : g + k + 2 = 2 * 2 ^ d)
    (u v : Fin (2 ^ d)) (rowOf colOf : Fin g → Fin (2 ^ d))
    (hrow_inj : Function.Injective rowOf) (hcol_inj : Function.Injective colOf)
    (hrow_u : ∀ r, rowOf r ≠ u) (hcol_v : ∀ r, colOf r ≠ v)
    (h1 : ∀ r : Fin g,
      dot d (label (rowOf r)) (label v) + Q (label (rowOf r)) = dot d (label u) (label (colOf r)) + Q (label u) ∧
      dot d (label (rowOf r)) (label v) + Q (label (rowOf r)) = dot d (label (rowOf r)) (label (colOf r)) + Q (label (rowOf r)))
    (h2 : ∀ r1 r2 : Fin g,
      dot d (label (rowOf r1)) (label (colOf r2)) + Q (label (rowOf r1)) =
      dot d (label (rowOf r2)) (label (colOf r1)) + Q (label (rowOf r2))) :
    ∃ (C : Circuit) (tap : Fin k → Nat),
      C.size = g ∧ Monotone2 C ∧ ReadsBack (2 ^ d + 2 ^ d) C ∧ (∀ h, tap h < 2 ^ d + 2 ^ d + C.size) ∧
      (∀ gate ∈ C.gates, u.val ∉ gate.inputs ∧ 2 ^ d + v.val ∉ gate.inputs) ∧
      (∀ h, tap h ≠ u.val ∧ tap h ≠ 2 ^ d + v.val) ∧
      (∀ i1 j1 i2 j2 : Fin (2 ^ d),
        (fun h => (C.wires (oneEach i1 j1)).getD (tap h) false) =
        (fun h => (C.wires (oneEach i2 j2)).getD (tap h) false) →
        dot d (label i1) (label j1) + Q (label i1) = dot d (label i2) (label j2) + Q (label i2)) ∧
      (∀ r : Fin g, ∃ h : Fin k, tap h = 2 ^ d + 2 ^ d + r.val) ∧
      (∀ i : Fin (2 ^ d), i ≠ u → (∀ r, rowOf r ≠ i) → ∃ h : Fin k, tap h = i.val) ∧
      (∀ j : Fin (2 ^ d), j ≠ v → (∀ r, colOf r ≠ j) → ∃ h : Fin k, tap h = 2 ^ d + j.val) ∧
      (∀ h : Fin k,
        (∃ r : Fin g, tap h = 2 ^ d + 2 ^ d + r.val) ∨
        (∃ i : Fin (2 ^ d), i ≠ u ∧ (∀ r, rowOf r ≠ i) ∧ tap h = i.val) ∨
        (∃ j : Fin (2 ^ d), j ≠ v ∧ (∀ r, colOf r ≠ j) ∧ tap h = 2 ^ d + j.val)) ∧
      (∀ r : Fin g, ∀ i j : Fin (2 ^ d),
        (C.wires (oneEach i j)).getD (2 ^ d + 2 ^ d + r.val) false = (decide (i = rowOf r) || decide (j = colOf r))) := by
  classical
  let N := 2 ^ d
  let W := N + N
  let gs : List Gate := List.ofFn (fun r : Fin g => ⟨GateOp.or, [(rowOf r).val, N + (colOf r).val]⟩)
  let C : Circuit := ⟨gs, 0⟩
  have hCsz : C.size = g := by simp [C, Circuit.size, gs]
  have hM : Monotone2 C := by
    intro gate hgate; dsimp only [C, gs] at hgate
    rcases List.mem_ofFn.mp hgate with ⟨r, rfl⟩
    exact ⟨by simp, by simp⟩
  have hB : ReadsBack W C := by
    intro j hj i hi
    have hjg : j < g := by dsimp only [Circuit.size] at hCsz; rw [hCsz] at hj; exact hj
    have hgd : gateAt C j = ⟨GateOp.or, [(rowOf ⟨j, hjg⟩).val, N + (colOf ⟨j, hjg⟩).val]⟩ := by
      dsimp only [gateAt, C, gs]
      simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hjg]
    rw [hgd] at hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> omega
  have hgate_ev : ∀ (r : Fin g) (i j : Fin N),
      (C.wires (oneEach i j)).getD (W + r.val) false = (decide (i = rowOf r) || decide (j = colOf r)) := by
    intro r i j
    have hrC : r.val < C.size := by rw [hCsz]; exact r.isLt
    rw [wires_gate_getD C W hB (oneEach i j) (oneEach_length i j) r.val hrC]
    have hg_eq : C.gates[r.val]'hrC = ⟨GateOp.or, [(rowOf r).val, N + (colOf r).val]⟩ := by
      change (List.ofFn (fun s : Fin g =>
        (⟨GateOp.or, [(rowOf s).val, N + (colOf s).val]⟩ : Gate)))[r.val]'(by simpa using hrC) = _
      rw [List.getElem_ofFn]
    rw [hg_eq]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
    rw [wires_input_getD C _ (rowOf r).val (by rw [oneEach_length]; omega),
        wires_input_getD C _ (N + (colOf r).val) (by rw [oneEach_length]; omega),
        oneEach_getD_left, oneEach_getD_right]
    congr 1 <;> exact decide_eq_decide.mpr eq_comm
  -- Collect the exact `k` tap wire indices into a Finset of size `k`!
  let gateW : Finset Nat := Finset.univ.image (fun r : Fin g => W + r.val)
  let unmR : Finset (Fin N) := (Finset.univ.erase u) \ (Finset.univ.image rowOf)
  let unmC : Finset (Fin N) := (Finset.univ.erase v) \ (Finset.univ.image colOf)
  let rowW : Finset Nat := unmR.image Fin.val
  let colW : Finset Nat := unmC.image (fun j : Fin N => N + j.val)
  let allW : Finset Nat := gateW ∪ rowW ∪ colW
  have hrowW_card : rowW.card = N - 1 - g := by
    rw [Finset.card_image_of_injective _ Fin.val_injective]
    have hsub : Finset.univ.image rowOf ⊆ Finset.univ.erase u := by
      intro i hi; rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩
      exact Finset.mem_erase.mpr ⟨hrow_u r, Finset.mem_univ _⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_image_of_injective _ hrow_inj, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]
  have hcolW_card : colW.card = N - 1 - g := by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by omega))]
    have hsub : Finset.univ.image colOf ⊆ Finset.univ.erase v := by
      intro j hj; rcases Finset.mem_image.mp hj with ⟨r, _, rfl⟩
      exact Finset.mem_erase.mpr ⟨hcol_v r, Finset.mem_univ _⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_image_of_injective _ hcol_inj, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]
  have hgateW_card : gateW.card = g := by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by omega)), Finset.card_univ, Fintype.card_fin]
  have hdisj1 : Disjoint gateW rowW := by
    rw [Finset.disjoint_left]; intro w h1' h2'
    rcases Finset.mem_image.mp h1' with ⟨r, _, rfl⟩
    rcases Finset.mem_image.mp h2' with ⟨i, _, hEq⟩; omega
  have hdisj2 : Disjoint (gateW ∪ rowW) colW := by
    rw [Finset.disjoint_left]; intro w h1' h2'
    rcases Finset.mem_image.mp h2' with ⟨j, _, rfl⟩
    rcases Finset.mem_union.mp h1' with h1a | h1b
    · rcases Finset.mem_image.mp h1a with ⟨r, _, hEq⟩; omega
    · rcases Finset.mem_image.mp h1b with ⟨i, _, hEq⟩; omega
  have hallW_card : allW.card = k := by
    dsimp only [allW]
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
        hgateW_card, hrowW_card, hcolW_card]
    omega
  let eqv : Fin k ≃ allW := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hallW_card)).symm
  let tap : Fin k → Nat := fun h => (eqv h).1
  have htap_mem : ∀ w, (∃ h : Fin k, tap h = w) ↔ w ∈ allW := by
    intro w; constructor
    · rintro ⟨h, rfl⟩; exact (eqv h).2
    · intro hw; exact ⟨eqv.symm ⟨w, hw⟩, by simp [tap]⟩
  have htap_lt : ∀ h : Fin k, tap h < W + C.size := by
    intro h
    have hw := (eqv h).2
    dsimp only [allW] at hw
    rcases Finset.mem_union.mp hw with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1' | h2'
      · rcases Finset.mem_image.mp h1' with ⟨r, _, hEq⟩; dsimp only [tap]; rw [← hEq, hCsz]; omega
      · rcases Finset.mem_image.mp h2' with ⟨i, _, hEq⟩; dsimp only [tap]; rw [← hEq]; omega
    · rcases Finset.mem_image.mp h3 with ⟨j, _, hEq⟩; dsimp only [tap]; rw [← hEq]; omega
  -- Helper: check consistency of `dot` whenever two pairs `(i1, j1)` and `(i2, j2)` have the same tap vector!
  have hcons : ∀ i1 j1 i2 j2 : Fin N,
      (fun h => (C.wires (oneEach i1 j1)).getD (tap h) false) =
      (fun h => (C.wires (oneEach i2 j2)).getD (tap h) false) →
      dot d (label i1) (label j1) + Q (label i1) = dot d (label i2) (label j2) + Q (label i2) := by
    intro i1 j1 i2 j2 hEq
    have hgate_eq : ∀ r : Fin g,
        (decide (i1 = rowOf r) || decide (j1 = colOf r)) =
        (decide (i2 = rowOf r) || decide (j2 = colOf r)) := by
      intro r
      have hw : W + r.val ∈ allW :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))
      rcases (htap_mem _).mpr hw with ⟨h, hh⟩
      have := congrFun hEq h
      rw [hh, hgate_ev, hgate_ev] at this; exact this
    have hunmR_eq : ∀ i : Fin N, i ≠ u → (∀ r, rowOf r ≠ i) → decide (i1 = i) = decide (i2 = i) := by
      intro i hiu hnom
      have hi_mem : i ∈ unmR := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hiu, Finset.mem_univ _⟩,
        by simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]; exact hnom⟩
      have hw : i.val ∈ allW :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi_mem, rfl⟩))
      rcases (htap_mem _).mpr hw with ⟨h, hh⟩
      have := congrFun hEq h
      rw [hh, wires_input_getD C _ i.val (by rw [oneEach_length]; omega),
          wires_input_getD C _ i.val (by rw [oneEach_length]; omega),
          oneEach_getD_left, oneEach_getD_left] at this
      exact (decide_eq_decide.mpr eq_comm).trans (this.trans (decide_eq_decide.mpr eq_comm))
    have hunmC_eq : ∀ j : Fin N, j ≠ v → (∀ r, colOf r ≠ j) → decide (j1 = j) = decide (j2 = j) := by
      intro j hjv hnom
      have hj_mem : j ∈ unmC := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hjv, Finset.mem_univ _⟩,
        by simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]; exact hnom⟩
      have hw : N + j.val ∈ allW :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj_mem, rfl⟩)
      rcases (htap_mem _).mpr hw with ⟨h, hh⟩
      have := congrFun hEq h
      rw [hh, wires_input_getD C _ (N + j.val) (by rw [oneEach_length]; omega),
          wires_input_getD C _ (N + j.val) (by rw [oneEach_length]; omega),
          oneEach_getD_right, oneEach_getD_right] at this
      exact (decide_eq_decide.mpr eq_comm).trans (this.trans (decide_eq_decide.mpr eq_comm))
    -- Case split on whether i1, j1 are omitted / unmatched / matched!
    have hrow_unm_imp : ∀ i : Fin N, i ≠ u → (∀ r, rowOf r ≠ i) → (i1 = i ↔ i2 = i) := fun i hiu hnom => by
      have := hunmR_eq i hiu hnom; simp [decide_eq_decide] at this; exact this
    have hcol_unm_imp : ∀ j : Fin N, j ≠ v → (∀ r, colOf r ≠ j) → (j1 = j ↔ j2 = j) := fun j hjv hnom => by
      have := hunmC_eq j hjv hnom; simp [decide_eq_decide] at this; exact this
    -- First handle if i1 is unmatched row: then i2 = i1!
    by_cases h1R_unm : i1 ≠ u ∧ ∀ r, rowOf r ≠ i1
    · have hi_eq : i2 = i1 := (hrow_unm_imp i1 h1R_unm.1 h1R_unm.2).mp rfl
      rw [hi_eq]
      by_cases hj1_v : j1 = v
      · rw [hj1_v]
        by_cases hj2_v : j2 = v
        · rw [hj2_v]
        · by_cases hj2_m : ∃ r, colOf r = j2
          · rcases hj2_m with ⟨r, hr⟩
            have hg := hgate_eq r
            rw [hi_eq, hj1_v, ← hr] at hg
            simp [(h1R_unm.2 r).symm, (hcol_v r).symm] at hg
          · push Not at hj2_m
            exact absurd ((hcol_unm_imp j2 hj2_v hj2_m).mpr rfl) (by rw [hj1_v]; exact Ne.symm hj2_v)
      · by_cases hj1_m : ∃ r, colOf r = j1
        · rcases hj1_m with ⟨r, hr⟩
          have hg := hgate_eq r
          rw [hi_eq, ← hr] at hg
          have hne : i1 ≠ rowOf r := fun h => h1R_unm.2 r h.symm
          simp [hne] at hg
          rw [← hr, hg]
        · push Not at hj1_m
          have hj_eq : j2 = j1 := (hcol_unm_imp j1 hj1_v hj1_m).mp rfl
          rw [hj_eq]
    · -- Symmetric: if i2 is unmatched row, then i1 = i2 (contradicts h1R_unm)!
      have h2R_not_unm : ¬ (i2 ≠ u ∧ ∀ r, rowOf r ≠ i2) := fun h2' =>
        h1R_unm (by rw [(hrow_unm_imp i2 h2'.1 h2'.2).mpr rfl]; exact h2')
      -- Next if j1 is unmatched col: then j2 = j1!
      by_cases h1C_unm : j1 ≠ v ∧ ∀ r, colOf r ≠ j1
      · have hj_eq : j2 = j1 := (hcol_unm_imp j1 h1C_unm.1 h1C_unm.2).mp rfl
        rw [hj_eq]
        by_cases hi1_u : i1 = u
        · rw [hi1_u]
          by_cases hi2_u : i2 = u
          · rw [hi2_u]
          · by_cases hi2_m : ∃ r, rowOf r = i2
            · rcases hi2_m with ⟨r, hr⟩
              have hg := hgate_eq r
              rw [hj_eq, hi1_u, ← hr] at hg
              simp [(h1C_unm.2 r).symm, (hrow_u r).symm] at hg
            · push Not at hi2_m; exact absurd ⟨hi2_u, hi2_m⟩ h2R_not_unm
        · by_cases hi1_m : ∃ r, rowOf r = i1
          · rcases hi1_m with ⟨r, hr⟩
            have hg := hgate_eq r
            rw [hj_eq, ← hr] at hg
            have hne : j1 ≠ colOf r := fun h => h1C_unm.2 r h.symm
            simp [hne] at hg
            rw [← hr, hg]
          · push Not at hi1_m; exact absurd ⟨hi1_u, hi1_m⟩ h1R_unm
      · have h2C_not_unm : ¬ (j2 ≠ v ∧ ∀ r, colOf r ≠ j2) := fun h2' =>
          h1C_unm (by rw [(hcol_unm_imp j2 h2'.1 h2'.2).mpr rfl]; exact h2')
        -- Now EVERY one of i1, i2 is either u or rowOf r, and EVERY one of j1, j2 is either v or colOf r!
        have hclassR : ∀ i : Fin N, ¬ (i ≠ u ∧ ∀ r, rowOf r ≠ i) → i = u ∨ ∃ r, rowOf r = i := fun i h => by
          by_cases hiu : i = u
          · exact Or.inl hiu
          · right; by_contra hno; push Not at hno; exact h ⟨hiu, hno⟩
        have hclassC : ∀ j : Fin N, ¬ (j ≠ v ∧ ∀ r, colOf r ≠ j) → j = v ∨ ∃ r, colOf r = j := fun j h => by
          by_cases hjv : j = v
          · exact Or.inl hjv
          · right; by_contra hno; push Not at hno; exact h ⟨hjv, hno⟩
        rcases hclassR i1 h1R_unm with rfl | ⟨r1, rfl⟩ <;>
        rcases hclassC j1 h1C_unm with rfl | ⟨c1, rfl⟩ <;>
        rcases hclassR i2 h2R_not_unm with rfl | ⟨r2, rfl⟩ <;>
        rcases hclassC j2 h2C_not_unm with rfl | ⟨c2, rfl⟩
        · rfl
        · have hg := hgate_eq c2; simp [(hrow_u c2).symm, (hcol_v c2).symm] at hg
        · have hg := hgate_eq r2; simp [(hrow_u r2).symm, (hcol_v r2).symm] at hg
        · have hg := hgate_eq r2; simp [(hrow_u r2).symm, (hcol_v r2).symm] at hg
        · have hg := hgate_eq c1; simp [(hrow_u c1).symm, (hcol_v c1).symm] at hg
        · have hg := hgate_eq c1; simp [(hrow_u c1).symm, (hcol_v c1).symm] at hg
          have : c1 = c2 := hcol_inj hg.symm; subst this; rfl
        · have hg := hgate_eq c1; simp [(hrow_u c1).symm, (hcol_v c1).symm] at hg
          have : r2 = c1 := hrow_inj hg; subst this; exact (h1 r2).1.symm
        · have hg1 := hgate_eq r2; simp [(hrow_u r2).symm, (hcol_v r2).symm] at hg1
          have hg2 := hgate_eq c2; simp [(hrow_u c2).symm, (hcol_v c2).symm] at hg2
          have e1 : c1 = r2 := hcol_inj hg1; have e2 : c1 = c2 := hcol_inj hg2
          subst e1; subst e2; exact (h1 c1).1.symm.trans (h1 c1).2
        · have hg := hgate_eq r1; simp [(hrow_u r1).symm, (hcol_v r1).symm] at hg
        · have hg := hgate_eq r1; simp [(hrow_u r1).symm, (hcol_v r1).symm] at hg
          have : c2 = r1 := hcol_inj hg; subst this; exact (h1 c2).1
        · have hg := hgate_eq r1; simp [(hrow_u r1).symm, (hcol_v r1).symm] at hg
          have : r2 = r1 := hrow_inj hg; subst this; rfl
        · have hg1 := hgate_eq r2; simp [(hrow_u r2).symm, (hcol_v r2).symm] at hg1
          have hg2 := hgate_eq c2; simp [(hrow_u c2).symm, (hcol_v c2).symm] at hg2
          have e1 : r1 = r2 := hrow_inj hg1; have e2 : r1 = c2 := hrow_inj hg2
          subst e1; subst e2; exact (h1 r1).2
        · have hg := hgate_eq r1; simp [(hrow_u r1).symm, (hcol_v r1).symm] at hg
        · have hg1 := hgate_eq r1; simp [(hrow_u r1).symm, (hcol_v r1).symm] at hg1
          have hg2 := hgate_eq c1; simp [(hrow_u c1).symm, (hcol_v c1).symm] at hg2
          have e1 : c2 = r1 := hcol_inj hg1; have e2 : c2 = c1 := hcol_inj hg2
          subst e1; subst e2; exact (h1 c2).2.symm.trans (h1 c2).1
        · have hg1 := hgate_eq r1; simp [(hrow_u r1).symm, (hcol_v r1).symm] at hg1
          have hg2 := hgate_eq c1; simp [(hrow_u c1).symm, (hcol_v c1).symm] at hg2
          have e1 : r2 = r1 := hrow_inj hg1; have e2 : r2 = c1 := hrow_inj hg2
          subst e1; subst e2; exact (h1 r2).2.symm
        · -- (rowOf r1, colOf c1) vs (rowOf r2, colOf c2)!
          have hg1 := hgate_eq r1; simp at hg1
          have hg2 := hgate_eq c1; simp at hg2
          have hg3 := hgate_eq r2; simp at hg3
          have hg4 := hgate_eq c2; simp at hg4
          rcases hg1 with h1a | h1b
          · have e1 : r2 = r1 := hrow_inj h1a; subst e1
            rcases hg2 with h2a | h2b
            · have e2 : r2 = c1 := hrow_inj h2a; subst e2
              rcases hg4 with h4a | h4b
              · have e3 : r2 = c2 := hrow_inj h4a; subst e3; rfl
              · have e3 : r2 = c2 := hcol_inj h4b; subst e3; rfl
            · have e2 : c2 = c1 := hcol_inj h2b; subst e2; rfl
          · have e1 : c2 = r1 := hcol_inj h1b; subst e1
            rcases hg3 with h3a | h3b
            · have e2 : c2 = r2 := hrow_inj h3a; subst e2
              rcases hg2 with h2a | h2b
              · have e3 : c2 = c1 := hrow_inj h2a; subst e3; rfl
              · have e3 : c2 = c1 := hcol_inj h2b; subst e3; rfl
            · have e2 : c1 = r2 := hcol_inj h3b; subst e2; exact h2 c2 c1
  have hgate_omit : ∀ gate ∈ C.gates, u.val ∉ gate.inputs ∧ N + v.val ∉ gate.inputs := by
    intro gate hgate; dsimp only [C, gs] at hgate
    rcases List.mem_ofFn.mp hgate with ⟨r, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h)
      · exact hrow_u r (Fin.ext h.symm)
      · omega
    · rintro (h | h)
      · omega
      · exact hcol_v r (Fin.ext (by omega))
  have htap_part : ∀ h : Fin k,
        (∃ r : Fin g, tap h = W + r.val) ∨
        (∃ i : Fin N, i ≠ u ∧ (∀ r, rowOf r ≠ i) ∧ tap h = i.val) ∨
        (∃ j : Fin N, j ≠ v ∧ (∀ r, colOf r ≠ j) ∧ tap h = N + j.val) := by
    intro h
    have hw := (eqv h).2
    dsimp only [allW] at hw
    rcases Finset.mem_union.mp hw with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1' | h2'
      · rcases Finset.mem_image.mp h1' with ⟨r, _, hEq⟩; left; exact ⟨r, hEq.symm⟩
      · rcases Finset.mem_image.mp h2' with ⟨i, hi, hEq⟩
        have hsd := Finset.mem_sdiff.mp hi
        have hiu := (Finset.mem_erase.mp hsd.1).1
        have hnom : ∀ r, rowOf r ≠ i := fun r hr => hsd.2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩)
        right; left; exact ⟨i, hiu, hnom, hEq.symm⟩
    · rcases Finset.mem_image.mp h3 with ⟨j, hj, hEq⟩
      have hsd := Finset.mem_sdiff.mp hj
      have hjv := (Finset.mem_erase.mp hsd.1).1
      have hnom : ∀ r, colOf r ≠ j := fun r hr => hsd.2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩)
      right; right; exact ⟨j, hjv, hnom, hEq.symm⟩
  have htap_omit : ∀ h, tap h ≠ u.val ∧ tap h ≠ N + v.val := by
    intro h
    rcases htap_part h with ⟨r, hr⟩ | ⟨i, hiu, _, hi⟩ | ⟨j, hjv, _, hj⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨fun hEq => hiu (Fin.ext (by omega)), by omega⟩
    · exact ⟨by omega, fun hEq => hjv (Fin.ext (by omega))⟩
  refine ⟨C, tap, hCsz, hM, hB, htap_lt, hgate_omit, htap_omit, hcons, ?_, ?_, ?_, htap_part, hgate_ev⟩
  · intro r
    exact (htap_mem (W + r.val)).mpr (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)))
  · intro i hiu hnom
    have hi_mem : i ∈ unmR := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hiu, Finset.mem_univ _⟩,
      by simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]; exact hnom⟩
    exact (htap_mem i.val).mpr (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi_mem, rfl⟩)))
  · intro j hjv hnom
    have hj_mem : j ∈ unmC := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hjv, Finset.mem_univ _⟩,
      by simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]; exact hnom⟩
    exact (htap_mem (N + j.val)).mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj_mem, rfl⟩))


-- =========================================================================
-- SECTION 5: Forward & Reverse Bridge Lemmas for L-lib-2311
-- =========================================================================

private lemma fits_from_p {d : Nat} (hd : 2 ≤ d)
    (label : Fin (2 ^ d) ≃ (Fin d → ZMod 2)) (Q : (Fin d → ZMod 2) → ZMod 2)
    (g k : Nat) (hgk : g + k + 2 = 2 * 2 ^ d) (u v : Fin (2 ^ d)) (p : Fin d → ZMod 2)
    (hcond : (label u = 0 ∧ p = 0 ∧ Even d) ∨
             (label u ≠ 0 ∧ p ≠ 0 ∧ dot d (label u) p = (d : ZMod 2)))
    (hcnt : g < (Finset.univ.filter (fun x : Fin d → ZMod 2 =>
      Q x + Q (label u) = dot d (label v + p) (x + label u))).card) :
    ∃ (C : Circuit) (tap : Fin k → Nat) (L : (Fin k → Bool) → Bool),
      C.size ≤ g ∧ Monotone2 C ∧ ReadsBack (2 ^ d + 2 ^ d) C ∧
      (∀ h, tap h < 2 ^ d + 2 ^ d + C.size) ∧
      (∀ gate ∈ C.gates, u.val ∉ gate.inputs ∧ 2 ^ d + v.val ∉ gate.inputs) ∧
      (∀ h, tap h ≠ u.val ∧ tap h ≠ 2 ^ d + v.val) ∧
      ∀ i j, L (fun h => (C.wires (oneEach i j)).getD (tap h) false) =
        decide (dot d (label i) (label j) + Q (label i) = 1) := by
  classical
  let α := label u
  let β := label v
  let E : Finset (Fin d → ZMod 2) := Finset.univ.filter (fun x => Q x + Q α = dot d (β + p) (x + α))
  have hE_le : E.card ≤ 2 ^ d := by
    calc E.card ≤ (Finset.univ : Finset (Fin d → ZMod 2)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ d := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hgN : g < 2 ^ d := lt_of_lt_of_le hcnt hE_le
  have hαE : α ∈ E := by
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
    have hαα : α + α = 0 := funext (fun j => zmod2_add_self (α j))
    rw [hαα, dot_zero_right, zmod2_add_self]
  have hEerase : g ≤ (E.erase α).card := by
    have hEgt : g < E.card := hcnt
    rw [Finset.card_erase_of_mem hαE]; omega
  rcases Finset.exists_subset_card_eq hEerase with ⟨S, hS_sub, hS_card⟩
  rcases exists_sym_inv_with_diag hd α p hcond with ⟨A, hA_sym, hA_inj, hAα, hAdiag⟩
  let eqvS : Fin g ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card])).symm
  let rowOf : Fin g → Fin (2 ^ d) := fun r => label.symm (eqvS r).1
  let colOf : Fin g → Fin (2 ^ d) := fun r => label.symm (β + A ((eqvS r).1 + α))
  have hrow_inj : Function.Injective rowOf := fun r1 r2 h =>
    eqvS.injective (Subtype.ext (label.symm.injective h))
  have hcol_inj : Function.Injective colOf := fun r1 r2 h => by
    have h1 := label.symm.injective h
    have h2 : A ((eqvS r1).1 + α) = A ((eqvS r2).1 + α) := add_left_cancel h1
    have h3 : A ((eqvS r1).1 + (eqvS r2).1) = 0 := by
      have hsub : (eqvS r1).1 + (eqvS r2).1 = ((eqvS r1).1 + α) + ((eqvS r2).1 + α) := by
        funext j; simp only [Pi.add_apply]
        have hs := zmod2_add_self (α j)
        calc (eqvS r1).1 j + (eqvS r2).1 j
            = (eqvS r1).1 j + (eqvS r2).1 j + (α j + α j) := by rw [hs, add_zero]
          _ = ((eqvS r1).1 j + α j) + ((eqvS r2).1 j + α j) := by ring
      rw [hsub, map_add, h2]
      funext j; exact zmod2_add_self _
    have h4 : (eqvS r1).1 + (eqvS r2).1 = 0 := hA_inj _ h3
    have h5 : (eqvS r1).1 = (eqvS r2).1 := by
      funext j; have hj := congrFun h4 j; simp only [Pi.add_apply, Pi.zero_apply] at hj
      have hs := zmod2_add_self ((eqvS r2).1 j)
      calc (eqvS r1).1 j = (eqvS r1).1 j + ((eqvS r2).1 j + (eqvS r2).1 j) := by rw [hs, add_zero]
        _ = ((eqvS r1).1 j + (eqvS r2).1 j) + (eqvS r2).1 j := by ring
        _ = 0 + (eqvS r2).1 j := by rw [hj]
        _ = (eqvS r2).1 j := zero_add _
    exact eqvS.injective (Subtype.ext h5)
  have hrow_u : ∀ r, rowOf r ≠ u := by
    intro r h
    have h1 : (eqvS r).1 = α := by
      have := congrArg label h; simpa [rowOf, α] using this
    exact (Finset.mem_erase.mp (hS_sub (eqvS r).2)).1 h1
  have hcol_v : ∀ r, colOf r ≠ v := by
    intro r h
    have h1 : β + A ((eqvS r).1 + α) = β := by
      have := congrArg label h; simpa [colOf, β] using this
    have h2 : A ((eqvS r).1 + α) = 0 := by
      have := congrArg (fun z => β + z) h1
      have hββ : β + β = 0 := funext (fun j => zmod2_add_self (β j))
      simpa [← add_assoc, hββ] using this
    have h3 : (eqvS r).1 + α = 0 := hA_inj _ h2
    have h4 : (eqvS r).1 = α := by
      funext j; have hj := congrFun h3 j; simp only [Pi.add_apply, Pi.zero_apply] at hj
      have hs := zmod2_add_self (α j)
      calc (eqvS r).1 j = (eqvS r).1 j + (α j + α j) := by rw [hs, add_zero]
        _ = ((eqvS r).1 j + α j) + α j := by ring
        _ = 0 + α j := by rw [hj]
        _ = α j := zero_add _
    exact (Finset.mem_erase.mp (hS_sub (eqvS r).2)).1 h4
  have hQ_r : ∀ r : Fin g, Q (eqvS r).1 + Q α = dot d (β + p) ((eqvS r).1 + α) := fun r =>
    (Finset.mem_filter.mp (Finset.mem_erase.mp (hS_sub (eqvS r).2)).2).2
  have h1 : ∀ r : Fin g,
      dot d (label (rowOf r)) (label v) + Q (label (rowOf r)) = dot d (label u) (label (colOf r)) + Q (label u) ∧
      dot d (label (rowOf r)) (label v) + Q (label (rowOf r)) = dot d (label (rowOf r)) (label (colOf r)) + Q (label (rowOf r)) := by
    intro r
    simp only [rowOf, colOf, label.apply_symm_apply]
    change dot d (eqvS r).1 β + Q (eqvS r).1 = dot d α (β + A ((eqvS r).1 + α)) + Q α ∧
           dot d (eqvS r).1 β + Q (eqvS r).1 = dot d (eqvS r).1 (β + A ((eqvS r).1 + α)) + Q (eqvS r).1
    let a := (eqvS r).1
    have hQr := hQ_r r
    constructor
    · rw [dot_add_right, hA_sym α (a + α), hAα]
      have h0 : dot d a β + Q a + (dot d α β + dot d (a + α) p + Q α) = 0 := by
        rw [dot_comm d (β + p) (a + α), dot_add_right] at hQr
        have hs := zmod2_add_self (dot d (a + α) β + dot d (a + α) p)
        calc dot d a β + Q a + (dot d α β + dot d (a + α) p + Q α)
            = (Q a + Q α) + (dot d (a + α) β + dot d (a + α) p) := by rw [dot_add_left d a α β]; ring
          _ = (dot d (a + α) β + dot d (a + α) p) + (dot d (a + α) β + dot d (a + α) p) := by rw [hQr]
          _ = 0 := hs
      have hs := zmod2_add_self (dot d α β + dot d (a + α) p + Q α)
      calc dot d a β + Q a
          = dot d a β + Q a + ((dot d α β + dot d (a + α) p + Q α) + (dot d α β + dot d (a + α) p + Q α)) := by rw [hs, add_zero]
        _ = (dot d a β + Q a + (dot d α β + dot d (a + α) p + Q α)) + (dot d α β + dot d (a + α) p + Q α) := by ring
        _ = 0 + (dot d α β + dot d (a + α) p + Q α) := by rw [h0]
        _ = dot d α β + dot d (a + α) p + Q α := zero_add _
    · rw [dot_add_right]
      have h0 : dot d a (A (a + α)) = 0 := by
        have ha_eq : a = (a + α) + α := by
          funext j; simp only [Pi.add_apply]
          have hs := zmod2_add_self (α j)
          calc a j = a j + (α j + α j) := by rw [hs, add_zero]
            _ = a j + α j + α j := by ring
        have htmp : dot d ((a + α) + α) (A (a + α)) = 0 := by
          rw [dot_add_left, hAdiag (a + α), hA_sym α (a + α), hAα, dot_comm d p (a + α), zmod2_add_self]
        rwa [← ha_eq] at htmp
      rw [h0, add_zero]
  have h2 : ∀ r1 r2 : Fin g,
      dot d (label (rowOf r1)) (label (colOf r2)) + Q (label (rowOf r1)) =
      dot d (label (rowOf r2)) (label (colOf r1)) + Q (label (rowOf r2)) := by
    intro r1 r2
    simp only [rowOf, colOf, label.apply_symm_apply]
    let a1 := (eqvS r1).1
    let a2 := (eqvS r2).1
    have hQ1 := hQ_r r1
    have hQ2 := hQ_r r2
    have hsym12 : dot d (a1 + α) (A (a2 + α)) = dot d (a2 + α) (A (a1 + α)) := hA_sym (a1 + α) (a2 + α)
    have hdiff0 : (dot d a1 (β + A (a2 + α)) + Q a1) + (dot d a2 (β + A (a1 + α)) + Q a2) = 0 := by
      rw [dot_add_right, dot_add_right]
      have ha1 : dot d a1 (A (a2 + α)) = dot d (a1 + α) (A (a2 + α)) + dot d α (A (a2 + α)) := by
        rw [dot_add_left]
        have hs := zmod2_add_self (dot d α (A (a2 + α)))
        calc dot d a1 (A (a2 + α)) = dot d a1 (A (a2 + α)) + (dot d α (A (a2 + α)) + dot d α (A (a2 + α))) := by rw [hs, add_zero]
          _ = dot d a1 (A (a2 + α)) + dot d α (A (a2 + α)) + dot d α (A (a2 + α)) := by ring
      have ha2 : dot d a2 (A (a1 + α)) = dot d (a2 + α) (A (a1 + α)) + dot d α (A (a1 + α)) := by
        rw [dot_add_left]
        have hs := zmod2_add_self (dot d α (A (a1 + α)))
        calc dot d a2 (A (a1 + α)) = dot d a2 (A (a1 + α)) + (dot d α (A (a1 + α)) + dot d α (A (a1 + α))) := by rw [hs, add_zero]
          _ = dot d a2 (A (a1 + α)) + dot d α (A (a1 + α)) + dot d α (A (a1 + α)) := by ring
      rw [ha1, ha2, hsym12, hA_sym α (a2 + α), hA_sym α (a1 + α), hAα]
      have hs1 := zmod2_add_self (dot d (a2 + α) (A (a1 + α)))
      have hsα := zmod2_add_self (Q α)
      have hsαβ := zmod2_add_self (dot d α β)
      have he1 : Q a1 + Q α = dot d a1 β + dot d α β + dot d (a1 + α) p := by
        rw [hQ1, dot_add_left, dot_add_right, dot_comm d β a1, dot_comm d β α, dot_comm d p (a1 + α)]
      have he2 : Q a2 + Q α = dot d a2 β + dot d α β + dot d (a2 + α) p := by
        rw [hQ2, dot_add_left, dot_add_right, dot_comm d β a2, dot_comm d β α, dot_comm d p (a2 + α)]
      have hQ12 : Q a1 + Q a2 = dot d a1 β + dot d a2 β + dot d (a1 + α) p + dot d (a2 + α) p := by
        calc Q a1 + Q a2 = (Q a1 + Q α) + (Q a2 + Q α) := by
              calc Q a1 + Q a2 = Q a1 + Q a2 + (Q α + Q α) := by rw [hsα, add_zero]
                _ = (Q a1 + Q α) + (Q a2 + Q α) := by ring
          _ = (dot d a1 β + dot d α β + dot d (a1 + α) p) + (dot d a2 β + dot d α β + dot d (a2 + α) p) := by rw [he1, he2]
          _ = dot d a1 β + dot d a2 β + dot d (a1 + α) p + dot d (a2 + α) p + (dot d α β + dot d α β) := by ring
          _ = dot d a1 β + dot d a2 β + dot d (a1 + α) p + dot d (a2 + α) p := by rw [hsαβ, add_zero]
      have hsA := zmod2_add_self (dot d a1 β + dot d a2 β + dot d (a1 + α) p + dot d (a2 + α) p)
      calc dot d a1 β + (dot d (a2 + α) (A (a1 + α)) + dot d (a2 + α) p) + Q a1 +
           (dot d a2 β + (dot d (a2 + α) (A (a1 + α)) + dot d (a1 + α) p) + Q a2)
          = (dot d (a2 + α) (A (a1 + α)) + dot d (a2 + α) (A (a1 + α))) +
            (dot d a1 β + dot d a2 β + dot d (a1 + α) p + dot d (a2 + α) p) + (Q a1 + Q a2) := by ring
        _ = 0 + (dot d a1 β + dot d a2 β + dot d (a1 + α) p + dot d (a2 + α) p) +
            (dot d a1 β + dot d a2 β + dot d (a1 + α) p + dot d (a2 + α) p) := by rw [hs1, hQ12]
        _ = 0 := by rw [zero_add, hsA]
    have hs := zmod2_add_self (dot d a2 (β + A (a1 + α)) + Q a2)
    calc dot d a1 (β + A (a2 + α)) + Q a1
        = dot d a1 (β + A (a2 + α)) + Q a1 + ((dot d a2 (β + A (a1 + α)) + Q a2) + (dot d a2 (β + A (a1 + α)) + Q a2)) := by rw [hs, add_zero]
      _ = ((dot d a1 (β + A (a2 + α)) + Q a1) + (dot d a2 (β + A (a1 + α)) + Q a2)) + (dot d a2 (β + A (a1 + α)) + Q a2) := by ring
      _ = 0 + (dot d a2 (β + A (a1 + α)) + Q a2) := by rw [hdiff0]
      _ = dot d a2 (β + A (a1 + α)) + Q a2 := zero_add _
  rcases build_matching_encoder_Q label Q g k hgN hgk u v rowOf colOf hrow_inj hcol_inj hrow_u hcol_v h1 h2 with
    ⟨C, tap, hCsz, hM, hB, htap_lt, hgate_omit, htap_omit, hcons, _, _, _, _, _⟩
  let L : (Fin k → Bool) → Bool := fun z =>
    if h : ∃ p : Fin (2 ^ d) × Fin (2 ^ d),
        (fun t => (C.wires (oneEach p.1 p.2)).getD (tap t) false) = z
    then decide (dot d (label h.choose.1) (label h.choose.2) + Q (label h.choose.1) = 1)
    else false
  refine ⟨C, tap, L, le_of_eq hCsz, hM, hB, htap_lt, hgate_omit, htap_omit, ?_⟩
  intro i j
  have hex : ∃ p : Fin (2 ^ d) × Fin (2 ^ d),
      (fun t => (C.wires (oneEach p.1 p.2)).getD (tap t) false) =
      (fun t => (C.wires (oneEach i j)).getD (tap t) false) := ⟨⟨i, j⟩, rfl⟩
  dsimp only [L]
  rw [dif_pos hex]
  have hval := hcons hex.choose.1 hex.choose.2 i j hex.choose_spec
  rw [hval]

private lemma zmod2_eq_of_decide_eq {a b : ZMod 2} (h : decide (a = 1) = decide (b = 1)) : a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl
  · rfl
  · simp at h
  · simp at h
  · rfl

private lemma fits_imp_p_large {d : Nat} (hd : 2 ≤ d)
    (label : Fin (2 ^ d) ≃ (Fin d → ZMod 2)) (Q : (Fin d → ZMod 2) → ZMod 2)
    (g k : Nat) (hgk : g + k + 2 = 2 * 2 ^ d) (hge : 2 ^ d ≤ 2 * g) (u v : Fin (2 ^ d))
    (C : Circuit) (tap : Fin k → Nat) (L : (Fin k → Bool) → Bool)
    (hsz : C.size ≤ g) (hM : Monotone2 C) (hB : ReadsBack (2 ^ d + 2 ^ d) C)
    (htap_lt : ∀ h, tap h < 2 ^ d + 2 ^ d + C.size)
    (hgate_omit : ∀ gate ∈ C.gates, u.val ∉ gate.inputs ∧ 2 ^ d + v.val ∉ gate.inputs)
    (htap_omit : ∀ h, tap h ≠ u.val ∧ tap h ≠ 2 ^ d + v.val)
    (heval : ∀ i j, L (fun h => (C.wires (oneEach i j)).getD (tap h) false) =
      decide (dot d (label i) (label j) + Q (label i) = 1)) :
    ∃ p : Fin d → ZMod 2,
      ((label u = 0 ∧ p = 0 ∧ Even d) ∨
        (label u ≠ 0 ∧ p ≠ 0 ∧ dot d (label u) p = (d : ZMod 2))) ∧
      g < (Finset.univ.filter (fun x : Fin d → ZMod 2 =>
        Q x + Q (label u) = dot d (label v + p) (x + label u))).card := by
  classical
  let N := 2 ^ d
  let W := N + N
  rcases tight_mono_encoder_structure_Q hd label Q g k hgk C tap L hsz hM hB htap_lt heval with
    ⟨u', v', rowOf, colOf, _, hdead_u, hdead_v, hrow_inj, hcol_inj, hrow_u', hcol_v', hgate_ev, _, _, _, htap_part⟩
  have hu_dead : ¬ isLive W C k tap u.val := by
    intro hlive
    rcases isLive_elim u.val hlive with ⟨h, hh⟩ | ⟨j, _, hmem⟩
    · exact (htap_omit h).1 hh
    · exact (hgate_omit C.gates[j.val] (List.getElem_mem j.isLt)).1 hmem
  have hv_dead : ¬ isLive W C k tap (N + v.val) := by
    intro hlive
    rcases isLive_elim (N + v.val) hlive with ⟨h, hh⟩ | ⟨j, _, hmem⟩
    · exact (htap_omit h).2 hh
    · exact (hgate_omit C.gates[j.val] (List.getElem_mem j.isLt)).2 hmem
  have hu_eq : u = u' := hdead_u u hu_dead
  have hv_eq : v = v' := hdead_v v hv_dead
  subst hu_eq; subst hv_eq
  -- Deduce matching equations h1 and h2 from tap collisions!
  have h1_r : ∀ r : Fin g,
      dot d (label (rowOf r)) (label v) + Q (label (rowOf r)) = dot d (label u) (label (colOf r)) + Q (label u) ∧
      dot d (label (rowOf r)) (label v) + Q (label (rowOf r)) = dot d (label (rowOf r)) (label (colOf r)) + Q (label (rowOf r)) := by
    intro r
    have htap_uv : (fun h => (C.wires (oneEach (rowOf r) v)).getD (tap h) false) =
                   (fun h => (C.wires (oneEach u (colOf r))).getD (tap h) false) := by
      funext h
      rcases htap_part h with ⟨r', hr'⟩ | ⟨i, hiu, hnom, hi⟩ | ⟨j, hjv, hnom, hj⟩
      · rw [hr', hgate_ev r' (rowOf r) v, hgate_ev r' u (colOf r)]
        simp [(hrow_u' r').symm, (hcol_v' r').symm, hrow_inj.eq_iff, hcol_inj.eq_iff]
      · rw [hi, wires_input_getD C _ i.val (by rw [oneEach_length]; omega),
            wires_input_getD C _ i.val (by rw [oneEach_length]; omega),
            oneEach_getD_left, oneEach_getD_left]
        simp [(hnom r).symm, hiu]
      · rw [hj, wires_input_getD C _ (N + j.val) (by rw [oneEach_length]; omega),
            wires_input_getD C _ (N + j.val) (by rw [oneEach_length]; omega),
            oneEach_getD_right, oneEach_getD_right]
        simp [(hnom r).symm, hjv]
    have htap_rr : (fun h => (C.wires (oneEach (rowOf r) v)).getD (tap h) false) =
                   (fun h => (C.wires (oneEach (rowOf r) (colOf r))).getD (tap h) false) := by
      funext h
      rcases htap_part h with ⟨r', hr'⟩ | ⟨i, hiu, hnom, hi⟩ | ⟨j, hjv, hnom, hj⟩
      · rw [hr', hgate_ev r' (rowOf r) v, hgate_ev r' (rowOf r) (colOf r)]
        simp [(hcol_v' r').symm, hrow_inj.eq_iff, hcol_inj.eq_iff]
      · rw [hi, wires_input_getD C _ i.val (by rw [oneEach_length]; omega),
            wires_input_getD C _ i.val (by rw [oneEach_length]; omega),
            oneEach_getD_left, oneEach_getD_left]
      · rw [hj, wires_input_getD C _ (N + j.val) (by rw [oneEach_length]; omega),
            wires_input_getD C _ (N + j.val) (by rw [oneEach_length]; omega),
            oneEach_getD_right, oneEach_getD_right]
        simp [(hnom r).symm, hjv]
    constructor
    · have hL := congrArg L htap_uv; rw [heval, heval] at hL; exact zmod2_eq_of_decide_eq hL
    · have hL := congrArg L htap_rr; rw [heval, heval] at hL; exact zmod2_eq_of_decide_eq hL
  have h2_r : ∀ r1 r2 : Fin g,
      dot d (label (rowOf r1)) (label (colOf r2)) + Q (label (rowOf r1)) =
      dot d (label (rowOf r2)) (label (colOf r1)) + Q (label (rowOf r2)) := by
    intro r1 r2
    have htap_eq : (fun h => (C.wires (oneEach (rowOf r1) (colOf r2))).getD (tap h) false) =
                   (fun h => (C.wires (oneEach (rowOf r2) (colOf r1))).getD (tap h) false) := by
      funext h
      rcases htap_part h with ⟨r', hr'⟩ | ⟨i, hiu, hnom, hi⟩ | ⟨j, hjv, hnom, hj⟩
      · rw [hr', hgate_ev r' (rowOf r1) (colOf r2), hgate_ev r' (rowOf r2) (colOf r1)]
        simp only [hrow_inj.eq_iff, hcol_inj.eq_iff, Bool.or_comm]
      · rw [hi, wires_input_getD C _ i.val (by rw [oneEach_length]; omega),
            wires_input_getD C _ i.val (by rw [oneEach_length]; omega),
            oneEach_getD_left, oneEach_getD_left]
        simp [(hnom r1).symm, (hnom r2).symm]
      · rw [hj, wires_input_getD C _ (N + j.val) (by rw [oneEach_length]; omega),
            wires_input_getD C _ (N + j.val) (by rw [oneEach_length]; omega),
            oneEach_getD_right, oneEach_getD_right]
        simp [(hnom r1).symm, (hnom r2).symm]
    have hL := congrArg L htap_eq; rw [heval, heval] at hL; exact zmod2_eq_of_decide_eq hL
  let S : Finset (Fin d → ZMod 2) := Finset.univ.image (fun r : Fin g => label (rowOf r))
  have hScard : S.card = g := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ (fun r1 r2 h => hrow_inj (label.injective h)), Finset.card_univ, Fintype.card_fin]
  have hα_not : label u ∉ S := by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro r hr; exact hrow_u' r (label.injective hr)
  let φ : (Fin d → ZMod 2) → (Fin d → ZMod 2) := fun a =>
    if h : ∃ r : Fin g, label (rowOf r) = a then label (colOf h.choose) else 0
  have hφ_row : ∀ r : Fin g, φ (label (rowOf r)) = label (colOf r) := by
    intro r
    have hex : ∃ s : Fin g, label (rowOf s) = label (rowOf r) := ⟨r, rfl⟩
    dsimp only [φ]; rw [dif_pos hex]
    have hEq : hex.choose = r := hrow_inj (label.injective hex.choose_spec)
    rw [hEq]
  have hβ_not : ∀ a ∈ S, φ a ≠ label v := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨r, _, rfl⟩
    rw [hφ_row r]; intro hEq; exact hcol_v' r (label.injective hEq)
  have hφ_inj : Set.InjOn φ (S : Set (Fin d → ZMod 2)) := by
    intro a1 ha1 a2 ha2 hEq
    rcases Finset.mem_image.mp ha1 with ⟨r1, _, rfl⟩
    rcases Finset.mem_image.mp ha2 with ⟨r2, _, rfl⟩
    rw [hφ_row r1, hφ_row r2] at hEq
    have : r1 = r2 := hcol_inj (label.injective hEq)
    rw [this]
  have h1S : ∀ a ∈ S,
      dot d a (label v) + Q a = dot d (label u) (φ a) + Q (label u) ∧
      dot d a (label v) + Q a = dot d a (φ a) + Q a := by
    intro a ha; rcases Finset.mem_image.mp ha with ⟨r, _, rfl⟩
    rw [hφ_row r]; exact h1_r r
  have h2S : ∀ a1 ∈ S, ∀ a2 ∈ S,
      dot d a1 (φ a2) + Q a1 = dot d a2 (φ a1) + Q a2 := by
    intro a1 ha1 a2 ha2
    rcases Finset.mem_image.mp ha1 with ⟨r1, _, rfl⟩
    rcases Finset.mem_image.mp ha2 with ⟨r2, _, rfl⟩
    rw [hφ_row r1, hφ_row r2]; exact h2_r r1 r2
  rcases matching_forces_p_parity hd Q (label u) (label v) S hα_not (by rw [hScard]; exact hge) φ hβ_not hφ_inj h1S h2S with
    ⟨p, hcond, hcnt⟩
  rw [hScard] at hcnt
  exact ⟨p, hcond, hcnt⟩

private lemma fits_zero {d : Nat} (_hd : 2 ≤ d)
    (label : Fin (2 ^ d) ≃ (Fin d → ZMod 2)) (Q : (Fin d → ZMod 2) → ZMod 2)
    (k : Nat) (hgk : 0 + k + 2 = 2 * 2 ^ d) (u v : Fin (2 ^ d)) :
    ∃ (C : Circuit) (tap : Fin k → Nat) (L : (Fin k → Bool) → Bool),
      C.size ≤ 0 ∧ Monotone2 C ∧ ReadsBack (2 ^ d + 2 ^ d) C ∧
      (∀ h, tap h < 2 ^ d + 2 ^ d + C.size) ∧
      (∀ gate ∈ C.gates, u.val ∉ gate.inputs ∧ 2 ^ d + v.val ∉ gate.inputs) ∧
      (∀ h, tap h ≠ u.val ∧ tap h ≠ 2 ^ d + v.val) ∧
      ∀ i j, L (fun h => (C.wires (oneEach i j)).getD (tap h) false) =
        decide (dot d (label i) (label j) + Q (label i) = 1) := by
  classical
  have hgN : 0 < 2 ^ d := Nat.pow_pos (by omega)
  rcases build_matching_encoder_Q label Q 0 k hgN hgk u v Fin.elim0 Fin.elim0
    (fun r => Fin.elim0 r) (fun r => Fin.elim0 r) (fun r => Fin.elim0 r) (fun r => Fin.elim0 r)
    (fun r => Fin.elim0 r) (fun r => Fin.elim0 r) with
    ⟨C, tap, hCsz, hM, hB, htap_lt, hgate_omit, htap_omit, hcons, _, _, _, _, _⟩
  let L : (Fin k → Bool) → Bool := fun z =>
    if h : ∃ p : Fin (2 ^ d) × Fin (2 ^ d),
        (fun t => (C.wires (oneEach p.1 p.2)).getD (tap t) false) = z
    then decide (dot d (label h.choose.1) (label h.choose.2) + Q (label h.choose.1) = 1)
    else false
  refine ⟨C, tap, L, le_of_eq hCsz, hM, hB, htap_lt, hgate_omit, htap_omit, ?_⟩
  intro i j
  have hex : ∃ p : Fin (2 ^ d) × Fin (2 ^ d),
      (fun t => (C.wires (oneEach p.1 p.2)).getD (tap t) false) =
      (fun t => (C.wires (oneEach i j)).getD (tap t) false) := ⟨⟨i, j⟩, rfl⟩
  dsimp only [L]; rw [dif_pos hex]
  rw [hcons hex.choose.1 hex.choose.2 i j hex.choose_spec]

private lemma exists_p_nonzero {d : Nat} (hd : 2 ≤ d) (α : Fin d → ZMod 2) (hα0 : α ≠ 0) :
    ∃ p : Fin d → ZMod 2, p ≠ 0 ∧ dot d α p = (d : ZMod 2) := by
  by_cases hev : Even d
  · have hd0 : (d : ZMod 2) = 0 := (even_iff_zmod2_zero d).mp hev
    let H : Finset (Fin d → ZMod 2) := Finset.univ.filter (fun p => dot d α p = 0)
    have hHcard : H.card = 2 ^ (d - 1) := by
      have hEq : H = Finset.univ.filter (fun p => dot d p α = 0) := by
        ext p; simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]; rw [dot_comm]
      have h2 := card_hyperplane α hα0
      have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
        cases d with
        | zero => omega
        | succ m => simp [pow_succ, mul_comm]
      rw [hEq]; omega
    have h2le : 2 ≤ H.card := by
      rw [hHcard]
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hne : (H.erase 0).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      have h0 : (H.erase 0).card = 0 := by rw [he]; rfl
      have hle : H.card - 1 ≤ (H.erase 0).card := Finset.pred_card_le_card_erase
      omega
    rcases hne with ⟨p, hp⟩
    refine ⟨p, (Finset.mem_erase.mp hp).1, ?_⟩
    rw [hd0]; exact (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2
  · have hd1 : (d : ZMod 2) = 1 := (zmod2_ne_zero_iff _).mp (fun h0 => hev ((even_iff_zmod2_zero d).mpr h0))
    rcases exists_dot_one α hα0 with ⟨p, hp⟩
    have hαp : dot d α p = 1 := by rw [dot_comm]; exact hp
    have hp0 : p ≠ 0 := fun h => by rw [h, dot_zero_right] at hαp; exact zero_ne_one hαp
    exact ⟨p, hp0, by rw [hd1]; exact hαp⟩

end PEqualNP.Outside.L_lib_2311


theorem PEqualNP.Outside.L_lib_2311 :
    ∀ d : ℕ, 2 ≤ d →
      let N := 2^d
      let V := Fin d → ZMod 2
      let dot := fun (x y : V) => ∑ j : Fin d, x j * y j
      ∀ (label : Fin N ≃ V) (Q : V → ZMod 2) (g k : ℕ),
      0 < k → g+k+2 = 2*N →
      let fits := fun (u v : Fin N) => ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → ℕ)
           (L : (Fin k → Bool) → Bool),
        C.size ≤ g ∧ PEqualNP.MetaComplexity.Monotone2 C ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (N+N) C ∧ (∀ h, tap h < N+N+C.size) ∧
        (∀ gate ∈ C.gates, u.val ∉ gate.inputs ∧ N+v.val ∉ gate.inputs) ∧
        (∀ h, tap h ≠ u.val ∧ tap h ≠ N+v.val) ∧
        ∀ i j, L (fun h => (C.wires (PEqualNP.Represents.oneEach i j)).getD (tap h) false) =
          decide (dot (label i) (label j) + Q (label i) = 1)
      ((∃ u v, fits u v) ↔ ∃ (w : V) (e : ZMod 2),
        g < (Finset.univ.filter (fun x : V => Q x = dot w x + e)).card) ∧
      (N ≤ 2*g → ∀ u v : Fin N, (fits u v ↔ ∃ p : V,
        ((label u = 0 ∧ p = 0 ∧ Even d) ∨
          (label u ≠ 0 ∧ p ≠ 0 ∧ dot (label u) p = (d : ZMod 2))) ∧
        g < (Finset.univ.filter (fun x : V =>
          Q x + Q (label u) = dot (label v + p) (x + label u))).card)) := by
  intro d hd N V dot label Q g k _hk hgk fits
  have hpart2 : N ≤ 2 * g → ∀ u v : Fin N, (fits u v ↔ ∃ p : V,
      ((label u = 0 ∧ p = 0 ∧ Even d) ∨
        (label u ≠ 0 ∧ p ≠ 0 ∧ dot (label u) p = (d : ZMod 2))) ∧
      g < (Finset.univ.filter (fun x : V =>
        Q x + Q (label u) = dot (label v + p) (x + label u))).card) := by
    intro hge u v
    constructor
    · rintro ⟨C, tap, L, hsz, hM, hB, htap_lt, hgate_omit, htap_omit, heval⟩
      exact PEqualNP.Outside.L_lib_2311.fits_imp_p_large hd label Q g k hgk hge u v
        C tap L hsz hM hB htap_lt hgate_omit htap_omit heval
    · rintro ⟨p, hcond, hcnt⟩
      exact PEqualNP.Outside.L_lib_2311.fits_from_p hd label Q g k hgk u v p hcond hcnt
  refine ⟨?_, hpart2⟩
  constructor
  · rintro ⟨u, v, hfits⟩
    by_cases hge : N ≤ 2 * g
    · rcases (hpart2 hge u v).mp hfits with ⟨p, _, hcnt⟩
      refine ⟨label v + p, Q (label u) + dot (label v + p) (label u), ?_⟩
      have hfilt : Finset.univ.filter (fun x : V => Q x + Q (label u) = dot (label v + p) (x + label u)) =
          Finset.univ.filter (fun x : V => Q x = dot (label v + p) x + (Q (label u) + dot (label v + p) (label u))) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hadd : dot (label v + p) (x + label u) = dot (label v + p) x + dot (label v + p) (label u) :=
          PEqualNP.Outside.L_lib_2311.dot_add_right d (label v + p) x (label u)
        rw [hadd]
        have hs := PEqualNP.Outside.L_lib_2311.zmod2_add_self (Q (label u))
        constructor <;> intro h
        · calc Q x = (Q x + Q (label u)) + Q (label u) := by
                calc Q x = Q x + (Q (label u) + Q (label u)) := by rw [hs, add_zero]
                  _ = (Q x + Q (label u)) + Q (label u) := by ring
            _ = (dot (label v + p) x + dot (label v + p) (label u)) + Q (label u) := by rw [h]
            _ = dot (label v + p) x + (Q (label u) + dot (label v + p) (label u)) := by ring
        · rw [h]
          calc dot (label v + p) x + (Q (label u) + dot (label v + p) (label u)) + Q (label u)
              = dot (label v + p) x + dot (label v + p) (label u) + (Q (label u) + Q (label u)) := by ring
            _ = dot (label v + p) x + dot (label v + p) (label u) := by rw [hs, add_zero]
      rw [← hfilt]; exact hcnt
    · -- 2 * g < N: take w = 0 and e = 0 or 1!
      let E0 : Finset V := Finset.univ.filter (fun x : V => Q x = 0)
      let E1 : Finset V := Finset.univ.filter (fun x : V => Q x = 1)
      have hdisj : Disjoint E0 E1 := Finset.disjoint_filter.mpr (fun x _ h0 h1 => zero_ne_one (h0.symm.trans h1))
      have hunion : E0 ∪ E1 = Finset.univ := by
        ext x; simp only [E0, E1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact PEqualNP.Outside.L_lib_2311.zmod2_eq_zero_or_one (Q x)
      have hsum : E0.card + E1.card = N := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, ZMod.card]
      by_cases h0 : g < E0.card
      · refine ⟨0, 0, ?_⟩
        have hEq : Finset.univ.filter (fun x : V => Q x = dot 0 x + 0) = E0 := by
          ext x; simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and]
          have hz : dot 0 x = 0 := PEqualNP.Outside.L_lib_2311.dot_zero_left d x
          rw [hz, zero_add]
        rw [hEq]; exact h0
      · refine ⟨0, 1, ?_⟩
        have h1 : g < E1.card := by omega
        have hEq : Finset.univ.filter (fun x : V => Q x = dot 0 x + 1) = E1 := by
          ext x; simp only [E1, Finset.mem_filter, Finset.mem_univ, true_and]
          have hz : dot 0 x = 0 := PEqualNP.Outside.L_lib_2311.dot_zero_left d x
          rw [hz, zero_add]
        rw [hEq]; exact h1
  · rintro ⟨w, e, hcnt⟩
    by_cases hg0 : g = 0
    · subst hg0
      have hNpos : 0 < N := Nat.pow_pos (by omega)
      exact ⟨⟨0, hNpos⟩, ⟨0, hNpos⟩, PEqualNP.Outside.L_lib_2311.fits_zero hd label Q k hgk ⟨0, hNpos⟩ ⟨0, hNpos⟩⟩
    · let E : Finset V := Finset.univ.filter (fun x : V => Q x = dot w x + e)
      have h2le : 2 ≤ E.card := by change g < E.card at hcnt; omega
      have hne : (E.erase 0).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        have h0 : (E.erase 0).card = 0 := by rw [he]; rfl
        have hle : E.card - 1 ≤ (E.erase 0).card := Finset.pred_card_le_card_erase
        omega
      rcases hne with ⟨α, hα⟩
      have hα0 : α ≠ 0 := (Finset.mem_erase.mp hα).1
      have hαE : Q α = dot w α + e := (Finset.mem_filter.mp (Finset.mem_erase.mp hα).2).2
      rcases PEqualNP.Outside.L_lib_2311.exists_p_nonzero hd α hα0 with ⟨p, hp0, hαp⟩
      let u : Fin N := label.symm α
      let v : Fin N := label.symm (w + p)
      have hlu : label u = α := label.apply_symm_apply α
      have hlv : label v = w + p := label.apply_symm_apply (w + p)
      have hvp : label v + p = w := by
        rw [hlv]; funext j
        change (w j + p j) + p j = w j
        have hs := PEqualNP.Outside.L_lib_2311.zmod2_add_self (p j)
        calc w j + p j + p j = w j + (p j + p j) := by ring
          _ = w j + 0 := by rw [hs]
          _ = w j := add_zero _
      have hsub : E ⊆ Finset.univ.filter (fun x : V => Q x + Q (label u) = dot (label v + p) (x + label u)) := by
        intro x hx
        have hxE : Q x = dot w x + e := (Finset.mem_filter.mp hx).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hadd : dot w (x + α) = dot w x + dot w α := PEqualNP.Outside.L_lib_2311.dot_add_right d w x α
        rw [hlu, hvp, hxE, hαE, hadd]
        have hse := PEqualNP.Outside.L_lib_2311.zmod2_add_self e
        calc dot w x + e + (dot w α + e) = dot w x + dot w α + (e + e) := by ring
          _ = dot w x + dot w α := by rw [hse, add_zero]
      have hcnt' : g < (Finset.univ.filter (fun x : V =>
          Q x + Q (label u) = dot (label v + p) (x + label u))).card :=
        lt_of_lt_of_le hcnt (Finset.card_le_card hsub)
      refine ⟨u, v, PEqualNP.Outside.L_lib_2311.fits_from_p hd label Q g k hgk u v p ?_ hcnt'⟩
      right; rw [hlu]; exact ⟨hα0, hp0, hαp⟩
