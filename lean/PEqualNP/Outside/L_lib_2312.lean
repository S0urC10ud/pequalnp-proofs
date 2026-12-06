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

namespace PEqualNP.Outside.L_lib_2312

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
private lemma matching_forces_odd_alpha_beta {d : Nat} (hd : 2 ≤ d) (hodd : ¬ Even d)
    (α β : Fin d → ZMod 2) (S : Finset (Fin d → ZMod 2))
    (hα_not : α ∉ S) (hcard : 2 ^ d ≤ 2 * S.card)
    (φ : (Fin d → ZMod 2) → (Fin d → ZMod 2))
    (hβ_not : ∀ a ∈ S, φ a ≠ β)
    (hinj : Set.InjOn φ (S : Set (Fin d → ZMod 2)))
    (h1 : ∀ a ∈ S, dot d a β = dot d α (φ a) ∧ dot d a β = dot d a (φ a))
    (h2 : ∀ a1 ∈ S, ∀ a2 ∈ S, dot d a1 (φ a2) = dot d a2 (φ a1)) :
    α ≠ 0 ∧ β ≠ 0 ∧ dot d α β = 1 ∧ (0 ∈ S → φ 0 = 0) := by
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
  have hψ_sym : ∀ x ∈ S', ∀ y ∈ S', dot d x (ψ y) = dot d y (ψ x) := by
    intro x hx y hy
    have hstep : ∀ a1 a2 : Fin d → ZMod 2, a1 ∈ S → a2 ∈ S →
        dot d (a1 + α) (φ a2 + β) = dot d (a2 + α) (φ a1 + β) := by
      intro a1 a2 ha1 ha2
      rw [dot_add_right, dot_add_right, dot_add_left, dot_add_left, dot_add_left, dot_add_left]
      rw [h2 a1 ha1 a2 ha2, (h1 a1 ha1).1, (h1 a2 ha2).1]
      ring
    have hres := hstep (x + α) (y + α) ((hS'_mem x).mp hx) ((hS'_mem y).mp hy)
    simpa only [ψ, hadd_inv] using hres
  have hψ_diag : ∀ x ∈ S', dot d x (ψ x) = dot d x β ∧ dot d x β = dot d α (ψ x) := by
    intro x hx
    have hstep : ∀ a : Fin d → ZMod 2, a ∈ S →
        dot d (a + α) (φ a + β) = dot d (a + α) β ∧ dot d (a + α) β = dot d α (φ a + β) := by
      intro a ha
      have h1a := h1 a ha
      constructor
      · rw [dot_add_right, dot_add_left, dot_add_left, ← h1a.2, ← h1a.1]
        have hs := zmod2_add_self (dot d a β)
        calc dot d a β + dot d a β + (dot d a β + dot d α β)
            = (dot d a β + dot d a β) + (dot d a β + dot d α β) := by ring
          _ = 0 + (dot d a β + dot d α β) := by rw [hs]
          _ = dot d a β + dot d α β := zero_add _
      · rw [dot_add_left, dot_add_right, h1a.1]
    have hres := hstep (x + α) ((hS'_mem x).mp hx)
    simpa only [ψ, hadd_inv] using hres
  -- Pick a basis of (Fin d → ZMod 2) contained in S' via span(S') = ⊤!
  have hspan : Submodule.span (ZMod 2) (S' : Set (Fin d → ZMod 2)) = ⊤ :=
    large_zero_free_span_eq_top S' h0_not_S' (by rw [hS'_card]; exact hcard)
  -- Define A on a basis extracted from S'!
  have hgen : ∃ (e : Fin d → (Fin d → ZMod 2)), (∀ i, e i ∈ S') ∧
      LinearIndependent (ZMod 2) e ∧ Submodule.span (ZMod 2) (Set.range e) = ⊤ := by
    rcases exists_linearIndependent (ZMod 2) (S' : Set (Fin d → ZMod 2)) with ⟨t, ht_sub, ht_sp, ht_li⟩
    rw [hspan] at ht_sp
    haveI : Fintype t := Set.Finite.fintype (S'.finite_toSet.subset ht_sub)
    let b := Module.Basis.mk ht_li (le_of_eq (by rw [Subtype.range_coe]; exact ht_sp.symm))
    have hcard_t : Fintype.card t = d := by
      have h1 := Module.finrank_eq_card_basis b
      rw [Module.finrank_fin_fun] at h1
      exact h1.symm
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
    -- Show bilinear on basis!
    have hdot_lin : ∀ u : Fin d → ZMod 2,
        ∀ w, dot d u (A w) = dot d w (A u) := by
      intro u
      -- Reduce both u and w to basis elements!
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
    exact hdot_lin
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
    calc A x j = A x j + 0 := (add_zero _).symm
      _ = A x j + (ψ x j + ψ x j) := by rw [hself]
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
      calc φ (x + α) j = φ (x + α) j + 0 := (add_zero _).symm
        _ = φ (x + α) j + (β j + β j) := by rw [hself]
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
  have hAα_eq_β : A α = β := by
    have hdiff0 : ∀ w : Fin d → ZMod 2, dot d w (A α + β) = 0 := by
      intro w
      have hw_mem : w ∈ Submodule.span (ZMod 2) (Set.range e) := by rw [he_sp]; trivial
      induction hw_mem using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨i, rfl⟩
        rw [dot_add_right, hA_sym (e i) α, hAe i, dot_comm (d := d) (e i) β,
            ← (hψ_diag (e i) (heS' i)).2, dot_comm, zmod2_add_self]
      | zero => exact dot_zero_left d _
      | add y1 y2 _ _ ih1 ih2 => rw [dot_add_left, ih1, ih2, add_zero]
      | smul c y _ ih => rw [dot_smul_left, ih, mul_zero]
    have hz := dot_eq_zero_forall_imp_zero _ hdiff0
    funext j; have hj := congrFun hz j; simp only [Pi.add_apply, Pi.zero_apply] at hj
    have hself := zmod2_add_self (β j)
    calc A α j = A α j + (β j + β j) := by rw [hself, add_zero]
      _ = (A α j + β j) + β j := by ring
      _ = 0 + β j := by rw [hj]
      _ = β j := zero_add _
  have hchar : ∀ w : Fin d → ZMod 2, dot d w (A w) = dot d α (A w) := by
    intro w
    have hw_mem : w ∈ Submodule.span (ZMod 2) (Set.range e) := by rw [he_sp]; trivial
    induction hw_mem using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩
      rw [hAe i, (hψ_diag (e i) (heS' i)).1, (hψ_diag (e i) (heS' i)).2]
    | zero => simp [dot]
    | add x1 x2 _ _ ih1 ih2 =>
      rw [map_add, dot_add_left, dot_add_right, dot_add_right, dot_add_right, ih1, ih2]
      rw [hA_sym x2 x1]
      calc dot d α (A x1) + dot d x1 (A x2) + (dot d x1 (A x2) + dot d α (A x2))
          = dot d α (A x1) + (dot d x1 (A x2) + dot d x1 (A x2)) + dot d α (A x2) := by ring
        _ = dot d α (A x1) + 0 + dot d α (A x2) := by rw [zmod2_add_self]
        _ = dot d α (A x1) + dot d α (A x2) := by ring
    | smul c x _ ih =>
      rw [map_smul, dot_smul_left, dot_smul_right, dot_smul_right, ← mul_assoc, zmod2_mul_self, ih]
  -- Apply gf2_sym_form_parity to B(x, y) := dot d x (A y) on ⊤!
  let B : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x =>
        { toFun := fun y => dot d x (A y)
          map_add' := fun y1 y2 => by rw [map_add, dot_add_right]
          map_smul' := fun r y => by rw [map_smul, dot_smul_right]; rfl }
      map_add' := fun x1 x2 => LinearMap.ext (fun y => dot_add_left d x1 x2 (A y))
      map_smul' := fun r x => LinearMap.ext (fun y => dot_smul_left d r x (A y)) }
  have hB_sym : ∀ x y, B x y = B y x := fun x y => hA_sym x y
  have hB_nd : ∀ x ∈ (⊤ : Submodule (ZMod 2) (Fin d → ZMod 2)),
      (∀ y ∈ (⊤ : Submodule (ZMod 2) (Fin d → ZMod 2)), B x y = 0) → x = 0 := by
    intro x _ hxy
    have hAx0 : A x = 0 := dot_eq_zero_forall_imp_zero (A x) (fun y => by
      have := hxy y trivial; dsimp only [B, LinearMap.coe_mk, AddHom.coe_mk] at this
      rw [hA_sym y x]; exact this)
    exact hA_inj x hAx0
  have hdim_top : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin d → ZMod 2)) = d := by
    rw [finrank_top, Module.finrank_fin_fun]
  have hpar := gf2_sym_form_parity B hB_sym d ⊤ hdim_top hB_nd α trivial (fun x _ => hchar x)
  dsimp only [B, LinearMap.coe_mk, AddHom.coe_mk] at hpar
  rw [hAα_eq_β] at hpar
  have hd1 : (d : ZMod 2) = 1 := (zmod2_ne_zero_iff (d : ZMod 2)).mp (fun h0 => hodd ((even_iff_zmod2_zero d).mpr h0))
  rw [hd1] at hpar
  have hα0 : α ≠ 0 := fun h => by rw [h, dot_zero_left] at hpar; exact zero_ne_one hpar
  have hβ0 : β ≠ 0 := fun h => by rw [h, dot_zero_right] at hpar; exact zero_ne_one hpar
  refine ⟨hα0, hβ0, hpar, ?_⟩
  intro h0S
  have hαS' : α ∈ S' := (hS'_mem α).mpr (by have hαα : α + α = 0 := funext (fun j => zmod2_add_self (α j)); rwa [hαα])
  have hψα : ψ α = A α := (hA_eq_ψ α hαS').symm
  dsimp only [ψ] at hψα
  rw [hAα_eq_β] at hψα
  have hαα : α + α = 0 := by funext j; exact zmod2_add_self (α j)
  rw [hαα] at hψα
  funext j
  have hj := congrFun hψα j
  simp only [Pi.add_apply, Pi.zero_apply] at hj ⊢
  have hself := zmod2_add_self (β j)
  calc φ 0 j = φ 0 j + (β j + β j) := by rw [hself, add_zero]
    _ = (φ 0 j + β j) + β j := by ring
    _ = β j + β j := by rw [hj]
    _ = 0 := hself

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
private lemma tight_mono_encoder_structure {d : Nat} (hd : 2 ≤ d)
    (label : Fin (2 ^ d) ≃ (Fin d → ZMod 2)) (g k : Nat)
    (hgN : g < 2 ^ d) (hgk : g + k + 2 = 2 * 2 ^ d)
    (C : Circuit) (tap : Fin k → Nat) (L : (Fin k → Bool) → Bool)
    (hsz : C.size ≤ g) (hM : Monotone2 C) (hB : ReadsBack (2 ^ d + 2 ^ d) C)
    (htap_lt : ∀ h, tap h < 2 ^ d + 2 ^ d + C.size)
    (heval : ∀ i j : Fin (2 ^ d),
      L (fun h => (C.wires (oneEach i j)).getD (tap h) false) = decide (dot d (label i) (label j) = 1)) :
    ∃ (u v : Fin (2 ^ d)) (rowOf : Fin g → Fin (2 ^ d)) (colOf : Fin g → Fin (2 ^ d)),
      C.size = g ∧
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
    rcases exists_dot_diff_avoiding hd (label u1) (label u2) (fun h => hne (label.injective h)) 0 with ⟨y, _, hy⟩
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
    rcases zmod2_eq_zero_or_one (dot d (label u1) y) with h1' | h1' <;>
    rcases zmod2_eq_zero_or_one (dot d (label u2) y) with h2' | h2'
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
    rcases zmod2_eq_zero_or_one (dot d (label v1) x) with h1' | h1' <;>
    rcases zmod2_eq_zero_or_one (dot d (label v2) x) with h2' | h2'
    · exact hx (h1'.trans h2'.symm)
    · simp [h1', h2'] at hL
    · simp [h1', h2'] at hL
    · exact hx (h1'.trans h2'.symm)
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
        rcases exists_dot_diff_avoiding hd (label a1) (label a2) (fun h => hne (label.injective h)) (label b_excl) with ⟨y, hy_ne, hy_diff⟩
        let j := label.symm y
        have hj_ne : j ≠ b_excl := fun h => hy_ne (by rw [← h, label.apply_symm_apply])
        have htap_eq : (fun h => (C.wires (oneEach a1 j)).getD (tap h) false) =
            (fun h => (C.wires (oneEach a2 j)).getD (tap h) false) := funext (hall j hj_ne)
        have hL := congrArg L htap_eq
        rw [heval a1 j, heval a2 j, label.apply_symm_apply] at hL
        rcases zmod2_eq_zero_or_one (dot d (label a1) y) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (dot d (label a2) y) with h2 | h2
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
        rcases zmod2_eq_zero_or_one (dot d (label b1) x) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (dot d (label b2) x) with h2 | h2
        · exact hx_diff (h1.trans h2.symm)
        · simp [h1, h2] at hL
        · simp [h1, h2] at hL
        · exact hx_diff (h1.trans h2.symm)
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
  refine ⟨u, v, rowOf, colOf, hCsize_eq, hrow_inj, hcol_inj,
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

-- =========================================================================
-- SECTION 4: Lower bound for Odd d ∧ N ≤ 2 * g
-- =========================================================================

private def bothPin {k : Nat} (L : (Fin k → Bool) → Bool) (h : Fin k) : Prop :=
  ∀ v : Bool, ∃ z : Fin k → Bool,
    L (Function.update z h false) = v ∧ L (Function.update z h true) = !v

private lemma lower_bound_odd {d : Nat} (hd : 2 ≤ d) (hodd : ¬ Even d)
    (label : Fin (2 ^ d) ≃ (Fin d → ZMod 2)) (g k b : Nat)
    (hgN : g < 2 ^ d) (hgk : g + k + 2 = 2 * 2 ^ d) (h2g : 2 ^ d ≤ 2 * g)
    (C : Circuit) (tap : Fin k → Nat) (L : (Fin k → Bool) → Bool)
    (hsz : C.size ≤ g) (hM : Monotone2 C) (hB : ReadsBack (2 ^ d + 2 ^ d) C)
    (htap_lt : ∀ h, tap h < 2 ^ d + 2 ^ d + C.size)
    (hbin : (@Finset.filter (Fin k) (bothPin L) (Classical.decPred _) Finset.univ).card ≤ b)
    (heval : ∀ i j : Fin (2 ^ d),
      L (fun h => (C.wires (oneEach i j)).getD (tap h) false) = decide (dot d (label i) (label j) = 1)) :
    (if g + 1 = 2 ^ d then k - 1 else k - 2) ≤ b := by
  classical
  let N := 2 ^ d
  let W := N + N
  rcases tight_mono_encoder_structure hd label g k hgN hgk C tap L hsz hM hB htap_lt heval with
    ⟨u, v, rowOf, colOf, hCsz, hrow_inj, hcol_inj, hrow_u, hcol_v, hgate_ev, hgate_tap, hrow_tap, hcol_tap, htap_cases⟩
  -- For any `i ≠ u`, there is a unique tap `rowTap i : Fin k` (either a gate `rowOf r = i`, or unmatched row `i`)!
  let pat : Fin N → Fin N → (Fin k → Bool) := fun i j h => (C.wires (oneEach i j)).getD (tap h) false
  have hpat_uv : pat u v = fun _ => false := by
    funext h; dsimp only [pat]
    rcases htap_cases h with ⟨r, hr⟩ | ⟨i, hiu, _, hi⟩ | ⟨j, hjv, _, hj⟩
    · rw [hr, hgate_ev r u v]; simp [(hrow_u r).symm, (hcol_v r).symm]
    · rw [hi, wires_input_getD C _ i.val (by rw [oneEach_length]; omega), oneEach_getD_left]
      simp [hiu]
    · rw [hj, wires_input_getD C _ (N + j.val) (by rw [oneEach_length]; omega), oneEach_getD_right]
      simp [hjv]
  have hpat_row : ∀ i : Fin N, i ≠ u → ∃ h0 : Fin k,
      pat i v = Function.update (fun _ => false) h0 true ∧
      ((∃ r : Fin g, rowOf r = i ∧ tap h0 = W + r.val) ∨ ((∀ r, rowOf r ≠ i) ∧ tap h0 = i.val)) := by
    intro i hiu
    by_cases hex : ∃ r : Fin g, rowOf r = i
    · rcases hex with ⟨r, rfl⟩
      rcases hgate_tap r with ⟨h0, hh0, hh0_u⟩
      refine ⟨h0, ?_, Or.inl ⟨r, rfl, hh0⟩⟩
      funext h; dsimp only [pat]
      by_cases hh : h = h0
      · subst hh; rw [Function.update_self, hh0, hgate_ev r (rowOf r) v]; simp
      · rw [Function.update_of_ne hh]
        rcases htap_cases h with ⟨r', hr'⟩ | ⟨i', hi'u, hnom, hi'⟩ | ⟨j', hj'v, _, hj'⟩
        · have hrne : r' ≠ r := fun hEq => hh (hh0_u h (by dsimp only; rw [hr', hEq]))
          rw [hr', hgate_ev r' (rowOf r) v]
          have hne_r : rowOf r ≠ rowOf r' := fun hEq => hrne (hrow_inj hEq.symm)
          simp [hne_r, (hcol_v r').symm]
        · rw [hi', wires_input_getD C _ i'.val (by rw [oneEach_length]; omega), oneEach_getD_left]
          have hne_i : i' ≠ rowOf r := fun hEq => hnom r hEq.symm
          simp [hne_i]
        · rw [hj', wires_input_getD C _ (N + j'.val) (by rw [oneEach_length]; omega), oneEach_getD_right]
          simp [hj'v]
    · push Not at hex
      rcases hrow_tap i hiu hex with ⟨h0, hh0, hh0_u⟩
      refine ⟨h0, ?_, Or.inr ⟨hex, hh0⟩⟩
      funext h; dsimp only [pat]
      by_cases hh : h = h0
      · subst hh; rw [Function.update_self, hh0, wires_input_getD C _ i.val (by rw [oneEach_length]; omega), oneEach_getD_left]; simp
      · rw [Function.update_of_ne hh]
        rcases htap_cases h with ⟨r', hr'⟩ | ⟨i', hi'u, _, hi'⟩ | ⟨j', hj'v, _, hj'⟩
        · rw [hr', hgate_ev r' i v]
          have hne_r : i ≠ rowOf r' := fun hEq => hex r' hEq.symm
          simp [hne_r, (hcol_v r').symm]
        · have hine : i' ≠ i := fun hEq => hh (hh0_u h (by dsimp only; rw [hi', hEq]))
          rw [hi', wires_input_getD C _ i'.val (by rw [oneEach_length]; omega), oneEach_getD_left]
          simp [hine]
        · rw [hj', wires_input_getD C _ (N + j'.val) (by rw [oneEach_length]; omega), oneEach_getD_right]
          simp [hj'v]
  have hpat_col : ∀ j : Fin N, j ≠ v → ∃ h0 : Fin k,
      pat u j = Function.update (fun _ => false) h0 true ∧
      ((∃ r : Fin g, colOf r = j ∧ tap h0 = W + r.val) ∨ ((∀ r, colOf r ≠ j) ∧ tap h0 = N + j.val)) := by
    intro j hjv
    by_cases hex : ∃ r : Fin g, colOf r = j
    · rcases hex with ⟨r, rfl⟩
      rcases hgate_tap r with ⟨h0, hh0, hh0_u⟩
      refine ⟨h0, ?_, Or.inl ⟨r, rfl, hh0⟩⟩
      funext h; dsimp only [pat]
      by_cases hh : h = h0
      · subst hh; rw [Function.update_self, hh0, hgate_ev r u (colOf r)]; simp
      · rw [Function.update_of_ne hh]
        rcases htap_cases h with ⟨r', hr'⟩ | ⟨i', hi'u, _, hi'⟩ | ⟨j', hj'v, hnom, hj'⟩
        · have hrne : r' ≠ r := fun hEq => hh (hh0_u h (by dsimp only; rw [hr', hEq]))
          rw [hr', hgate_ev r' u (colOf r)]
          have hne_c : colOf r ≠ colOf r' := fun hEq => hrne (hcol_inj hEq.symm)
          simp [hne_c, (hrow_u r').symm]
        · rw [hi', wires_input_getD C _ i'.val (by rw [oneEach_length]; omega), oneEach_getD_left]
          simp [hi'u]
        · rw [hj', wires_input_getD C _ (N + j'.val) (by rw [oneEach_length]; omega), oneEach_getD_right]
          have hne_j : j' ≠ colOf r := fun hEq => hnom r hEq.symm
          simp [hne_j]
    · push Not at hex
      rcases hcol_tap j hjv hex with ⟨h0, hh0, hh0_u⟩
      refine ⟨h0, ?_, Or.inr ⟨hex, hh0⟩⟩
      funext h; dsimp only [pat]
      by_cases hh : h = h0
      · subst hh; rw [Function.update_self, hh0, wires_input_getD C _ (N + j.val) (by rw [oneEach_length]; omega), oneEach_getD_right]; simp
      · rw [Function.update_of_ne hh]
        rcases htap_cases h with ⟨r', hr'⟩ | ⟨i', hi'u, _, hi'⟩ | ⟨j', hj'v, _, hj'⟩
        · rw [hr', hgate_ev r' u j]
          have hne_c : j ≠ colOf r' := fun hEq => hex r' hEq.symm
          simp [hne_c, (hrow_u r').symm]
        · rw [hi', wires_input_getD C _ i'.val (by rw [oneEach_length]; omega), oneEach_getD_left]
          simp [hi'u]
        · have hjne : j' ≠ j := fun hEq => hh (hh0_u h (by dsimp only; rw [hj', hEq]))
          rw [hj', wires_input_getD C _ (N + j'.val) (by rw [oneEach_length]; omega), oneEach_getD_right]
          simp [hjne]
  have hpat_pair : ∀ (i j : Fin N), i ≠ u → j ≠ v →
      ∀ (hi hj : Fin k), pat i v = Function.update (fun _ => false) hi true →
      pat u j = Function.update (fun _ => false) hj true →
      pat i j = Function.update (Function.update (fun _ => false) hi true) hj true := by
    intro i j hiu hjv hi hj hpi hpj
    funext h
    have hhi : (pat i v) h = decide (h = hi) := by
      rw [hpi]; by_cases hh : h = hi <;> simp [hh]
    have hhj : (pat u j) h = decide (h = hj) := by
      rw [hpj]; by_cases hh : h = hj <;> simp [hh]
    have hgoal : (Function.update (Function.update (fun _ => false) hi true) hj true) h =
        (decide (h = hi) || decide (h = hj)) := by
      by_cases h2 : h = hj <;> by_cases h1 : h = hi <;> simp [Function.update, h1, h2]
    rw [hgoal, ← hhi, ← hhj]
    dsimp only [pat]
    rcases htap_cases h with ⟨r, hr⟩ | ⟨i', hi'u, _, hi'⟩ | ⟨j', hj'v, _, hj'⟩
    · rw [hr, hgate_ev r i j, hgate_ev r i v, hgate_ev r u j]
      simp [(hrow_u r).symm, (hcol_v r).symm]
    · rw [hi', wires_input_getD C _ i'.val (by rw [oneEach_length]; omega),
          wires_input_getD C _ i'.val (by rw [oneEach_length]; omega),
          wires_input_getD C _ i'.val (by rw [oneEach_length]; omega),
          oneEach_getD_left, oneEach_getD_left, oneEach_getD_left]
      simp [hi'u]
    · rw [hj', wires_input_getD C _ (N + j'.val) (by rw [oneEach_length]; omega),
          wires_input_getD C _ (N + j'.val) (by rw [oneEach_length]; omega),
          wires_input_getD C _ (N + j'.val) (by rw [oneEach_length]; omega),
          oneEach_getD_right, oneEach_getD_right, oneEach_getD_right]
      simp [hj'v]
  -- Extract matching equalities in V = (Fin d → ZMod 2)!
  let α := label u
  let β := label v
  let S : Finset (Fin d → ZMod 2) := Finset.univ.image (fun r : Fin g => label (rowOf r))
  have hS_card : S.card = g := by
    dsimp only [S]; rw [Finset.card_image_of_injective _ (fun a b h => hrow_inj (label.injective h)), Finset.card_univ, Fintype.card_fin]
  have hα_not_S : α ∉ S := by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro r h; exact hrow_u r (label.injective h)
  let φ : (Fin d → ZMod 2) → (Fin d → ZMod 2) := fun a =>
    if h : ∃ r : Fin g, label (rowOf r) = a then label (colOf h.choose) else 0
  have hφ_at : ∀ r : Fin g, φ (label (rowOf r)) = label (colOf r) := by
    intro r; dsimp only [φ]
    have hex : ∃ r' : Fin g, label (rowOf r') = label (rowOf r) := ⟨r, rfl⟩
    rw [dif_pos hex]
    have := hrow_inj (label.injective hex.choose_spec)
    rw [this]
  have hβ_not : ∀ a ∈ S, φ a ≠ β := by
    intro a ha; rcases Finset.mem_image.mp ha with ⟨r, _, rfl⟩
    rw [hφ_at r]; intro h; exact hcol_v r (label.injective h)
  have hφ_inj : Set.InjOn φ (S : Set (Fin d → ZMod 2)) := by
    intro a1 ha1 a2 ha2 hEq
    rcases Finset.mem_image.mp ha1 with ⟨r1, _, rfl⟩
    rcases Finset.mem_image.mp ha2 with ⟨r2, _, rfl⟩
    rw [hφ_at r1, hφ_at r2] at hEq
    rw [hcol_inj (label.injective hEq)]
  have hdot_eq_of_pat : ∀ i1 j1 i2 j2 : Fin N, pat i1 j1 = pat i2 j2 →
      dot d (label i1) (label j1) = dot d (label i2) (label j2) := by
    intro i1 j1 i2 j2 hp
    have hL := congrArg L hp
    dsimp only [pat] at hL
    rw [heval i1 j1, heval i2 j2] at hL
    rcases zmod2_eq_zero_or_one (dot d (label i1) (label j1)) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (dot d (label i2) (label j2)) with h2 | h2 <;>
      simp [h1, h2] at hL ⊢
  have h1_match : ∀ a ∈ S, dot d a β = dot d α (φ a) ∧ dot d a β = dot d a (φ a) := by
    intro a ha; rcases Finset.mem_image.mp ha with ⟨r, _, rfl⟩
    rw [hφ_at r]
    rcases hgate_tap r with ⟨hr, hhr, hhr_u⟩
    rcases hpat_row (rowOf r) (hrow_u r) with ⟨h1, hp1, h1c⟩
    rcases hpat_col (colOf r) (hcol_v r) with ⟨h2, hp2, h2c⟩
    have hh1 : h1 = hr := by
      rcases h1c with ⟨r', hr', htap1⟩ | ⟨hnom, _⟩
      · rw [hrow_inj hr'] at htap1; exact hhr_u h1 htap1
      · exact absurd rfl (hnom r)
    have hh2 : h2 = hr := by
      rcases h2c with ⟨r', hr', htap2⟩ | ⟨hnom, _⟩
      · rw [hcol_inj hr'] at htap2; exact hhr_u h2 htap2
      · exact absurd rfl (hnom r)
    rw [hh1] at hp1; rw [hh2] at hp2
    have hpp : pat (rowOf r) (colOf r) = pat (rowOf r) v := by
      rw [hpat_pair (rowOf r) (colOf r) (hrow_u r) (hcol_v r) hr hr hp1 hp2, hp1]
      funext h; by_cases hh : h = hr <;> simp [Function.update, hh]
    exact ⟨hdot_eq_of_pat _ _ _ _ (hp1.trans hp2.symm), hdot_eq_of_pat _ _ _ _ hpp.symm⟩
  have h2_match : ∀ a1 ∈ S, ∀ a2 ∈ S, dot d a1 (φ a2) = dot d a2 (φ a1) := by
    intro a1 ha1 a2 ha2
    rcases Finset.mem_image.mp ha1 with ⟨r1, _, rfl⟩
    rcases Finset.mem_image.mp ha2 with ⟨r2, _, rfl⟩
    rw [hφ_at r1, hφ_at r2]
    rcases hgate_tap r1 with ⟨hr1, _, hhr1_u⟩
    rcases hgate_tap r2 with ⟨hr2, _, hhr2_u⟩
    rcases hpat_row (rowOf r1) (hrow_u r1) with ⟨h1, hp1, h1c⟩
    rcases hpat_col (colOf r1) (hcol_v r1) with ⟨h1', hp1', h1'c⟩
    rcases hpat_row (rowOf r2) (hrow_u r2) with ⟨h2, hp2, h2c⟩
    rcases hpat_col (colOf r2) (hcol_v r2) with ⟨h2', hp2', h2'c⟩
    have eq1 : h1 = hr1 := by
      rcases h1c with ⟨r', hr', ht⟩ | ⟨hn, _⟩
      · rw [hrow_inj hr'] at ht; exact hhr1_u _ ht
      · exact absurd rfl (hn r1)
    have eq1' : h1' = hr1 := by
      rcases h1'c with ⟨r', hr', ht⟩ | ⟨hn, _⟩
      · rw [hcol_inj hr'] at ht; exact hhr1_u _ ht
      · exact absurd rfl (hn r1)
    have eq2 : h2 = hr2 := by
      rcases h2c with ⟨r', hr', ht⟩ | ⟨hn, _⟩
      · rw [hrow_inj hr'] at ht; exact hhr2_u _ ht
      · exact absurd rfl (hn r2)
    have eq2' : h2' = hr2 := by
      rcases h2'c with ⟨r', hr', ht⟩ | ⟨hn, _⟩
      · rw [hcol_inj hr'] at ht; exact hhr2_u _ ht
      · exact absurd rfl (hn r2)
    rw [eq1] at hp1; rw [eq1'] at hp1'; rw [eq2] at hp2; rw [eq2'] at hp2'
    have hpp : pat (rowOf r1) (colOf r2) = pat (rowOf r2) (colOf r1) := by
      rw [hpat_pair _ _ (hrow_u r1) (hcol_v r2) hr1 hr2 hp1 hp2',
          hpat_pair _ _ (hrow_u r2) (hcol_v r1) hr2 hr1 hp2 hp1']
      funext h; by_cases c1 : h = hr1 <;> by_cases c2 : h = hr2 <;> simp [Function.update, c1, c2]
    exact hdot_eq_of_pat _ _ _ _ hpp
  -- Apply matching_forces_odd_alpha_beta!!
  rcases matching_forces_odd_alpha_beta hd hodd α β S hα_not_S (by rw [hS_card]; exact h2g) φ hβ_not hφ_inj h1_match h2_match with
    ⟨hα0, hβ0, hdot_αβ, hφ0⟩
  -- So `L (fun _ => false) = true`!
  have hL0 : L (fun _ => false) = true := by
    rw [← hpat_uv]; dsimp only [pat]; rw [heval u v, hdot_αβ]; rfl
  -- Now prove: EVERY tap `h` EXCEPT the unique tap containing row `label⁻¹ 0` and the unique tap containing col `label⁻¹ 0`
  -- is BINATE (`bothPin L h`)!
  let i0 : Fin N := label.symm 0
  let j0 : Fin N := label.symm 0
  have hi0_u : i0 ≠ u := fun h => hα0 (by dsimp [α]; rw [← h, label.apply_symm_apply])
  have hj0_v : j0 ≠ v := fun h => hβ0 (by dsimp [β]; rw [← h, label.apply_symm_apply])
  rcases hpat_row i0 hi0_u with ⟨hRow0, _, hRow0_c⟩
  rcases hpat_col j0 hj0_v with ⟨hCol0, _, hCol0_c⟩
  have hupd_ne : ∀ (a b : Fin k), a ≠ b →
      Function.update (Function.update (fun _ => false) a true) b false = Function.update (fun _ => false) a true :=
    fun a b hab => funext (fun x => by by_cases h1 : x = b <;> by_cases h2 : x = a <;> simp [Function.update, h1, h2, hab, hab.symm])
  have hupd_comm : ∀ (a b : Fin k),
      Function.update (Function.update (fun _ => false) a true) b true = Function.update (Function.update (fun _ => false) b true) a true :=
    fun a b => funext (fun x => by by_cases h1 : x = b <;> by_cases h2 : x = a <;> simp [Function.update, h1, h2])
  -- Helper: witness `bothPin L h` from `z0` (`false→true`) and `z1` (`true→false`)!
  have hbin_of : ∀ (h : Fin k),
      (∃ z : Fin k → Bool, L (Function.update z h false) = false ∧ L (Function.update z h true) = true) →
      (∃ z : Fin k → Bool, L (Function.update z h false) = true ∧ L (Function.update z h true) = false) →
      bothPin L h := by
    intro h hf ht val
    cases val
    · exact hf
    · exact ht
  -- Show every `h ≠ hRow0` and `h ≠ hCol0` satisfies `bothPin L h`!
  have hbin_other : ∀ h : Fin k, h ≠ hRow0 → h ≠ hCol0 → bothPin L h := by
    intro h hneR hneC
    rcases htap_cases h with ⟨r, hr⟩ | ⟨i, hiu, hnom, hi⟩ | ⟨j, hjv, hnom, hj⟩
    · -- Gate tap `r` (rowOf r ≠ i0, colOf r ≠ j0)!
      have ha_ne0 : label (rowOf r) ≠ 0 := by
        intro h0
        have hr_eq : rowOf r = i0 := label.injective (by rw [h0, label.apply_symm_apply])
        apply hneR
        rcases hgate_tap r with ⟨hg, hhg, hhg_u⟩
        have h1 : h = hg := hhg_u h hr
        rcases hRow0_c with ⟨r', hr', htap'⟩ | ⟨hn, _⟩
        · rw [hrow_inj (hr'.trans hr_eq.symm)] at htap'
          exact h1.trans (hhg_u hRow0 htap').symm
        · exact absurd hr_eq (hn r)
      have hb_ne0 : label (colOf r) ≠ 0 := by
        intro h0
        have hc_eq : colOf r = j0 := label.injective (by rw [h0, label.apply_symm_apply])
        apply hneC
        rcases hgate_tap r with ⟨hg, hhg, hhg_u⟩
        have h1 : h = hg := hhg_u h hr
        rcases hCol0_c with ⟨r', hr', htap'⟩ | ⟨hn, _⟩
        · rw [hcol_inj (hr'.trans hc_eq.symm)] at htap'
          exact h1.trans (hhg_u hCol0 htap').symm
        · exact absurd hc_eq (hn r)
      have hb_ne_β : label (colOf r) ≠ β := fun hEq => hcol_v r (label.injective hEq)
      -- Both `h` for `pat u (colOf r)` and `pat (rowOf r) v` equal `Function.update 0 h true`!
      have hpr : pat (rowOf r) v = Function.update (fun _ => false) h true := by
        rcases hpat_row (rowOf r) (hrow_u r) with ⟨h1, hp1, h1c⟩
        rcases hgate_tap r with ⟨hg, _, hhg_u⟩
        have heq1 : h1 = h := by
          rcases h1c with ⟨r', hr', ht⟩ | ⟨hn, _⟩
          · rw [hrow_inj hr'] at ht; exact (hhg_u h1 ht).trans (hhg_u h hr).symm
          · exact absurd rfl (hn r)
        rwa [heq1] at hp1
      have hpc : pat u (colOf r) = Function.update (fun _ => false) h true := by
        rcases hpat_col (colOf r) (hcol_v r) with ⟨h1, hp1, h1c⟩
        rcases hgate_tap r with ⟨hg, _, hhg_u⟩
        have heq1 : h1 = h := by
          rcases h1c with ⟨r', hr', ht⟩ | ⟨hn, _⟩
          · rw [hcol_inj hr'] at ht; exact (hhg_u h1 ht).trans (hhg_u h hr).symm
          · exact absurd rfl (hn r)
        rwa [heq1] at hp1
      refine hbin_of h ?_ ?_
      · -- Witness `false → true`: find `a1` with `dot a1 β = 0 ∧ dot a1 (label (colOf r)) = 1`!
        rcases exists_two_dot β (label (colOf r)) hβ0 hb_ne0 hb_ne_β.symm 0 1 with ⟨a1, ha1_β, ha1_b⟩
        let i1 := label.symm a1
        have hi1_u : i1 ≠ u := fun hEq => by
          have : a1 = α := by dsimp only [α]; rw [← hEq, label.apply_symm_apply]
          rw [this, hdot_αβ] at ha1_β; exact one_ne_zero ha1_β
        rcases hpat_row i1 hi1_u with ⟨h', hp', _⟩
        have hh'ne : h' ≠ h := by
          intro hEq; subst hEq
          have := hdot_eq_of_pat i1 v (rowOf r) (colOf r) (hp'.trans (by
            rw [hpat_pair _ _ (hrow_u r) (hcol_v r) h' h' hpr hpc]; funext x; by_cases hx : x = h' <;> simp [hx]))
          -- Wait: even simpler, if h' = h then pat i1 v = pat u (colOf r), so dot a1 β = dot α (label (colOf r))
          -- AND pat i1 (colOf r) = pat i1 v, so dot a1 (label (colOf r)) = dot a1 β, contradicting 1 ≠ 0!
          have hp_eq : pat i1 (colOf r) = pat i1 v := by
            rw [hpat_pair _ _ hi1_u (hcol_v r) h' h' hp' hpc, hp']
            funext x; by_cases hx : x = h' <;> simp [hx]
          have hd_eq := hdot_eq_of_pat i1 (colOf r) i1 v hp_eq
          rw [label.apply_symm_apply] at hd_eq
          rw [ha1_b, ha1_β] at hd_eq; exact one_ne_zero hd_eq
        refine ⟨Function.update (fun _ => false) h' true, ?_, ?_⟩
        · have hu0 : Function.update (Function.update (fun _ => false) h' true) h false = pat i1 v := by
            rw [hp']; exact hupd_ne h' h hh'ne
          rw [hu0]; dsimp only [pat]; rw [heval i1 v, label.apply_symm_apply, ha1_β]; rfl
        · have hu1 : Function.update (Function.update (fun _ => false) h' true) h true = pat i1 (colOf r) := by
            rw [hpat_pair i1 (colOf r) hi1_u (hcol_v r) h' h hp' hpc]
          rw [hu1]; dsimp only [pat]; rw [heval i1 (colOf r), label.apply_symm_apply, ha1_b]; rfl
      · -- Witness `true → false`:
        rcases zmod2_eq_zero_or_one (dot d (label (rowOf r)) β) with h0 | h1
        · -- `L(e_h) = 0`, `L(0) = 1`! Witness `z = 0`!
          refine ⟨fun _ => false, ?_, ?_⟩
          · have hu0 : Function.update (fun _ => false) h false = fun _ => false := by
              funext x; by_cases hx : x = h <;> simp [hx]
            rw [hu0]; exact hL0
          · rw [← hpr]; dsimp only [pat]; rw [heval (rowOf r) v, h0]; rfl
        · -- `L(e_h) = 1`: find `a2` with `dot a2 β = 1 ∧ dot a2 (label (colOf r)) = 0`!
          rcases exists_two_dot β (label (colOf r)) hβ0 hb_ne0 hb_ne_β.symm 1 0 with ⟨a2, ha2_β, ha2_b⟩
          let i2 := label.symm a2
          have hi2_u : i2 ≠ u := fun hEq => by
            have : a2 = α := by dsimp only [α]; rw [← hEq, label.apply_symm_apply]
            have hαb : dot d α (label (colOf r)) = 1 := by
              have h1r := (h1_match (label (rowOf r)) (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)).1
              rw [hφ_at r] at h1r; rw [← h1r, h1]
            rw [this, hαb] at ha2_b; exact one_ne_zero ha2_b
          rcases hpat_row i2 hi2_u with ⟨h', hp', _⟩
          have hh'ne : h' ≠ h := by
            intro hEq; subst hEq
            have hp_eq : pat i2 (colOf r) = pat i2 v := by
              rw [hpat_pair _ _ hi2_u (hcol_v r) h' h' hp' hpc, hp']
              funext x; by_cases hx : x = h' <;> simp [hx]
            have hd_eq := hdot_eq_of_pat i2 (colOf r) i2 v hp_eq
            rw [label.apply_symm_apply, ha2_b, ha2_β] at hd_eq; exact zero_ne_one hd_eq
          refine ⟨Function.update (fun _ => false) h' true, ?_, ?_⟩
          · have hu0 : Function.update (Function.update (fun _ => false) h' true) h false = pat i2 v := by
              rw [hp']; exact hupd_ne h' h hh'ne
            rw [hu0]; dsimp only [pat]; rw [heval i2 v, label.apply_symm_apply, ha2_β]; rfl
          · have hu1 : Function.update (Function.update (fun _ => false) h' true) h true = pat i2 (colOf r) := by
              rw [hpat_pair i2 (colOf r) hi2_u (hcol_v r) h' h hp' hpc]
            rw [hu1]; dsimp only [pat]; rw [heval i2 (colOf r), label.apply_symm_apply, ha2_b]; rfl
    · -- Unmatched row tap `i ≠ u, i ≠ i0`!
      have ha_ne0 : label i ≠ 0 := by
        intro h0
        have hi_eq : i = i0 := label.injective (by rw [h0, label.apply_symm_apply])
        apply hneR
        rcases hrow_tap i hiu hnom with ⟨hr, _, hhr_u⟩
        rcases hRow0_c with ⟨r', hr', _⟩ | ⟨_, htap'⟩
        · exact absurd (hr'.trans hi_eq.symm) (hnom r')
        · rw [← hi_eq] at htap'
          exact (hhr_u h hi).trans (hhr_u hRow0 htap').symm
      have ha_ne_α : label i ≠ α := fun hEq => hiu (label.injective hEq)
      have hpi : pat i v = Function.update (fun _ => false) h true := by
        rcases hpat_row i hiu with ⟨h1, hp1, h1c⟩
        rcases hrow_tap i hiu hnom with ⟨hr, _, hhr_u⟩
        have heq1 : h1 = h := by
          rcases h1c with ⟨r', hr', _⟩ | ⟨_, ht⟩
          · exact absurd hr' (hnom r')
          · exact (hhr_u h1 ht).trans (hhr_u h hi).symm
        rwa [heq1] at hp1
      refine hbin_of h ?_ ?_
      · rcases exists_two_dot α (label i) hα0 ha_ne0 ha_ne_α.symm 0 1 with ⟨b1, hb1_α, hb1_a⟩
        let j1 := label.symm b1
        have hj1_v : j1 ≠ v := fun hEq => by
          have : b1 = β := by dsimp only [β]; rw [← hEq, label.apply_symm_apply]
          rw [this, dot_comm, hdot_αβ] at hb1_α; exact one_ne_zero hb1_α
        rcases hpat_col j1 hj1_v with ⟨h', hp', h'c⟩
        have hh'ne : h' ≠ h := by
          intro hEq; subst hEq
          rcases h'c with ⟨r', _, ht⟩ | ⟨_, ht⟩ <;> rw [hi] at ht <;> omega
        refine ⟨Function.update (fun _ => false) h' true, ?_, ?_⟩
        · have hu0 : Function.update (Function.update (fun _ => false) h' true) h false = pat u j1 := by
            rw [hp']; exact hupd_ne h' h hh'ne
          rw [hu0]; dsimp only [pat]; rw [heval u j1, label.apply_symm_apply, dot_comm, hb1_α]; rfl
        · have hu1 : Function.update (Function.update (fun _ => false) h' true) h true = pat i j1 := by
            rw [hpat_pair i j1 hiu hj1_v h h' hpi hp']; exact hupd_comm h' h
          rw [hu1]; dsimp only [pat]; rw [heval i j1, label.apply_symm_apply, dot_comm, hb1_a]; rfl
      · rcases zmod2_eq_zero_or_one (dot d (label i) β) with h0 | h1
        · refine ⟨fun _ => false, ?_, ?_⟩
          · have hu0 : Function.update (fun _ => false) h false = fun _ => false := by
              funext x; by_cases hx : x = h <;> simp [hx]
            rw [hu0]; exact hL0
          · rw [← hpi]; dsimp only [pat]; rw [heval i v, h0]; rfl
        · rcases exists_two_dot α (label i) hα0 ha_ne0 ha_ne_α.symm 1 0 with ⟨b2, hb2_α, hb2_a⟩
          let j2 := label.symm b2
          have hj2_v : j2 ≠ v := fun hEq => by
            have : b2 = β := by dsimp only [β]; rw [← hEq, label.apply_symm_apply]
            rw [this, dot_comm, h1] at hb2_a; exact one_ne_zero hb2_a
          rcases hpat_col j2 hj2_v with ⟨h', hp', h'c⟩
          have hh'ne : h' ≠ h := by
            intro hEq; subst hEq
            rcases h'c with ⟨r', _, ht⟩ | ⟨_, ht⟩ <;> rw [hi] at ht <;> omega
          refine ⟨Function.update (fun _ => false) h' true, ?_, ?_⟩
          · have hu0 : Function.update (Function.update (fun _ => false) h' true) h false = pat u j2 := by
              rw [hp']; exact hupd_ne h' h hh'ne
            rw [hu0]; dsimp only [pat]; rw [heval u j2, label.apply_symm_apply, dot_comm, hb2_α]; rfl
          · have hu1 : Function.update (Function.update (fun _ => false) h' true) h true = pat i j2 := by
              rw [hpat_pair i j2 hiu hj2_v h h' hpi hp']; exact hupd_comm h' h
            rw [hu1]; dsimp only [pat]; rw [heval i j2, label.apply_symm_apply, dot_comm, hb2_a]; rfl
    · -- Unmatched col tap `j ≠ v, j ≠ j0`!
      have hb_ne0 : label j ≠ 0 := by
        intro h0
        have hj_eq : j = j0 := label.injective (by rw [h0, label.apply_symm_apply])
        apply hneC
        rcases hcol_tap j hjv hnom with ⟨hc, _, hhc_u⟩
        rcases hCol0_c with ⟨r', hr', _⟩ | ⟨_, htap'⟩
        · exact absurd (hr'.trans hj_eq.symm) (hnom r')
        · rw [← hj_eq] at htap'
          exact (hhc_u h hj).trans (hhc_u hCol0 htap').symm
      have hb_ne_β : label j ≠ β := fun hEq => hjv (label.injective hEq)
      have hpj : pat u j = Function.update (fun _ => false) h true := by
        rcases hpat_col j hjv with ⟨h1, hp1, h1c⟩
        rcases hcol_tap j hjv hnom with ⟨hc, _, hhc_u⟩
        have heq1 : h1 = h := by
          rcases h1c with ⟨r', hr', _⟩ | ⟨_, ht⟩
          · exact absurd hr' (hnom r')
          · exact (hhc_u h1 ht).trans (hhc_u h hj).symm
        rwa [heq1] at hp1
      refine hbin_of h ?_ ?_
      · rcases exists_two_dot β (label j) hβ0 hb_ne0 hb_ne_β.symm 0 1 with ⟨a1, ha1_β, ha1_b⟩
        let i1 := label.symm a1
        have hi1_u : i1 ≠ u := fun hEq => by
          have : a1 = α := by dsimp only [α]; rw [← hEq, label.apply_symm_apply]
          rw [this, hdot_αβ] at ha1_β; exact one_ne_zero ha1_β
        rcases hpat_row i1 hi1_u with ⟨h', hp', h'c⟩
        have hh'ne : h' ≠ h := by
          intro hEq; subst hEq
          rcases h'c with ⟨r', _, ht⟩ | ⟨_, ht⟩ <;> rw [hj] at ht <;> omega
        refine ⟨Function.update (fun _ => false) h' true, ?_, ?_⟩
        · have hu0 : Function.update (Function.update (fun _ => false) h' true) h false = pat i1 v := by
            rw [hp']; exact hupd_ne h' h hh'ne
          rw [hu0]; dsimp only [pat]; rw [heval i1 v, label.apply_symm_apply, ha1_β]; rfl
        · have hu1 : Function.update (Function.update (fun _ => false) h' true) h true = pat i1 j := by
            rw [hpat_pair i1 j hi1_u hjv h' h hp' hpj]
          rw [hu1]; dsimp only [pat]; rw [heval i1 j, label.apply_symm_apply, ha1_b]; rfl
      · rcases zmod2_eq_zero_or_one (dot d α (label j)) with h0 | h1
        · refine ⟨fun _ => false, ?_, ?_⟩
          · have hu0 : Function.update (fun _ => false) h false = fun _ => false := by
              funext x; by_cases hx : x = h <;> simp [hx]
            rw [hu0]; exact hL0
          · rw [← hpj]; dsimp only [pat]; rw [heval u j, h0]; rfl
        · rcases exists_two_dot β (label j) hβ0 hb_ne0 hb_ne_β.symm 1 0 with ⟨a2, ha2_β, ha2_b⟩
          let i2 := label.symm a2
          have hi2_u : i2 ≠ u := fun hEq => by
            have : a2 = α := by dsimp only [α]; rw [← hEq, label.apply_symm_apply]
            rw [this, h1] at ha2_b; exact one_ne_zero ha2_b
          rcases hpat_row i2 hi2_u with ⟨h', hp', h'c⟩
          have hh'ne : h' ≠ h := by
            intro hEq; subst hEq
            rcases h'c with ⟨r', _, ht⟩ | ⟨_, ht⟩ <;> rw [hj] at ht <;> omega
          refine ⟨Function.update (fun _ => false) h' true, ?_, ?_⟩
          · have hu0 : Function.update (Function.update (fun _ => false) h' true) h false = pat i2 v := by
              rw [hp']; exact hupd_ne h' h hh'ne
            rw [hu0]; dsimp only [pat]; rw [heval i2 v, label.apply_symm_apply, ha2_β]; rfl
          · have hu1 : Function.update (Function.update (fun _ => false) h' true) h true = pat i2 j := by
              rw [hpat_pair i2 j hi2_u hjv h' h hp' hpj]
            rw [hu1]; dsimp only [pat]; rw [heval i2 j, label.apply_symm_apply, ha2_b]; rfl
  -- Count the complement of `{hRow0, hCol0}`!
  let binSet : Finset (Fin k) := @Finset.filter (Fin k) (bothPin L) (Classical.decPred _) Finset.univ
  have hsub : Finset.univ \ ({hRow0, hCol0} : Finset (Fin k)) ⊆ binSet := by
    intro h hh
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hh
    dsimp only [binSet]
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hbin_other h hh.1 hh.2⟩
  have hle_card := Finset.card_le_card hsub
  have hsdiff : (Finset.univ \ ({hRow0, hCol0} : Finset (Fin k))).card = k - ({hRow0, hCol0} : Finset (Fin k)).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [hsdiff] at hle_card
  split_ifs with hg1
  · -- When `g + 1 = N`, `0 ∈ S` so `φ 0 = 0`, hence `hRow0 = hCol0`!!
    have hS_full : S = Finset.univ.erase α := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro a ha; exact Finset.mem_erase.mpr ⟨fun h => hα_not_S (h ▸ ha), Finset.mem_univ _⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ α), Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, ZMod.card, hS_card]; omega
    have h0S : (0 : Fin d → ZMod 2) ∈ S := by
      rw [hS_full]; exact Finset.mem_erase.mpr ⟨hα0.symm, Finset.mem_univ _⟩
    have hφ0_eq : φ 0 = 0 := hφ0 h0S
    rcases Finset.mem_image.mp h0S with ⟨r0, _, hr0_eq⟩
    have hr0_row : rowOf r0 = i0 := label.injective (by rw [hr0_eq, label.apply_symm_apply])
    have hr0_col : colOf r0 = j0 := by
      have h1 := hφ_at r0; rw [hr0_eq, hφ0_eq] at h1
      exact label.injective (by dsimp only [j0]; rw [h1, label.apply_symm_apply])
    rcases hgate_tap r0 with ⟨hg0, _, hhg0_u⟩
    have hEqR : hRow0 = hg0 := by
      rcases hRow0_c with ⟨r', hr', ht⟩ | ⟨hn, _⟩
      · rw [hrow_inj (hr'.trans hr0_row.symm)] at ht; exact hhg0_u hRow0 ht
      · exact absurd hr0_row (hn r0)
    have hEqC : hCol0 = hg0 := by
      rcases hCol0_c with ⟨r', hr', ht⟩ | ⟨hn, _⟩
      · rw [hcol_inj (hr'.trans hr0_col.symm)] at ht; exact hhg0_u hCol0 ht
      · exact absurd hr0_col (hn r0)
    have hsame : hRow0 = hCol0 := hEqR.trans hEqC.symm
    have hpair_card : ({hRow0, hCol0} : Finset (Fin k)).card = 1 := by rw [hsame]; simp
    rw [hpair_card] at hle_card; dsimp only [binSet] at hle_card; omega
  · have hpair_le : ({hRow0, hCol0} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
    dsimp only [binSet] at hle_card; omega

-- =========================================================================
-- SECTION 5: Upper bound constructions (ALL cases!)
-- =========================================================================

-- Generic encoder builder from a matching `rowOf, colOf : Fin g → Fin N` avoiding `u, v`!
private lemma build_matching_encoder {d : Nat} (label : Fin (2 ^ d) ≃ (Fin d → ZMod 2))
    (g k : Nat) (hgN : g < 2 ^ d) (hgk : g + k + 2 = 2 * 2 ^ d)
    (u v : Fin (2 ^ d)) (rowOf colOf : Fin g → Fin (2 ^ d))
    (hrow_inj : Function.Injective rowOf) (hcol_inj : Function.Injective colOf)
    (hrow_u : ∀ r, rowOf r ≠ u) (hcol_v : ∀ r, colOf r ≠ v)
    (h1 : ∀ r : Fin g, dot d (label (rowOf r)) (label v) = dot d (label u) (label (colOf r)) ∧
                       dot d (label (rowOf r)) (label v) = dot d (label (rowOf r)) (label (colOf r)))
    (h2 : ∀ r1 r2 : Fin g, dot d (label (rowOf r1)) (label (colOf r2)) =
                           dot d (label (rowOf r2)) (label (colOf r1))) :
    ∃ (C : Circuit) (tap : Fin k → Nat),
      C.size = g ∧ Monotone2 C ∧ ReadsBack (2 ^ d + 2 ^ d) C ∧ (∀ h, tap h < 2 ^ d + 2 ^ d + C.size) ∧
      Function.Injective tap ∧
      (∀ i1 j1 i2 j2 : Fin (2 ^ d),
        (fun h => (C.wires (oneEach i1 j1)).getD (tap h) false) =
        (fun h => (C.wires (oneEach i2 j2)).getD (tap h) false) →
        dot d (label i1) (label j1) = dot d (label i2) (label j2)) ∧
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
      dot d (label i1) (label j1) = dot d (label i2) (label j2) := by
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
  refine ⟨C, tap, hCsz, hM, hB, htap_lt, fun h1 h2 h => eqv.injective (Subtype.ext h), hcons, ?_, ?_, ?_, ?_, hgate_ev⟩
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
  · intro h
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

-- Upper bound Case 1: Even d ∨ 2*g < N -> 0 binate pins (MONOTONE lookup L)!
private lemma upper_bound_zero {d : Nat} (hd : 2 ≤ d)
    (label : Fin (2 ^ d) ≃ (Fin d → ZMod 2)) (g k : Nat)
    (hgN : g < 2 ^ d) (hgk : g + k + 2 = 2 * 2 ^ d) (hcase : Even d ∨ 2 * g < 2 ^ d) :
    ∃ (C : Circuit) (tap : Fin k → Nat) (L : (Fin k → Bool) → Bool),
      C.size ≤ g ∧ Monotone2 C ∧ ReadsBack (2 ^ d + 2 ^ d) C ∧ (∀ h, tap h < 2 ^ d + 2 ^ d + C.size) ∧
      (@Finset.filter (Fin k) (bothPin L) (Classical.decPred _) Finset.univ).card = 0 ∧
      ∀ i j : Fin (2 ^ d),
        L (fun h => (C.wires (oneEach i j)).getD (tap h) false) = decide (dot d (label i) (label j) = 1) := by
  classical
  let N := 2 ^ d
  -- Build a subset S ⊆ V \ {0} of size `g` and an alternating symmetric involution `A` on `S`!
  have hex_match : ∃ (S : Finset (Fin d → ZMod 2)) (A : (Fin d → ZMod 2) → (Fin d → ZMod 2)),
      S.card = g ∧ (0 : Fin d → ZMod 2) ∉ S ∧
      (∀ x ∈ S, A x ≠ 0) ∧ Set.InjOn A (S : Set (Fin d → ZMod 2)) ∧
      (∀ x ∈ S, dot d x (A x) = 0) ∧ (∀ x ∈ S, ∀ y ∈ S, dot d x (A y) = dot d y (A x)) := by
    by_cases hev : Even d
    · -- Even d: swap pairs `(2t, 2t+1)` across all `d` coordinates!
      rcases hev with ⟨m, hm⟩
      let swapIdx : Fin d → Fin d := fun j =>
        if h : j.val % 2 = 0 then ⟨j.val + 1, by omega⟩ else ⟨j.val - 1, by omega⟩
      have hswap_inv : ∀ j : Fin d, swapIdx (swapIdx j) = j := by
        intro j; dsimp only [swapIdx]
        by_cases h1 : j.val % 2 = 0
        · rw [dif_pos h1, dif_neg (by dsimp only; omega)]; ext; dsimp only; omega
        · rw [dif_neg h1, dif_pos (by dsimp only; omega)]; ext; dsimp only; omega
      have hswap_ne : ∀ j : Fin d, swapIdx j ≠ j := by
        intro j h; dsimp only [swapIdx] at h; split_ifs at h with h1
        · have := congrArg Fin.val h; simp at this
        · have := congrArg Fin.val h; simp at this; omega
      let A : (Fin d → ZMod 2) → (Fin d → ZMod 2) := fun x j => x (swapIdx j)
      have hA_inv : ∀ x, A (A x) = x := fun x => by funext j; dsimp [A]; rw [hswap_inv]
      have hA_0 : ∀ x, A x = 0 → x = 0 := fun x h => by rw [← hA_inv x, h]; rfl
      have hA_sym : ∀ x y, dot d x (A y) = dot d y (A x) := by
        intro x y; dsimp only [dot, A]
        refine Finset.sum_bij (fun j _ => swapIdx j) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => by have := congrArg swapIdx h; simpa [hswap_inv] using this)
          (fun b _ => ⟨swapIdx b, Finset.mem_univ _, hswap_inv b⟩)
          (fun j _ => by rw [hswap_inv, mul_comm])
      have hA_alt : ∀ x, dot d x (A x) = 0 := by
        intro x; dsimp only [dot, A]
        -- Pair up `2t` and `2t+1`: `x(2t)*x(2t+1) + x(2t+1)*x(2t) = 0`!
        let evens : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => j.val % 2 = 0)
        let odds : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => j.val % 2 ≠ 0)
        have hdisj : Disjoint evens odds := by
          rw [Finset.disjoint_left]; intro j h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hunion : evens ∪ odds = Finset.univ := by ext j; simp only [evens, odds, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact em _
        rw [← hunion, Finset.sum_union hdisj]
        have hodd_sum : ∑ j ∈ odds, x j * x (swapIdx j) = ∑ j ∈ evens, x j * x (swapIdx j) := by
          refine Finset.sum_bij (fun j _ => swapIdx j) ?_ ?_ ?_ ?_
          · intro j hj; simp only [evens, odds, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            dsimp only [swapIdx]; rw [dif_neg hj]; simp; omega
          · intro a _ b _ h; have := congrArg swapIdx h; simpa [hswap_inv] using this
          · intro b hb; simp only [evens, odds, Finset.mem_filter, Finset.mem_univ, true_and] at hb
            refine ⟨swapIdx b, ?_, hswap_inv b⟩
            simp only [odds, Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp only [swapIdx]; rw [dif_pos hb]; simp; omega
          · intro j _; rw [hswap_inv, mul_comm]
        rw [hodd_sum, zmod2_add_self]
      have hcard_nz : (Finset.univ.erase (0 : Fin d → ZMod 2)).card = N - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, ZMod.card]
      rcases Finset.exists_subset_card_eq (s := Finset.univ.erase (0 : Fin d → ZMod 2)) (by omega : g ≤ _) with ⟨S, hS_sub, hS_card⟩
      refine ⟨S, A, hS_card, fun h0 => (Finset.mem_erase.mp (hS_sub h0)).1 rfl,
              fun x hx hAx => (Finset.mem_erase.mp (hS_sub hx)).1 (hA_0 x hAx),
              fun x _ y _ h => by have := congrArg A h; simpa [hA_inv] using this,
              fun x _ => hA_alt x, fun x _ y _ => hA_sym x y⟩
    · -- Odd d AND 2*g < 2^d (so d >= 3 is odd, d - 1 is even, and g <= 2^(d-1) - 1)!
      have h2g : 2 * g < 2 ^ d := hcase.resolve_left hev
      have hd_odd : d % 2 = 1 := by
        by_contra h; apply hev; exact ⟨d / 2, by omega⟩
      have hd3 : 3 ≤ d := by omega
      -- Swap pairs `(1,2), (3,4), ..., (d-2, d-1)` on `{x | x 0 = 0} \ {0}`!
      let swapIdx : Fin d → Fin d := fun j =>
        if h0 : j.val = 0 then j
        else if h1 : j.val % 2 = 1 then ⟨j.val + 1, by omega⟩
        else ⟨j.val - 1, by omega⟩
      have hswap_inv : ∀ j : Fin d, swapIdx (swapIdx j) = j := by
        intro j; dsimp only [swapIdx]
        by_cases h0 : j.val = 0
        · rw [dif_pos h0, dif_pos h0]
        · rw [dif_neg h0]
          by_cases h1 : j.val % 2 = 1
          · rw [dif_pos h1, dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega)]
            ext; dsimp only; omega
          · rw [dif_neg h1, dif_neg (by dsimp only; omega), dif_pos (by dsimp only; omega)]
            ext; dsimp only; omega
      let A : (Fin d → ZMod 2) → (Fin d → ZMod 2) := fun x j => x (swapIdx j)
      have hA_inv : ∀ x, A (A x) = x := fun x => by funext j; dsimp [A]; rw [hswap_inv]
      have hA_0 : ∀ x, A x = 0 → x = 0 := fun x h => by rw [← hA_inv x, h]; rfl
      have hA_sym : ∀ x y, dot d x (A y) = dot d y (A x) := by
        intro x y; dsimp only [dot, A]
        refine Finset.sum_bij (fun j _ => swapIdx j) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => by have := congrArg swapIdx h; simpa [hswap_inv] using this)
          (fun b _ => ⟨swapIdx b, Finset.mem_univ _, hswap_inv b⟩)
          (fun j _ => by rw [hswap_inv, mul_comm])
      have hA_alt : ∀ x : Fin d → ZMod 2, x ⟨0, by omega⟩ = 0 → dot d x (A x) = 0 := by
        intro x hx0; dsimp only [dot, A]
        let s0 : Finset (Fin d) := {⟨0, by omega⟩}
        let s1 : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => j.val ≠ 0 ∧ j.val % 2 = 1)
        let s2 : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => j.val ≠ 0 ∧ j.val % 2 ≠ 1)
        have hd12 : Disjoint s1 s2 := by
          rw [Finset.disjoint_left]; intro j h1 h2; exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
        have hd012 : Disjoint s0 (s1 ∪ s2) := by
          rw [Finset.disjoint_left]; intro j h0 h12
          rw [Finset.mem_singleton] at h0; subst h0
          rcases Finset.mem_union.mp h12 with h1 | h2
          · exact (Finset.mem_filter.mp h1).2.1 rfl
          · exact (Finset.mem_filter.mp h2).2.1 rfl
        have hun : s0 ∪ (s1 ∪ s2) = Finset.univ := by
          ext j; simp only [s0, s1, s2, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          by_cases h : j.val = 0
          · left; exact Fin.ext h
          · right
            by_cases h1 : j.val % 2 = 1
            · left; exact ⟨h, h1⟩
            · right; exact ⟨h, h1⟩
        rw [← hun, Finset.sum_union hd012, Finset.sum_union hd12]
        have hs0 : ∑ j ∈ s0, x j * x (swapIdx j) = 0 := by simp [s0, hx0]
        have hs2 : ∑ j ∈ s2, x j * x (swapIdx j) = ∑ j ∈ s1, x j * x (swapIdx j) := by
          refine Finset.sum_bij (fun j _ => swapIdx j) ?_ ?_ ?_ ?_
          · intro j hj; simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            dsimp only [swapIdx]; rw [dif_neg hj.1, dif_neg hj.2]; simp; omega
          · intro a _ b _ h; have := congrArg swapIdx h; simpa [hswap_inv] using this
          · intro b hb; simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and] at hb
            refine ⟨swapIdx b, ?_, hswap_inv b⟩
            simp only [s2, Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp only [swapIdx]; rw [dif_neg hb.1, dif_pos hb.2]; simp; omega
          · intro j _; rw [hswap_inv, mul_comm]
        rw [hs0, zero_add, hs2, zmod2_add_self]
      -- Hyperplane H = {x | x 0 = 0} has card 2^(d-1)!
      let e0 : Fin d → ZMod 2 := fun j => if j.val = 0 then 1 else 0
      have he0_ne : e0 ≠ 0 := fun h => by have := congrFun h ⟨0, by omega⟩; simp [e0] at this
      have hdot_e0 : ∀ x : Fin d → ZMod 2, dot d x e0 = x ⟨0, by omega⟩ := fun x => by
        dsimp only [dot, e0]
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro b _ hb; have : b.val ≠ 0 := fun h => hb (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      let H := Finset.univ.filter (fun x : Fin d → ZMod 2 => x ⟨0, by omega⟩ = 0)
      have hH_card : 2 * H.card = 2 ^ d := by
        have hEq : H = Finset.univ.filter (fun x : Fin d → ZMod 2 => dot d x e0 = 0) := by
          ext x; simp [H, hdot_e0]
        rw [hEq]; exact card_hyperplane e0 he0_ne
      have h0H : (0 : Fin d → ZMod 2) ∈ H := by simp [H]
      have hHnz_card : (H.erase 0).card = H.card - 1 := Finset.card_erase_of_mem h0H
      rcases Finset.exists_subset_card_eq (s := H.erase 0) (by omega : g ≤ (H.erase 0).card) with ⟨S, hS_sub, hS_card⟩
      refine ⟨S, A, hS_card, fun h0 => (Finset.mem_erase.mp (hS_sub h0)).1 rfl,
              fun x hx hAx => (Finset.mem_erase.mp (hS_sub hx)).1 (hA_0 x hAx),
              fun x _ y _ h => by have := congrArg A h; simpa [hA_inv] using this,
              fun x hx => hA_alt x (Finset.mem_filter.mp (Finset.mem_erase.mp (hS_sub hx)).2).2,
              fun x _ y _ => hA_sym x y⟩
  rcases hex_match with ⟨S, A, hS_card, h0S, hA_nz, hA_inj, hA_alt, hA_sym⟩
  let u : Fin N := label.symm 0
  let v : Fin N := label.symm 0
  let eqvS : Fin g ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hS_card)).symm
  let rowOf : Fin g → Fin N := fun r => label.symm (eqvS r).1
  let colOf : Fin g → Fin N := fun r => label.symm (A (eqvS r).1)
  have hrow_inj : Function.Injective rowOf := fun r1 r2 h =>
    eqvS.injective (Subtype.ext (label.symm.injective h))
  have hcol_inj : Function.Injective colOf := fun r1 r2 h =>
    eqvS.injective (Subtype.ext (hA_inj (eqvS r1).2 (eqvS r2).2 (label.symm.injective h)))
  have hrow_u : ∀ r, rowOf r ≠ u := fun r h => h0S (by have := label.symm.injective h; rw [← this]; exact (eqvS r).2)
  have hcol_v : ∀ r, colOf r ≠ v := fun r h => hA_nz (eqvS r).1 (eqvS r).2 (label.symm.injective h)
  have h1 : ∀ r : Fin g, dot d (label (rowOf r)) (label v) = dot d (label u) (label (colOf r)) ∧
      dot d (label (rowOf r)) (label v) = dot d (label (rowOf r)) (label (colOf r)) := by
    intro r
    dsimp only [rowOf, colOf, u, v]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, dot_zero_right, dot_zero_left]
    exact ⟨rfl, (hA_alt (eqvS r).1 (eqvS r).2).symm⟩
  have h2 : ∀ r1 r2 : Fin g, dot d (label (rowOf r1)) (label (colOf r2)) =
      dot d (label (rowOf r2)) (label (colOf r1)) := by
    intro r1 r2; simp only [rowOf, colOf, label.apply_symm_apply]
    exact hA_sym (eqvS r1).1 (eqvS r1).2 (eqvS r2).1 (eqvS r2).2
  rcases build_matching_encoder label g k hgN hgk u v rowOf colOf hrow_inj hcol_inj hrow_u hcol_v h1 h2 with
    ⟨C, tap, hCsz, hM, hB, htap_lt, htap_inj, hcons, hgate_tap, hrow_tap, hcol_tap, htap_cases, hgate_ev⟩
  -- Define MONOTONE lookup `L z := ∃ i j, dot (label i) (label j) = 1 ∧ pat i j ≤ z`!
  let pat : Fin N → Fin N → (Fin k → Bool) := fun i j h => (C.wires (oneEach i j)).getD (tap h) false
  let L : (Fin k → Bool) → Bool := fun z =>
    decide (∃ i j : Fin N, dot d (label i) (label j) = 1 ∧ ∀ h : Fin k, pat i j h = true → z h = true)
  -- Helper: classify taps that evaluate to `true` on `(i, j)`!
  have htrig_row : ∀ i : Fin N, i ≠ u → ∃ hR : Fin k,
      (∀ j : Fin N, pat i j hR = true) ∧
      (∀ (j : Fin N) (h : Fin k), pat i j h = true → h = hR ∨
        (∃ r : Fin g, colOf r = j ∧ tap h = 2 ^ d + 2 ^ d + r.val) ∨
        (j ≠ v ∧ (∀ r, colOf r ≠ j) ∧ tap h = 2 ^ d + j.val)) := by
    intro i hiu
    by_cases hex : ∃ r : Fin g, rowOf r = i
    · rcases hex with ⟨r0, hr0⟩
      rcases hgate_tap r0 with ⟨hR, hhR⟩
      refine ⟨hR, fun j => ?_, fun j h hph => ?_⟩
      · dsimp only [pat]; rw [hhR, hgate_ev r0 i j, hr0]; simp
      · dsimp only [pat] at hph
        rcases htap_cases h with ⟨r, hr⟩ | ⟨i', hi'u, hnom, hi'⟩ | ⟨j', hj'v, hnom, hj'⟩
        · rw [hr, hgate_ev r i j] at hph
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hph
          rcases hph with hri | hcj
          · left; exact htap_inj (by rw [hr, hhR, hrow_inj (hri.symm.trans hr0.symm)])
          · right; left; exact ⟨r, hcj.symm, hr⟩
        · rw [hi', wires_input_getD C _ i'.val (by rw [oneEach_length]; omega), oneEach_getD_left] at hph
          have heq := of_decide_eq_true hph
          exact absurd (hr0.trans heq.symm) (hnom r0)
        · rw [hj', wires_input_getD C _ (N + j'.val) (by rw [oneEach_length]; omega), oneEach_getD_right] at hph
          have heq := of_decide_eq_true hph
          subst heq; right; right; exact ⟨hj'v, hnom, hj'⟩
    · push Not at hex
      rcases hrow_tap i hiu hex with ⟨hR, hhR⟩
      refine ⟨hR, fun j => ?_, fun j h hph => ?_⟩
      · dsimp only [pat]; rw [hhR, wires_input_getD C _ i.val (by rw [oneEach_length]; omega), oneEach_getD_left]; simp
      · dsimp only [pat] at hph
        rcases htap_cases h with ⟨r, hr⟩ | ⟨i', hi'u, hnom, hi'⟩ | ⟨j', hj'v, hnom, hj'⟩
        · rw [hr, hgate_ev r i j] at hph
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hph
          rcases hph with hri | hcj
          · exact absurd hri.symm (hex r)
          · right; left; exact ⟨r, hcj.symm, hr⟩
        · rw [hi', wires_input_getD C _ i'.val (by rw [oneEach_length]; omega), oneEach_getD_left] at hph
          have heq := of_decide_eq_true hph
          left; exact htap_inj (by rw [hi', hhR, heq])
        · rw [hj', wires_input_getD C _ (N + j'.val) (by rw [oneEach_length]; omega), oneEach_getD_right] at hph
          have heq := of_decide_eq_true hph
          subst heq; right; right; exact ⟨hj'v, hnom, hj'⟩
  have htrig_col : ∀ j : Fin N, j ≠ v → ∃ hC : Fin k,
      (∀ i : Fin N, pat i j hC = true) ∧
      (∀ (i : Fin N) (h : Fin k), pat i j h = true → h = hC ∨
        (∃ r : Fin g, rowOf r = i ∧ tap h = 2 ^ d + 2 ^ d + r.val) ∨
        (i ≠ u ∧ (∀ r, rowOf r ≠ i) ∧ tap h = i.val)) := by
    intro j hjv
    by_cases hex : ∃ r : Fin g, colOf r = j
    · rcases hex with ⟨r0, hr0⟩
      rcases hgate_tap r0 with ⟨hC, hhC⟩
      refine ⟨hC, fun i => ?_, fun i h hph => ?_⟩
      · dsimp only [pat]; rw [hhC, hgate_ev r0 i j, hr0]; simp
      · dsimp only [pat] at hph
        rcases htap_cases h with ⟨r, hr⟩ | ⟨i', hi'u, hnom, hi'⟩ | ⟨j', hj'v, hnom, hj'⟩
        · rw [hr, hgate_ev r i j] at hph
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hph
          rcases hph with hri | hcj
          · right; left; exact ⟨r, hri.symm, hr⟩
          · left; exact htap_inj (by rw [hr, hhC, hcol_inj (hcj.symm.trans hr0.symm)])
        · rw [hi', wires_input_getD C _ i'.val (by rw [oneEach_length]; omega), oneEach_getD_left] at hph
          have heq := of_decide_eq_true hph
          subst heq; right; right; exact ⟨hi'u, hnom, hi'⟩
        · rw [hj', wires_input_getD C _ (N + j'.val) (by rw [oneEach_length]; omega), oneEach_getD_right] at hph
          have heq := of_decide_eq_true hph
          exact absurd (hr0.trans heq.symm) (hnom r0)
    · push Not at hex
      rcases hcol_tap j hjv hex with ⟨hC, hhC⟩
      refine ⟨hC, fun i => ?_, fun i h hph => ?_⟩
      · dsimp only [pat]; rw [hhC, wires_input_getD C _ (N + j.val) (by rw [oneEach_length]; omega), oneEach_getD_right]; simp
      · dsimp only [pat] at hph
        rcases htap_cases h with ⟨r, hr⟩ | ⟨i', hi'u, hnom, hi'⟩ | ⟨j', hj'v, hnom, hj'⟩
        · rw [hr, hgate_ev r i j] at hph
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hph
          rcases hph with hri | hcj
          · right; left; exact ⟨r, hri.symm, hr⟩
          · exact absurd hcj.symm (hex r)
        · rw [hi', wires_input_getD C _ i'.val (by rw [oneEach_length]; omega), oneEach_getD_left] at hph
          have heq := of_decide_eq_true hph
          subst heq; right; right; exact ⟨hi'u, hnom, hi'⟩
        · rw [hj', wires_input_getD C _ (N + j'.val) (by rw [oneEach_length]; omega), oneEach_getD_right] at hph
          have heq := of_decide_eq_true hph
          left; exact htap_inj (by rw [hj', hhC, heq])
  -- Even cleaner! Prove directly: `∀ i j h, pat i j h = true → h ∈ {hR} ∪ {hC}` without the nested case!
  have hpat_two_exact : ∀ i1 j1 i2 j2 : Fin N,
      dot d (label i1) (label j1) = 1 →
      (∀ h : Fin k, pat i1 j1 h = true → pat i2 j2 h = true) →
      pat i1 j1 = pat i2 j2 := by
    intro i1 j1 i2 j2 hd1 hsub
    have hi1_u : i1 ≠ u := fun h => by subst h; dsimp [u] at hd1; rw [label.apply_symm_apply, dot_zero_left] at hd1; exact zero_ne_one hd1
    have hj1_v : j1 ≠ v := fun h => by subst h; dsimp [v] at hd1; rw [label.apply_symm_apply, dot_zero_right] at hd1; exact zero_ne_one hd1
    rcases htrig_row i1 hi1_u with ⟨hR1, hR1_t, _⟩
    rcases htrig_col j1 hj1_v with ⟨hC1, hC1_t, _⟩
    have hR1_ne_C1 : hR1 ≠ hC1 := by
      intro hEq
      have h1t : pat i1 v hR1 = true := hR1_t v
      have h2t : pat u j1 hR1 = true := hEq ▸ hC1_t u
      dsimp only [pat] at h1t h2t
      rcases htap_cases hR1 with ⟨r, hr⟩ | ⟨i', hi'u, _, hi'⟩ | ⟨j', hj'v, _, hj'⟩
      · rw [hr, hgate_ev r i1 v] at h1t; rw [hr, hgate_ev r u j1] at h2t
        simp [(hcol_v r).symm, (hrow_u r).symm] at h1t h2t
        have hdot0 := (h1 r).2
        rw [← h1t, ← h2t] at hdot0
        dsimp only [v] at hdot0; rw [label.apply_symm_apply, dot_zero_right] at hdot0
        rw [← hdot0] at hd1; exact zero_ne_one hd1
      · rw [hi', wires_input_getD C _ i'.val (by rw [oneEach_length]; omega), oneEach_getD_left] at h2t
        simp [hi'u] at h2t
      · rw [hj', wires_input_getD C _ (N + j'.val) (by rw [oneEach_length]; omega), oneEach_getD_right] at h1t
        simp [hj'v] at h1t
    -- Now `pat i2 j2 hR1 = true` and `pat i2 j2 hC1 = true`!
    have h2R1 : pat i2 j2 hR1 = true := hsub hR1 (hR1_t j1)
    have h2C1 : pat i2 j2 hC1 = true := hsub hC1 (hC1_t i1)
    -- Show `∀ h, pat i2 j2 h = true → h = hR1 ∨ h = hC1`!
    -- Indeed, EVERY `h` with `pat i2 j2 h = true` has EITHER `pat i2 v h = true` (at most 1 such `h`!)
    -- OR `pat u j2 h = true` (at most 1 such `h`!)!
    have hsplit_2 : ∀ h : Fin k, pat i2 j2 h = true → pat i2 v h = true ∨ pat u j2 h = true := by
      intro h hph; dsimp only [pat] at hph ⊢
      rcases htap_cases h with ⟨r, hr⟩ | ⟨i', _, _, hi'⟩ | ⟨j', _, _, hj'⟩
      · rw [hr, hgate_ev r i2 j2] at hph
        rw [hr, hgate_ev r i2 v, hgate_ev r u j2]
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hph ⊢
        rcases hph with rfl | rfl
        · left; left; rfl
        · right; right; rfl
      · rw [hi', wires_input_getD C _ i'.val (by rw [oneEach_length]; omega), oneEach_getD_left] at hph
        left
        rw [hi', wires_input_getD C _ i'.val (by rw [oneEach_length]; omega), oneEach_getD_left]
        exact hph
      · rw [hj', wires_input_getD C _ (N + j'.val) (by rw [oneEach_length]; omega), oneEach_getD_right] at hph
        right
        rw [hj', wires_input_getD C _ (N + j'.val) (by rw [oneEach_length]; omega), oneEach_getD_right]
        exact hph
    have huniq_row2 : ∀ h1 h2 : Fin k, pat i2 v h1 = true → pat i2 v h2 = true → h1 = h2 := by
      intro h1 h2 hp1 hp2
      dsimp only [pat] at hp1 hp2
      rcases htap_cases h1 with ⟨r1, hr1⟩ | ⟨a1, ha1, hnom1, ha1w⟩ | ⟨b1, hb1, _, hb1w⟩ <;>
      rcases htap_cases h2 with ⟨r2, hr2⟩ | ⟨a2, ha2, hnom2, ha2w⟩ | ⟨b2, hb2, _, hb2w⟩
      · rw [hr1, hgate_ev] at hp1; rw [hr2, hgate_ev] at hp2
        simp [(hcol_v r1).symm, (hcol_v r2).symm] at hp1 hp2
        exact htap_inj (by rw [hr1, hr2, hrow_inj (hp1.symm.trans hp2)])
      · rw [hr1, hgate_ev] at hp1; rw [ha2w, wires_input_getD C _ a2.val (by rw [oneEach_length]; omega), oneEach_getD_left] at hp2
        simp [(hcol_v r1).symm] at hp1; have := of_decide_eq_true hp2
        exact absurd (hp1.symm.trans this.symm) (hnom2 r1)
      · rw [hb2w, wires_input_getD C _ (N + b2.val) (by rw [oneEach_length]; omega), oneEach_getD_right] at hp2; simp [hb2] at hp2
      · rw [ha1w, wires_input_getD C _ a1.val (by rw [oneEach_length]; omega), oneEach_getD_left] at hp1; rw [hr2, hgate_ev] at hp2
        simp [(hcol_v r2).symm] at hp2; have := of_decide_eq_true hp1
        exact absurd (hp2.symm.trans this.symm) (hnom1 r2)
      · rw [ha1w, wires_input_getD C _ a1.val (by rw [oneEach_length]; omega), oneEach_getD_left] at hp1
        rw [ha2w, wires_input_getD C _ a2.val (by rw [oneEach_length]; omega), oneEach_getD_left] at hp2
        have e1 := of_decide_eq_true hp1; have e2 := of_decide_eq_true hp2
        exact htap_inj (by rw [ha1w, ha2w, e1, e2])
      · rw [hb2w, wires_input_getD C _ (N + b2.val) (by rw [oneEach_length]; omega), oneEach_getD_right] at hp2; simp [hb2] at hp2
      · rw [hb1w, wires_input_getD C _ (N + b1.val) (by rw [oneEach_length]; omega), oneEach_getD_right] at hp1; simp [hb1] at hp1
      · rw [hb1w, wires_input_getD C _ (N + b1.val) (by rw [oneEach_length]; omega), oneEach_getD_right] at hp1; simp [hb1] at hp1
      · rw [hb1w, wires_input_getD C _ (N + b1.val) (by rw [oneEach_length]; omega), oneEach_getD_right] at hp1; simp [hb1] at hp1
    have huniq_col2 : ∀ h1 h2 : Fin k, pat u j2 h1 = true → pat u j2 h2 = true → h1 = h2 := by
      intro h1 h2 hp1 hp2
      dsimp only [pat] at hp1 hp2
      rcases htap_cases h1 with ⟨r1, hr1⟩ | ⟨a1, ha1, _, ha1w⟩ | ⟨b1, hb1, hnom1, hb1w⟩ <;>
      rcases htap_cases h2 with ⟨r2, hr2⟩ | ⟨a2, ha2, _, ha2w⟩ | ⟨b2, hb2, hnom2, hb2w⟩
      · rw [hr1, hgate_ev] at hp1; rw [hr2, hgate_ev] at hp2
        simp [(hrow_u r1).symm, (hrow_u r2).symm] at hp1 hp2
        exact htap_inj (by rw [hr1, hr2, hcol_inj (hp1.symm.trans hp2)])
      · rw [ha2w, wires_input_getD C _ a2.val (by rw [oneEach_length]; omega), oneEach_getD_left] at hp2; simp [ha2] at hp2
      · rw [hr1, hgate_ev] at hp1; rw [hb2w, wires_input_getD C _ (N + b2.val) (by rw [oneEach_length]; omega), oneEach_getD_right] at hp2
        simp [(hrow_u r1).symm] at hp1; have := of_decide_eq_true hp2
        exact absurd (hp1.symm.trans this.symm) (hnom2 r1)
      · rw [ha1w, wires_input_getD C _ a1.val (by rw [oneEach_length]; omega), oneEach_getD_left] at hp1; simp [ha1] at hp1
      · rw [ha1w, wires_input_getD C _ a1.val (by rw [oneEach_length]; omega), oneEach_getD_left] at hp1; simp [ha1] at hp1
      · rw [ha1w, wires_input_getD C _ a1.val (by rw [oneEach_length]; omega), oneEach_getD_left] at hp1; simp [ha1] at hp1
      · rw [hb1w, wires_input_getD C _ (N + b1.val) (by rw [oneEach_length]; omega), oneEach_getD_right] at hp1; rw [hr2, hgate_ev] at hp2
        simp [(hrow_u r2).symm] at hp2; have := of_decide_eq_true hp1
        exact absurd (hp2.symm.trans this.symm) (hnom1 r2)
      · rw [ha2w, wires_input_getD C _ a2.val (by rw [oneEach_length]; omega), oneEach_getD_left] at hp2; simp [ha2] at hp2
      · rw [hb1w, wires_input_getD C _ (N + b1.val) (by rw [oneEach_length]; omega), oneEach_getD_right] at hp1
        rw [hb2w, wires_input_getD C _ (N + b2.val) (by rw [oneEach_length]; omega), oneEach_getD_right] at hp2
        have e1 := of_decide_eq_true hp1; have e2 := of_decide_eq_true hp2
        exact htap_inj (by rw [hb1w, hb2w, e1, e2])
    funext h
    cases hp1 : pat i1 j1 h with
    | true => exact (hsub h hp1).symm
    | false =>
      cases hp2 : pat i2 j2 h with
      | false => rfl
      | true =>
        exfalso
        have hne1 : h ≠ hR1 := fun hEq => by rw [hEq, hR1_t j1] at hp1; cases hp1
        have hne2 : h ≠ hC1 := fun hEq => by rw [hEq, hC1_t i1] at hp1; cases hp1
        rcases hsplit_2 h hp2 with hR | hC <;>
        rcases hsplit_2 hR1 h2R1 with hR_1 | hC_1 <;>
        rcases hsplit_2 hC1 h2C1 with hR_2 | hC_2
        · exact hne1 (huniq_row2 h hR1 hR hR_1)
        · exact hne1 (huniq_row2 h hR1 hR hR_1)
        · exact hne2 (huniq_row2 h hC1 hR hR_2)
        · exact hR1_ne_C1 (huniq_col2 hR1 hC1 hC_1 hC_2)
        · exact hR1_ne_C1 (huniq_row2 hR1 hC1 hR_1 hR_2)
        · exact hne2 (huniq_col2 h hC1 hC hC_2)
        · exact hne1 (huniq_col2 h hR1 hC hC_1)
        · exact hne1 (huniq_col2 h hR1 hC hC_1)
  -- Check `L` is monotone -> 0 binate pins!
  have hL_mono : ∀ z1 z2 : Fin k → Bool, (∀ h, z1 h = true → z2 h = true) → L z1 = true → L z2 = true := by
    intro z1 z2 hle hz1
    dsimp only [L] at hz1 ⊢
    rcases of_decide_eq_true hz1 with ⟨i, j, hd1, hsub⟩
    exact decide_eq_true ⟨i, j, hd1, fun h hp => hle h (hsub h hp)⟩
  have hzero_bin : (@Finset.filter (Fin k) (bothPin L) (Classical.decPred _) Finset.univ).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro h _ hboth
    rcases hboth true with ⟨z, hz0, hz1⟩
    simp only [Bool.not_true] at hz1
    have hle : ∀ x : Fin k, Function.update z h false x = true → Function.update z h true x = true := by
      intro x hx; by_cases hxh : x = h
      · subst hxh; simp at hx
      · rwa [Function.update_of_ne hxh] at hx ⊢
    have := hL_mono _ _ hle hz0
    rw [this] at hz1; cases hz1
  refine ⟨C, tap, L, le_of_eq hCsz, hM, hB, htap_lt, hzero_bin, ?_⟩
  intro i j
  dsimp only [L]
  cases hdec : decide (dot d (label i) (label j) = 1) with
  | true =>
    exact decide_eq_true ⟨i, j, of_decide_eq_true hdec, fun _ hp => hp⟩
  | false =>
    have h0' := of_decide_eq_false hdec
    refine decide_eq_false (fun ⟨i1, j1, hd1, hsub⟩ => h0' ?_)
    have hpeq := hpat_two_exact i1 j1 i j hd1 hsub
    rw [← hcons i1 j1 i j hpeq]; exact hd1

-- Upper bound Case 2: Odd d ∧ N ≤ 2 * g -> k - 1 (if g + 1 = N) or k - 2 (if g + 1 < N) binate pins!
private lemma upper_bound_odd {d : Nat} (hd : 2 ≤ d) (hodd : ¬ Even d)
    (label : Fin (2 ^ d) ≃ (Fin d → ZMod 2)) (g k : Nat)
    (hgN : g < 2 ^ d) (hgk : g + k + 2 = 2 * 2 ^ d) :
    ∃ (C : Circuit) (tap : Fin k → Nat) (L : (Fin k → Bool) → Bool),
      C.size ≤ g ∧ Monotone2 C ∧ ReadsBack (2 ^ d + 2 ^ d) C ∧ (∀ h, tap h < 2 ^ d + 2 ^ d + C.size) ∧
      (@Finset.filter (Fin k) (bothPin L) (Classical.decPred _) Finset.univ).card ≤
        (if g + 1 = 2 ^ d then k - 1 else k - 2) ∧
      ∀ i j : Fin (2 ^ d),
        L (fun h => (C.wires (oneEach i j)).getD (tap h) false) = decide (dot d (label i) (label j) = 1) := by
  classical
  let N := 2 ^ d
  let W := N + N
  let allOnes : Fin d → ZMod 2 := fun _ => 1
  have hall1_ne0 : allOnes ≠ 0 := fun h => by
    have := congrFun h ⟨0, by omega⟩; simp [allOnes] at this
  let u : Fin N := label.symm allOnes
  let v : Fin N := label.symm allOnes
  let i0 : Fin N := label.symm 0
  have hi0_ne_u : i0 ≠ u := fun h => hall1_ne0 (by have := label.symm.injective h; exact this.symm)
  -- Choose `S ⊆ Fin N \ {u}` of size `g`:
  -- If `g + 1 = N`, `S = Finset.univ.erase u` (contains `i0`!).
  -- If `g + 1 < N`, `S ⊆ (Finset.univ.erase u).erase i0` (avoids BOTH `u` AND `i0`!).
  have hex_S : ∃ S : Finset (Fin N), S.card = g ∧ u ∉ S ∧ (g + 1 < N → i0 ∉ S) := by
    by_cases hg1 : g + 1 = N
    · refine ⟨Finset.univ.erase u, ?_, Finset.notMem_erase u _, fun hlt => by omega⟩
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]; omega
    · have hlt : g + 1 < N := by omega
      let pool := (Finset.univ.erase u).erase i0
      have hpool : pool.card = N - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi0_ne_u, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]; omega
      rcases Finset.exists_subset_card_eq (s := pool) (by omega : g ≤ pool.card) with ⟨S, hS_sub, hS_card⟩
      refine ⟨S, hS_card, fun hu => (Finset.mem_erase.mp (Finset.mem_erase.mp (hS_sub hu)).2).1 rfl,
              fun _ hi0 => (Finset.mem_erase.mp (hS_sub hi0)).1 rfl⟩
  rcases hex_S with ⟨S, hS_card, huS, hi0_not⟩
  let eqvS : Fin g ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hS_card)).symm
  let rowOf : Fin g → Fin N := fun r => (eqvS r).1
  let colOf : Fin g → Fin N := fun r => (eqvS r).1
  have hrow_inj : Function.Injective rowOf := fun r1 r2 h => eqvS.injective (Subtype.ext h)
  have hrow_u : ∀ r, rowOf r ≠ u := fun r h => huS (h ▸ (eqvS r).2)
  have h1 : ∀ r : Fin g, dot d (label (rowOf r)) (label v) = dot d (label u) (label (colOf r)) ∧
      dot d (label (rowOf r)) (label v) = dot d (label (rowOf r)) (label (colOf r)) := by
    intro r
    dsimp only [u, v, colOf]
    rw [label.apply_symm_apply]
    exact ⟨dot_comm d _ _, (dot_self_eq_dot_allOnes d _).symm⟩
  have h2 : ∀ r1 r2 : Fin g, dot d (label (rowOf r1)) (label (colOf r2)) =
      dot d (label (rowOf r2)) (label (colOf r1)) := fun r1 r2 => dot_comm d _ _
  rcases build_matching_encoder label g k hgN hgk u v rowOf colOf hrow_inj hrow_inj hrow_u hrow_u h1 h2 with
    ⟨C, tap, hCsz, hM, hB, htap_lt, _, hcons, hgate_tap, hrow_tap, hcol_tap, htap_cases, hgate_ev⟩
  let pat : Fin N → Fin N → (Fin k → Bool) := fun i j h => (C.wires (oneEach i j)).getD (tap h) false
  -- Define `L z`: `true` iff `∃ i j, pat i j = z ∧ dot (label i) (label j) = 1`!
  let L : (Fin k → Bool) → Bool := fun z =>
    decide (∃ i j : Fin N, pat i j = z ∧ dot d (label i) (label j) = 1)
  have heval : ∀ i j : Fin N, L (pat i j) = decide (dot d (label i) (label j) = 1) := by
    intro i j; dsimp only [L]
    cases hdec : decide (dot d (label i) (label j) = 1) with
    | true =>
      have h1' := of_decide_eq_true hdec
      exact decide_eq_true ⟨i, j, rfl, h1'⟩
    | false =>
      have h0' := of_decide_eq_false hdec
      refine decide_eq_false (fun ⟨i', j', hp, hd'⟩ => h0' ?_)
      rw [hcons i j i' j' hp.symm]; exact hd'
  -- Helper: any tap `h` such that `(∀ i j, pat i j h = true → dot (label i) (label j) = 0)` is NOT binate!
  have hnot_bin_of_zero : ∀ h : Fin k,
      (∀ i j : Fin N, pat i j h = true → dot d (label i) (label j) = 0) →
      ¬ bothPin L h := by
    intro h hzero hboth
    rcases hboth false with ⟨z, _, hz1⟩
    simp only [Bool.not_false] at hz1
    rcases of_decide_eq_true hz1 with ⟨i, j, hp, hd1⟩
    have hph : pat i j h = true := by rw [hp, Function.update_self]
    rw [hzero i j hph] at hd1; exact zero_ne_one hd1
  refine ⟨C, tap, L, le_of_eq hCsz, hM, hB, htap_lt, ?_, heval⟩
  by_cases hg1 : g + 1 = N
  · rw [if_pos hg1]
    -- `i0 ∈ S`, so `i0 = rowOf r0 = colOf r0` for some `r0 : Fin g`!
    have hi0S : i0 ∈ S := by
      have hS_full : S = Finset.univ.erase u :=
        Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_erase.mpr ⟨fun h => huS (h ▸ hx), Finset.mem_univ _⟩)
          (by rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin, hS_card]; omega)
      rw [hS_full]; exact Finset.mem_erase.mpr ⟨hi0_ne_u, Finset.mem_univ _⟩
    let r0 : Fin g := eqvS.symm ⟨i0, hi0S⟩
    have hr0 : rowOf r0 = i0 := by simp [rowOf, r0]
    rcases hgate_tap r0 with ⟨h0, hh0⟩
    have hnb : ¬ bothPin L h0 := hnot_bin_of_zero h0 (fun i j hph => by
      dsimp only [pat] at hph
      rw [hh0, hgate_ev r0 i j] at hph
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hph
      rcases hph with rfl | rfl
      · rw [hr0]; dsimp only [i0]; rw [label.apply_symm_apply, dot_zero_left]
      · dsimp only [colOf]; change dot d (label i) (label (rowOf r0)) = 0
        rw [hr0]; dsimp only [i0]; rw [label.apply_symm_apply, dot_zero_right])
    have hsub : @Finset.filter (Fin k) (bothPin L) (Classical.decPred _) Finset.univ ⊆ Finset.univ.erase h0 := by
      intro h hh; rw [Finset.mem_filter] at hh
      exact Finset.mem_erase.mpr ⟨fun hEq => hnb (hEq ▸ hh.2), Finset.mem_univ _⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ h0), Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  · rw [if_neg hg1]
    have hlt : g + 1 < N := by omega
    have hi0_notS : i0 ∉ S := hi0_not hlt
    have hnom : ∀ r : Fin g, rowOf r ≠ i0 := fun r hr => hi0_notS (hr ▸ (eqvS r).2)
    rcases hrow_tap i0 hi0_ne_u hnom with ⟨hR, hhR⟩
    rcases hcol_tap i0 hi0_ne_u hnom with ⟨hC, hhC⟩
    have hne : hR ≠ hC := fun hEq => by rw [hEq] at hhR; omega
    have hnbR : ¬ bothPin L hR := hnot_bin_of_zero hR (fun i j hph => by
      dsimp only [pat] at hph
      rw [hhR, wires_input_getD C _ i0.val (by rw [oneEach_length]; omega), oneEach_getD_left] at hph
      have : i0 = i := of_decide_eq_true hph
      rw [← this]; dsimp only [i0]; rw [label.apply_symm_apply, dot_zero_left])
    have hnbC : ¬ bothPin L hC := hnot_bin_of_zero hC (fun i j hph => by
      dsimp only [pat] at hph
      rw [hhC, wires_input_getD C _ (N + i0.val) (by rw [oneEach_length]; omega), oneEach_getD_right] at hph
      have : i0 = j := of_decide_eq_true hph
      rw [← this]; dsimp only [i0]; rw [label.apply_symm_apply, dot_zero_right])
    have hsub : @Finset.filter (Fin k) (bothPin L) (Classical.decPred _) Finset.univ ⊆
        Finset.univ \ ({hR, hC} : Finset (Fin k)) := by
      intro h hh; rw [Finset.mem_filter] at hh
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or]
      exact ⟨fun hEq => hnbR (hEq ▸ hh.2), fun hEq => hnbC (hEq ▸ hh.2)⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_pair hne, Finset.card_univ, Fintype.card_fin] at hle
    exact hle

end PEqualNP.Outside.L_lib_2312

theorem PEqualNP.Outside.L_lib_2312 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ d : ℕ, 2 ≤ d →
      let N := 2^d
      let V := Fin d → ZMod 2
      let dot := fun (x y : V) => ∑ j : Fin d, x j * y j
      ∀ (label : Fin N ≃ V) (g k b : ℕ), g < N → g+k+2 = 2*N →
      let both := fun (L : (Fin k → Bool) → Bool) (h : Fin k) =>
        ∀ v : Bool, ∃ z : Fin k → Bool,
          L (Function.update z h false) = v ∧ L (Function.update z h true) = !v
      let price := if Even d ∨ 2*g < N then 0 else if g+1 = N then k-1 else k-2
      (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → ℕ)
           (L : (Fin k → Bool) → Bool),
        C.size ≤ g ∧ PEqualNP.MetaComplexity.Monotone2 C ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (N+N) C ∧ (∀ h, tap h < N+N+C.size) ∧
        (Finset.univ.filter (both L)).card ≤ b ∧
        ∀ i j, L (fun h => (C.wires (PEqualNP.Represents.oneEach i j)).getD (tap h) false) =
          decide (dot (label i) (label j) = 1)) ↔ price ≤ b := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro d hd N V dot label g k b hgN hgk both price
  have hboth_eq : ∀ (L : (Fin k → Bool) → Bool),
      Finset.univ.filter (both L) =
      @Finset.filter (Fin k) (PEqualNP.Outside.L_lib_2312.bothPin L) (Classical.decPred _) Finset.univ := by
    intro L
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, both, PEqualNP.Outside.L_lib_2312.bothPin]
    constructor <;> intro hv v <;> rcases hv v with ⟨z, hz1, hz2⟩ <;> refine ⟨z, ?_, ?_⟩
    · convert hz1 using 2; funext x; by_cases hx : x = h <;> simp [Function.update, hx]
    · convert hz2 using 2; funext x; by_cases hx : x = h <;> simp [Function.update, hx]
    · convert hz1 using 2; funext x; by_cases hx : x = h <;> simp [Function.update, hx]
    · convert hz2 using 2; funext x; by_cases hx : x = h <;> simp [Function.update, hx]
  constructor
  · rintro ⟨C, tap, L, hsz, hM, hB, htap_lt, hbin, heval⟩
    dsimp only [price]
    by_cases hc : Even d ∨ 2 * g < N
    · rw [if_pos hc]; exact Nat.zero_le b
    · rw [if_neg hc]
      have hnot := not_or.mp hc
      have hbin' : (@Finset.filter (Fin k) (PEqualNP.Outside.L_lib_2312.bothPin L) (Classical.decPred _) Finset.univ).card ≤ b := by
        rw [← hboth_eq L]; exact hbin
      have heval' : ∀ i j : Fin (2 ^ d),
          L (fun h => (C.wires (PEqualNP.Represents.oneEach i j)).getD (tap h) false) =
          @decide (PEqualNP.Outside.L_lib_2312.dot d (label i) (label j) = 1) (ZMod.decidableEq 2 _ _) := by
        intro i j; rw [heval i j]; congr 1
      have hres := PEqualNP.Outside.L_lib_2312.lower_bound_odd hd hnot.1 label g k b hgN hgk (Nat.le_of_not_lt hnot.2)
        C tap L hsz hM hB htap_lt hbin' heval'
      by_cases hg1 : g + 1 = N
      · rw [if_pos hg1] at hres ⊢; exact hres
      · rw [if_neg hg1] at hres ⊢; exact hres
  · intro hpb
    dsimp only [price] at hpb
    by_cases hc : Even d ∨ 2 * g < N
    · rcases PEqualNP.Outside.L_lib_2312.upper_bound_zero hd label g k hgN hgk hc with
        ⟨C, tap, L, hsz, hM, hB, htap_lt, hbin0, heval⟩
      refine ⟨C, tap, L, hsz, hM, hB, htap_lt, ?_, fun i j => by rw [heval i j]; congr 1⟩
      rw [hboth_eq L, hbin0]; exact Nat.zero_le b
    · rw [if_neg hc] at hpb
      have hnot := not_or.mp hc
      rcases PEqualNP.Outside.L_lib_2312.upper_bound_odd hd hnot.1 label g k hgN hgk with
        ⟨C, tap, L, hsz, hM, hB, htap_lt, hbin, heval⟩
      refine ⟨C, tap, L, hsz, hM, hB, htap_lt, ?_, fun i j => by rw [heval i j]; congr 1⟩
      rw [hboth_eq L]
      by_cases hg1 : g + 1 = N
      · rw [if_pos hg1] at hbin hpb; exact le_trans hbin hpb
      · rw [if_neg hg1] at hbin hpb; exact le_trans hbin hpb

