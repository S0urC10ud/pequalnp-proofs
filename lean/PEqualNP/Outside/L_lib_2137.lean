import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_2137_aux

open Classical

private def step (u v : Fin 3) : Int :=
  if (u.val + 1) % 3 = v.val then 1 else -1

private lemma step_antisymm {u v : Fin 3} (h : u ≠ v) : step u v + step v u = 0 := by
  fin_cases u <;> fin_cases v <;> simp_all [step]

private lemma step_abs (u v : Fin 3) : |step u v| = 1 := by
  fin_cases u <;> fin_cases v <;> decide

private lemma unit_square_zero {a b c d : Fin 3}
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) :
    step a b + step b c - step d c - step a d = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all [step]

private lemma step_parity (a b : Nat) (h : (a + 1) % 2 = b % 2) :
    step ⟨a % 2, by omega⟩ ⟨b % 2, by omega⟩ = ((b % 2 : Nat) : Int) - ((a % 2 : Nat) : Int) := by
  dsimp only [step]
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases ha with h0 | h1
  · have hb : b % 2 = 1 := by omega
    simp [h0, hb]
  · have hb : b % 2 = 0 := by omega
    simp [h1, hb]

-- =========================================================================
-- PART 1: Forward direction (attainable w -> winding inequalities)
-- =========================================================================

private def mesh (l b x y : Nat) : Prop :=
  x % (b + l) ≤ b ∨ y % (b + l) ≤ b

private def proper (l b : Nat) (f : Nat → Nat → Fin 3) : Prop :=
  let D := 2 * (b + l) + b
  ∀ x ≤ D, ∀ y ≤ D, mesh l b x y →
    (x < D → mesh l b (x + 1) y → f x y ≠ f (x + 1) y) ∧
    (y < D → mesh l b x (y + 1) → f x y ≠ f x (y + 1))

private def rim (l b : Nat) (f : Nat → Nat → Fin 3) : Prop :=
  let D := 2 * (b + l) + b
  ∀ x ≤ D, ∀ y ≤ D, (x = 0 ∨ x = D ∨ y = 0 ∨ y = D) → (f x y).val = (x + y) % 2

private def rectBdry (f : Nat → Nat → Fin 3) (x0 y0 dx dy : Nat) : Int :=
  (∑ i ∈ Finset.range dx,
    (step (f (x0 + i) y0) (f (x0 + i + 1) y0) - step (f (x0 + i) (y0 + dy)) (f (x0 + i + 1) (y0 + dy)))) +
  (∑ j ∈ Finset.range dy,
    (step (f (x0 + dx) (y0 + j)) (f (x0 + dx) (y0 + j + 1)) - step (f x0 (y0 + j)) (f x0 (y0 + j + 1))))

private lemma face_eq_rectBdry (l b : Nat) (f : Nat → Nat → Fin 3) (q : Fin 2 × Fin 2) :
    let p := b + l
    let x := q.1.val * p + b
    let y := q.2.val * p + b
    (∑ i ∈ Finset.range l,
      (step (f (x + i) y) (f (x + i + 1) y) + step (f (x + l) (y + i)) (f (x + l) (y + i + 1)) -
       step (f (x + i) (y + l)) (f (x + i + 1) (y + l)) - step (f x (y + i)) (f x (y + i + 1)))) =
    rectBdry f x y l l := by
  dsimp only [rectBdry]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => by omega)

private lemma rectBdry_add_x (f : Nat → Nat → Fin 3) (x0 y0 dx1 dx2 dy : Nat) :
    rectBdry f x0 y0 (dx1 + dx2) dy = rectBdry f x0 y0 dx1 dy + rectBdry f (x0 + dx1) y0 dx2 dy := by
  dsimp only [rectBdry]
  rw [Finset.sum_range_add]
  have hrew : ∀ i : Nat,
      (step (f (x0 + (dx1 + i)) y0) (f (x0 + (dx1 + i) + 1) y0) -
       step (f (x0 + (dx1 + i)) (y0 + dy)) (f (x0 + (dx1 + i) + 1) (y0 + dy))) =
      (step (f (x0 + dx1 + i) y0) (f (x0 + dx1 + i + 1) y0) -
       step (f (x0 + dx1 + i) (y0 + dy)) (f (x0 + dx1 + i + 1) (y0 + dy))) := by
    intro i; simp only [Nat.add_assoc]
  rw [Finset.sum_congr rfl (fun i _ => hrew i)]
  have hy_cancel :
      (∑ j ∈ Finset.range dy,
        (step (f (x0 + dx1) (y0 + j)) (f (x0 + dx1) (y0 + j + 1)) - step (f x0 (y0 + j)) (f x0 (y0 + j + 1)))) +
      (∑ j ∈ Finset.range dy,
        (step (f (x0 + dx1 + dx2) (y0 + j)) (f (x0 + dx1 + dx2) (y0 + j + 1)) -
         step (f (x0 + dx1) (y0 + j)) (f (x0 + dx1) (y0 + j + 1)))) =
      ∑ j ∈ Finset.range dy,
        (step (f (x0 + (dx1 + dx2)) (y0 + j)) (f (x0 + (dx1 + dx2)) (y0 + j + 1)) -
         step (f x0 (y0 + j)) (f x0 (y0 + j + 1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [Nat.add_assoc]; omega
  linarith

private lemma rectBdry_add_y (f : Nat → Nat → Fin 3) (x0 y0 dx dy1 dy2 : Nat) :
    rectBdry f x0 y0 dx (dy1 + dy2) = rectBdry f x0 y0 dx dy1 + rectBdry f x0 (y0 + dy1) dx dy2 := by
  dsimp only [rectBdry]
  rw [Finset.sum_range_add]
  have hrew : ∀ j : Nat,
      (step (f (x0 + dx) (y0 + (dy1 + j))) (f (x0 + dx) (y0 + (dy1 + j) + 1)) -
       step (f x0 (y0 + (dy1 + j))) (f x0 (y0 + (dy1 + j) + 1))) =
      (step (f (x0 + dx) (y0 + dy1 + j)) (f (x0 + dx) (y0 + dy1 + j + 1)) -
       step (f x0 (y0 + dy1 + j)) (f x0 (y0 + dy1 + j + 1))) := by
    intro j; simp only [Nat.add_assoc]
  rw [Finset.sum_congr rfl (fun j _ => hrew j)]
  have hx_cancel :
      (∑ i ∈ Finset.range dx,
        (step (f (x0 + i) y0) (f (x0 + i + 1) y0) - step (f (x0 + i) (y0 + dy1)) (f (x0 + i + 1) (y0 + dy1)))) +
      (∑ i ∈ Finset.range dx,
        (step (f (x0 + i) (y0 + dy1)) (f (x0 + i + 1) (y0 + dy1)) -
         step (f (x0 + i) (y0 + dy1 + dy2)) (f (x0 + i + 1) (y0 + dy1 + dy2)))) =
      ∑ i ∈ Finset.range dx,
        (step (f (x0 + i) y0) (f (x0 + i + 1) y0) -
         step (f (x0 + i) (y0 + (dy1 + dy2))) (f (x0 + i + 1) (y0 + (dy1 + dy2)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Nat.add_assoc]; omega
  linarith

private lemma rectBdry_solid_zero {l b : Nat} {f : Nat → Nat → Fin 3} (hf : proper l b f)
    {x0 y0 dx dy : Nat}
    (hxD : x0 + dx ≤ 2 * (b + l) + b) (hyD : y0 + dy ≤ 2 * (b + l) + b)
    (hmesh : ∀ x y, x0 ≤ x → x ≤ x0 + dx → y0 ≤ y → y ≤ y0 + dy → mesh l b x y) :
    rectBdry f x0 y0 dx dy = 0 := by
  induction dx generalizing x0 with
  | zero =>
    dsimp only [rectBdry]; simp
  | succ dx ihx =>
    rw [rectBdry_add_x]
    have hleft : rectBdry f x0 y0 dx dy = 0 :=
      ihx (by omega) (fun x y hx1 hx2 hy1 hy2 => hmesh x y hx1 (by omega) hy1 hy2)
    rw [hleft, zero_add]
    clear hleft ihx
    induction dy generalizing y0 with
    | zero => dsimp only [rectBdry]; simp
    | succ dy ihy =>
      rw [rectBdry_add_y]
      have hbot : rectBdry f (x0 + dx) y0 1 dy = 0 :=
        ihy (by omega) (fun x y hx1 hx2 hy1 hy2 => hmesh x y hx1 hx2 hy1 (by omega))
      rw [hbot, zero_add]
      dsimp only [rectBdry]
      simp only [Finset.sum_range_one, Nat.add_zero]
      have h00 := hmesh (x0 + dx) (y0 + dy) (by omega) (by omega) (by omega) (by omega)
      have h10 := hmesh (x0 + dx + 1) (y0 + dy) (by omega) (by omega) (by omega) (by omega)
      have h11 := hmesh (x0 + dx + 1) (y0 + dy + 1) (by omega) (by omega) (by omega) (by omega)
      have h01 := hmesh (x0 + dx) (y0 + dy + 1) (by omega) (by omega) (by omega) (by omega)
      have hab : f (x0 + dx) (y0 + dy) ≠ f (x0 + dx + 1) (y0 + dy) :=
        (hf (x0 + dx) (by omega) (y0 + dy) (by omega) h00).1 (by omega) h10
      have hbc : f (x0 + dx + 1) (y0 + dy) ≠ f (x0 + dx + 1) (y0 + dy + 1) :=
        (hf (x0 + dx + 1) (by omega) (y0 + dy) (by omega) h10).2 (by omega) h11
      have hdc : f (x0 + dx) (y0 + dy + 1) ≠ f (x0 + dx + 1) (y0 + dy + 1) :=
        (hf (x0 + dx) (by omega) (y0 + dy + 1) (by omega) h01).1 (by omega) h11
      have had : f (x0 + dx) (y0 + dy) ≠ f (x0 + dx) (y0 + dy + 1) :=
        (hf (x0 + dx) (by omega) (y0 + dy) (by omega) h00).2 (by omega) h01
      have hu := unit_square_zero hab hbc hdc.symm had.symm
      omega

private lemma rim_horiz_sum {l b : Nat} {f : Nat → Nat → Fin 3} (hrim : rim l b f)
    {x0 y dx : Nat} (hxD : x0 + dx ≤ 2 * (b + l) + b) (hy : y = 0 ∨ y = 2 * (b + l) + b) :
    (∑ i ∈ Finset.range dx, step (f (x0 + i) y) (f (x0 + i + 1) y)) =
    (((x0 + dx + y) % 2 : Nat) : Int) - (((x0 + y) % 2 : Nat) : Int) := by
  induction dx with
  | zero => simp
  | succ dx ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have hyD : y ≤ 2 * (b + l) + b := by rcases hy with rfl | rfl <;> omega
    have h1 := hrim (x0 + dx) (by omega) y hyD (by rcases hy with rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl)))
    have h2 := hrim (x0 + dx + 1) (by omega) y hyD (by rcases hy with rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl)))
    have hf1 : f (x0 + dx) y = ⟨(x0 + dx + y) % 2, by omega⟩ := Fin.ext h1
    have hf2 : f (x0 + dx + 1) y = ⟨(x0 + dx + 1 + y) % 2, by omega⟩ := Fin.ext h2
    rw [hf1, hf2, step_parity _ _ (by omega)]
    have : x0 + dx + 1 + y = x0 + (dx + 1) + y := by omega
    rw [this]; omega

private lemma rim_vert_sum {l b : Nat} {f : Nat → Nat → Fin 3} (hrim : rim l b f)
    {x y0 dy : Nat} (hyD : y0 + dy ≤ 2 * (b + l) + b) (hx : x = 0 ∨ x = 2 * (b + l) + b) :
    (∑ j ∈ Finset.range dy, step (f x (y0 + j)) (f x (y0 + j + 1))) =
    (((x + (y0 + dy)) % 2 : Nat) : Int) - (((x + y0) % 2 : Nat) : Int) := by
  induction dy with
  | zero => simp
  | succ dy ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have hxD : x ≤ 2 * (b + l) + b := by rcases hx with rfl | rfl <;> omega
    have h1 := hrim x hxD (y0 + dy) (by omega) (by rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
    have h2 := hrim x hxD (y0 + dy + 1) (by omega) (by rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
    have hf1 : f x (y0 + dy) = ⟨(x + (y0 + dy)) % 2, by omega⟩ := Fin.ext h1
    have hf2 : f x (y0 + dy + 1) = ⟨(x + (y0 + dy + 1)) % 2, by omega⟩ := Fin.ext h2
    rw [hf1, hf2, step_parity _ _ (by omega)]
    have : x + (y0 + dy + 1) = x + (y0 + (dy + 1)) := by omega
    rw [this]; omega

private lemma sum_step_abs_le {k : Nat} (g : Nat → Int) (hg : ∀ i < k, |g i| = 1) :
    |∑ i ∈ Finset.range k, g i| ≤ (k : Int) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih (fun i hi => hg i (Nat.lt_succ_of_lt hi))
    have h2 := hg k (Nat.lt_succ_self k)
    have htri := abs_add_le (∑ i ∈ Finset.range k, g i) (g k)
    push_cast; linarith

private lemma mesh_band_x {l b x y : Nat} (hl : 0 < l)
    (hx : x ≤ b ∨ (b + l ≤ x ∧ x ≤ b + l + b) ∨ (2 * (b + l) ≤ x ∧ x ≤ 2 * (b + l) + b)) :
    mesh l b x y := by
  left
  rcases hx with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Nat.mod_eq_of_lt (by omega : x < b + l)]; omega
  · rw [show x = (x - (b + l)) + (b + l) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : x - (b + l) < b + l)]
    omega
  · rw [show x = (x - 2 * (b + l)) + 2 * (b + l) by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega : x - 2 * (b + l) < b + l)]
    omega

private lemma mesh_band_y {l b x y : Nat} (hl : 0 < l)
    (hy : y ≤ b ∨ (b + l ≤ y ∧ y ≤ b + l + b) ∨ (2 * (b + l) ≤ y ∧ y ≤ 2 * (b + l) + b)) :
    mesh l b x y := by
  right
  rcases hy with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Nat.mod_eq_of_lt (by omega : y < b + l)]; omega
  · rw [show y = (y - (b + l)) + (b + l) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : y - (b + l) < b + l)]
    omega
  · rw [show y = (y - 2 * (b + l)) + 2 * (b + l) by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega : y - 2 * (b + l) < b + l)]
    omega

private lemma part_fwd {l b : Nat} (hl : 2 ≤ l) (hb : 0 < b)
    (w : Fin 2 × Fin 2 → Int) (f : Nat → Nat → Fin 3)
    (hf : proper l b f) (hrim : rim l b f)
    (hface : ∀ q : Fin 2 × Fin 2, rectBdry f (q.1.val * (b + l) + b) (q.2.val * (b + l) + b) l l = 6 * w q) :
    (∑ q : Fin 2 × Fin 2, w q) = 0 ∧
    (∀ q : Fin 2 × Fin 2, |6 * w q| ≤ (min (4 * l) (2 * (b + l)) : Nat)) ∧
    (∀ q t : Fin 2 × Fin 2, q ≠ t → (q.1 = t.1 ∨ q.2 = t.2) →
      |6 * (w q + w t)| ≤ (2 * ((2 * (b + l) + b) / 2) : Nat)) := by
  let p := b + l
  let D := 2 * p + b
  -- Express rectBdry on the 4 corner p x p squares!
  have h00 : rectBdry f 0 0 p p = 6 * w (0, 0) := by
    have h1 : rectBdry f 0 0 p p = rectBdry f 0 0 b p + rectBdry f b 0 l p := by
      have := rectBdry_add_x f 0 0 b l p; simpa [p] using this
    have h2 : rectBdry f b 0 l p = rectBdry f b 0 l b + rectBdry f b b l l := by
      have := rectBdry_add_y f b 0 l b l; simpa [p] using this
    have hz1 : rectBdry f 0 0 b p = 0 :=
      rectBdry_solid_zero hf (by omega) (by omega) (fun x y _ hx2 _ _ => mesh_band_x (by omega) (Or.inl (by omega)))
    have hz2 : rectBdry f b 0 l b = 0 :=
      rectBdry_solid_zero hf (by omega) (by omega) (fun x y _ _ _ hy2 => mesh_band_y (by omega) (Or.inl (by omega)))
    have hf00 := hface (0, 0); simp only [Fin.val_zero, zero_mul, zero_add] at hf00
    linarith
  have h10 : rectBdry f (p + b) 0 p p = 6 * w (1, 0) := by
    have h1 : rectBdry f (p + b) 0 p p = rectBdry f (p + b) 0 l p + rectBdry f (2 * p) 0 b p := by
      have := rectBdry_add_x f (p + b) 0 l b p
      rw [show l + b = p by omega, show p + b + l = 2 * p by omega] at this; exact this
    have h2 : rectBdry f (p + b) 0 l p = rectBdry f (p + b) 0 l b + rectBdry f (p + b) b l l := by
      have := rectBdry_add_y f (p + b) 0 l b l; simpa [p] using this
    have hz1 : rectBdry f (2 * p) 0 b p = 0 :=
      rectBdry_solid_zero hf (by omega) (by omega) (fun x y hx1 hx2 _ _ => mesh_band_x (by omega) (Or.inr (Or.inr ⟨hx1, by omega⟩)))
    have hz2 : rectBdry f (p + b) 0 l b = 0 :=
      rectBdry_solid_zero hf (by omega) (by omega) (fun x y _ _ _ hy2 => mesh_band_y (by omega) (Or.inl (by omega)))
    have hf10 := hface (1, 0); simp only [Fin.val_one, one_mul, Fin.val_zero, zero_mul, zero_add] at hf10
    linarith
  have h01 : rectBdry f 0 (p + b) p p = 6 * w (0, 1) := by
    have h1 : rectBdry f 0 (p + b) p p = rectBdry f 0 (p + b) b p + rectBdry f b (p + b) l p := by
      have := rectBdry_add_x f 0 (p + b) b l p; simpa [p] using this
    have h2 : rectBdry f b (p + b) l p = rectBdry f b (p + b) l l + rectBdry f b (2 * p) l b := by
      have := rectBdry_add_y f b (p + b) l l b
      rw [show l + b = p by omega, show p + b + l = 2 * p by omega] at this; exact this
    have hz1 : rectBdry f 0 (p + b) b p = 0 :=
      rectBdry_solid_zero hf (by omega) (by omega) (fun x y _ hx2 _ _ => mesh_band_x (by omega) (Or.inl (by omega)))
    have hz2 : rectBdry f b (2 * p) l b = 0 :=
      rectBdry_solid_zero hf (by omega) (by omega) (fun x y _ _ hy1 hy2 => mesh_band_y (by omega) (Or.inr (Or.inr ⟨hy1, by omega⟩)))
    have hf01 := hface (0, 1); simp only [Fin.val_zero, zero_mul, zero_add, Fin.val_one, one_mul] at hf01
    linarith
  have h11 : rectBdry f (p + b) (p + b) p p = 6 * w (1, 1) := by
    have h1 : rectBdry f (p + b) (p + b) p p = rectBdry f (p + b) (p + b) l p + rectBdry f (2 * p) (p + b) b p := by
      have := rectBdry_add_x f (p + b) (p + b) l b p
      rw [show l + b = p by omega, show p + b + l = 2 * p by omega] at this; exact this
    have h2 : rectBdry f (p + b) (p + b) l p = rectBdry f (p + b) (p + b) l l + rectBdry f (p + b) (2 * p) l b := by
      have := rectBdry_add_y f (p + b) (p + b) l l b
      rw [show l + b = p by omega, show p + b + l = 2 * p by omega] at this; exact this
    have hz1 : rectBdry f (2 * p) (p + b) b p = 0 :=
      rectBdry_solid_zero hf (by omega) (by omega) (fun x y hx1 hx2 _ _ => mesh_band_x (by omega) (Or.inr (Or.inr ⟨hx1, by omega⟩)))
    have hz2 : rectBdry f (p + b) (2 * p) l b = 0 :=
      rectBdry_solid_zero hf (by omega) (by omega) (fun x y _ _ hy1 hy2 => mesh_band_y (by omega) (Or.inr (Or.inr ⟨hy1, by omega⟩)))
    have hf11 := hface (1, 1); simp only [Fin.val_one, one_mul] at hf11
    linarith
  -- Bottom strip [0..D] x [0..y] for y = p and y = p + 1!
  have hbot_p : rectBdry f 0 0 D p = 6 * (w (0, 0) + w (1, 0)) := by
    have h1 : rectBdry f 0 0 D p = rectBdry f 0 0 p p + rectBdry f p 0 (b + p) p := by
      have := rectBdry_add_x f 0 0 p (b + p) p
      simp only [Nat.zero_add] at this
      rw [show p + (b + p) = D by omega] at this; exact this
    have h2 : rectBdry f p 0 (b + p) p = rectBdry f p 0 b p + rectBdry f (p + b) 0 p p :=
      rectBdry_add_x f p 0 b p p
    have hz : rectBdry f p 0 b p = 0 :=
      rectBdry_solid_zero hf (by omega) (by omega) (fun x y hx1 hx2 _ _ => mesh_band_x (by omega) (Or.inr (Or.inl ⟨hx1, by omega⟩)))
    linarith
  have hbot_p1 : rectBdry f 0 0 D (p + 1) = 6 * (w (0, 0) + w (1, 0)) := by
    rw [rectBdry_add_y]; simp only [Nat.zero_add]
    have hz : rectBdry f 0 p D 1 = 0 :=
      rectBdry_solid_zero hf (by omega) (by omega) (fun x y _ _ hy1 hy2 => mesh_band_y (by omega) (Or.inr (Or.inl ⟨hy1, by omega⟩)))
    linarith
  -- Top strip [0..D] x [p+b..D]
  have htop_strip : rectBdry f 0 (p + b) D p = 6 * (w (0, 1) + w (1, 1)) := by
    have h1 : rectBdry f 0 (p + b) D p = rectBdry f 0 (p + b) p p + rectBdry f p (p + b) (b + p) p := by
      have := rectBdry_add_x f 0 (p + b) p (b + p) p
      simp only [Nat.zero_add] at this
      rw [show p + (b + p) = D by omega] at this; exact this
    have h2 : rectBdry f p (p + b) (b + p) p = rectBdry f p (p + b) b p + rectBdry f (p + b) (p + b) p p :=
      rectBdry_add_x f p (p + b) b p p
    have hz : rectBdry f p (p + b) b p = 0 :=
      rectBdry_solid_zero hf (by omega) (by omega) (fun x y hx1 hx2 _ _ => mesh_band_x (by omega) (Or.inr (Or.inl ⟨hx1, by omega⟩)))
    linarith
  -- Left strip [0..x] x [0..D] for x = p and x = p + 1!
  have hleft_p : rectBdry f 0 0 p D = 6 * (w (0, 0) + w (0, 1)) := by
    have h1 : rectBdry f 0 0 p D = rectBdry f 0 0 p p + rectBdry f 0 p p (b + p) := by
      have := rectBdry_add_y f 0 0 p p (b + p)
      simp only [Nat.zero_add] at this
      rw [show p + (b + p) = D by omega] at this; exact this
    have h2 : rectBdry f 0 p p (b + p) = rectBdry f 0 p p b + rectBdry f 0 (p + b) p p :=
      rectBdry_add_y f 0 p p b p
    have hz : rectBdry f 0 p p b = 0 :=
      rectBdry_solid_zero hf (by omega) (by omega) (fun x y _ _ hy1 hy2 => mesh_band_y (by omega) (Or.inr (Or.inl ⟨hy1, by omega⟩)))
    linarith
  have hleft_p1 : rectBdry f 0 0 (p + 1) D = 6 * (w (0, 0) + w (0, 1)) := by
    rw [rectBdry_add_x]; simp only [Nat.zero_add]
    have hz : rectBdry f p 0 1 D = 0 :=
      rectBdry_solid_zero hf (by omega) (by omega) (fun x y hx1 hx2 _ _ => mesh_band_x (by omega) (Or.inr (Or.inl ⟨hx1, by omega⟩)))
    linarith
  -- Whole square [0..D] x [0..D] = 0 -> sum w = 0!
  have hsum0 : w (0, 0) + w (1, 0) + w (0, 1) + w (1, 1) = 0 := by
    have hall1 : rectBdry f 0 0 D D = rectBdry f 0 0 D p + rectBdry f 0 p D (b + p) := by
      have := rectBdry_add_y f 0 0 D p (b + p)
      simp only [Nat.zero_add] at this
      rw [show p + (b + p) = D by omega] at this; exact this
    have hall2 : rectBdry f 0 p D (b + p) = rectBdry f 0 p D b + rectBdry f 0 (p + b) D p :=
      rectBdry_add_y f 0 p D b p
    have hz : rectBdry f 0 p D b = 0 :=
      rectBdry_solid_zero hf (by omega) (by omega) (fun x y _ _ hy1 hy2 => mesh_band_y (by omega) (Or.inr (Or.inl ⟨hy1, by omega⟩)))
    have hrim0 : rectBdry f 0 0 D D = 0 := by
      dsimp only [rectBdry]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          rim_horiz_sum hrim (by omega) (Or.inl rfl),
          rim_horiz_sum hrim (by omega) (Or.inr (by omega)),
          rim_vert_sum hrim (by omega) (Or.inr (by omega)),
          rim_vert_sum hrim (by omega) (Or.inl rfl)]
      omega
    linarith
  -- Individual bounds |6*w q| ≤ 4*l and |6*w q| ≤ 2*p!
  have h4l : ∀ q : Fin 2 × Fin 2, |6 * w q| ≤ (4 * l : Int) := by
    intro q
    rw [← hface q]
    dsimp only [rectBdry]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have h1 := sum_step_abs_le (k := l) (fun i => step (f (q.1.val * p + b + i) (q.2.val * p + b)) (f (q.1.val * p + b + i + 1) (q.2.val * p + b))) (fun i _ => step_abs _ _)
    have h2 := sum_step_abs_le (k := l) (fun i => step (f (q.1.val * p + b + i) (q.2.val * p + b + l)) (f (q.1.val * p + b + i + 1) (q.2.val * p + b + l))) (fun i _ => step_abs _ _)
    have h3 := sum_step_abs_le (k := l) (fun j => step (f (q.1.val * p + b + l) (q.2.val * p + b + j)) (f (q.1.val * p + b + l) (q.2.val * p + b + j + 1))) (fun j _ => step_abs _ _)
    have h4 := sum_step_abs_le (k := l) (fun j => step (f (q.1.val * p + b) (q.2.val * p + b + j)) (f (q.1.val * p + b) (q.2.val * p + b + j + 1))) (fun j _ => step_abs _ _)
    dsimp only [p] at h1 h2 h3 h4
    rw [abs_le] at h1 h2 h3 h4 ⊢
    omega
  have h2p : ∀ q : Fin 2 × Fin 2, |6 * w q| ≤ (2 * p : Int) := by
    rintro ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
    have hq : (q1 = 0 ∧ q2 = 0) ∨ (q1 = 0 ∧ q2 = 1) ∨ (q1 = 1 ∧ q2 = 0) ∨ (q1 = 1 ∧ q2 = 1) := by omega
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change |6 * w (0, 0)| ≤ (2 * p : Int)
      rw [← h00]; dsimp only [rectBdry]; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      rw [rim_horiz_sum hrim (by omega) (Or.inl rfl), rim_vert_sum hrim (by omega) (Or.inl rfl)]
      have h1 := sum_step_abs_le (k := p) (fun i => step (f (0 + i) (0 + p)) (f (0 + i + 1) (0 + p))) (fun i _ => step_abs _ _)
      have h2 := sum_step_abs_le (k := p) (fun j => step (f (0 + p) (0 + j)) (f (0 + p) (0 + j + 1))) (fun j _ => step_abs _ _)
      rw [abs_le] at h1 h2 ⊢; simp only [Nat.zero_add, Nat.add_zero] at *; omega
    · change |6 * w (0, 1)| ≤ (2 * p : Int)
      rw [← h01]; dsimp only [rectBdry]; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      rw [rim_horiz_sum hrim (y := p + b + p) (by omega) (Or.inr (by omega)), rim_vert_sum hrim (by omega) (Or.inl rfl)]
      have h1 := sum_step_abs_le (k := p) (fun i => step (f (0 + i) (p + b)) (f (0 + i + 1) (p + b))) (fun i _ => step_abs _ _)
      have h2 := sum_step_abs_le (k := p) (fun j => step (f (0 + p) (p + b + j)) (f (0 + p) (p + b + j + 1))) (fun j _ => step_abs _ _)
      rw [abs_le] at h1 h2 ⊢
      have hm : (0 + p + (p + b + p)) % 2 = (0 + (p + b)) % 2 := by omega
      omega
    · change |6 * w (1, 0)| ≤ (2 * p : Int)
      rw [← h10]; dsimp only [rectBdry]; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      rw [rim_horiz_sum hrim (by omega) (Or.inl rfl), rim_vert_sum hrim (by omega) (Or.inr (by omega))]
      have h1 := sum_step_abs_le (k := p) (fun i => step (f (p + b + i) (0 + p)) (f (p + b + i + 1) (0 + p))) (fun i _ => step_abs _ _)
      have h2 := sum_step_abs_le (k := p) (fun j => step (f (p + b) (0 + j)) (f (p + b) (0 + j + 1))) (fun j _ => step_abs _ _)
      rw [abs_le] at h1 h2 ⊢
      have hm : (p + b + p + (0 + p)) % 2 = (p + b + 0) % 2 := by omega
      omega
    · change |6 * w (1, 1)| ≤ (2 * p : Int)
      rw [← h11]; dsimp only [rectBdry]; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      rw [rim_horiz_sum hrim (y := p + b + p) (by omega) (Or.inr (by omega)), rim_vert_sum hrim (x := p + b + p) (by omega) (Or.inr (by omega))]
      have h1 := sum_step_abs_le (k := p) (fun i => step (f (p + b + i) (p + b)) (f (p + b + i + 1) (p + b))) (fun i _ => step_abs _ _)
      have h2 := sum_step_abs_le (k := p) (fun j => step (f (p + b) (p + b + j)) (f (p + b) (p + b + j + 1))) (fun j _ => step_abs _ _)
      rw [abs_le] at h1 h2 ⊢
      have hm : (p + b + p + (p + b)) % 2 = (p + b + (p + b + p)) % 2 := by omega
      omega
  -- Pair bounds |6*(w q + w t)| ≤ 2 * (D / 2)!
  have hpair_bot : |6 * (w (0, 0) + w (1, 0))| ≤ (2 * (D / 2) : Nat) := by
    have h_of_y : ∀ y : Nat, y = p ∨ y = p + 1 → rectBdry f 0 0 D y = 6 * (w (0, 0) + w (1, 0)) →
        |6 * (w (0, 0) + w (1, 0)) - ((((D + y) % 2 : Nat) : Int) - ((y % 2 : Nat) : Int))| ≤ (D : Int) := by
      intro y hy heq
      rw [← heq]; dsimp only [rectBdry]; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      rw [rim_horiz_sum hrim (by omega) (Or.inl rfl),
          rim_vert_sum hrim (by rcases hy with rfl | rfl <;> omega) (Or.inr (by omega)),
          rim_vert_sum hrim (by rcases hy with rfl | rfl <;> omega) (Or.inl rfl)]
      have ht := sum_step_abs_le (k := D) (fun i => step (f (0 + i) (0 + y)) (f (0 + i + 1) (0 + y))) (fun i _ => step_abs _ _)
      rw [abs_le] at ht ⊢; simp only [Nat.zero_add, Nat.add_zero] at *; omega
    have h1 := h_of_y p (Or.inl rfl) hbot_p
    have h2 := h_of_y (p + 1) (Or.inr rfl) hbot_p1
    rw [abs_le] at h1 h2 ⊢
    have hp2 : p % 2 = 0 ∨ p % 2 = 1 := by omega
    have hD2 : D % 2 = 0 ∨ D % 2 = 1 := by omega
    rcases hp2 with hp2 | hp2 <;> rcases hD2 with hD2 | hD2 <;> omega
  have hpair_left : |6 * (w (0, 0) + w (0, 1))| ≤ (2 * (D / 2) : Nat) := by
    have h_of_x : ∀ x : Nat, x = p ∨ x = p + 1 → rectBdry f 0 0 x D = 6 * (w (0, 0) + w (0, 1)) →
        |6 * (w (0, 0) + w (0, 1)) - (((x % 2 : Nat) : Int) - (((x + D) % 2 : Nat) : Int))| ≤ (D : Int) := by
      intro x hx heq
      rw [← heq]; dsimp only [rectBdry]; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      rw [rim_horiz_sum hrim (by rcases hx with rfl | rfl <;> omega) (Or.inl rfl),
          rim_horiz_sum hrim (by rcases hx with rfl | rfl <;> omega) (Or.inr (by omega)),
          rim_vert_sum hrim (by omega) (Or.inl rfl)]
      have ht := sum_step_abs_le (k := D) (fun j => step (f (0 + x) (0 + j)) (f (0 + x) (0 + j + 1))) (fun j _ => step_abs _ _)
      rw [abs_le] at ht ⊢; simp only [Nat.zero_add, Nat.add_zero] at *; omega
    have h1 := h_of_x p (Or.inl rfl) hleft_p
    have h2 := h_of_x (p + 1) (Or.inr rfl) hleft_p1
    rw [abs_le] at h1 h2 ⊢
    have hp2 : p % 2 = 0 ∨ p % 2 = 1 := by omega
    have hD2 : D % 2 = 0 ∨ D % 2 = 1 := by omega
    rcases hp2 with hp2 | hp2 <;> rcases hD2 with hD2 | hD2 <;> omega
  refine ⟨?_, ?_, ?_⟩
  · have hsum_exp : (∑ q : Fin 2 × Fin 2, w q) = w (0, 0) + w (1, 0) + w (0, 1) + w (1, 1) := by
      rw [Fintype.sum_prod_type]; simp [Fin.sum_univ_two]; ring
    rw [hsum_exp]; exact hsum0
  · intro q
    have h1 := h4l q; have h2 := h2p q
    rw [abs_le] at h1 h2 ⊢
    omega
  · intro ⟨q1, q2⟩ ⟨t1, t2⟩ hne hadj
    fin_cases q1 <;> fin_cases q2 <;> fin_cases t1 <;> fin_cases t2 <;> simp at hne hadj ⊢
    all_goals first
      | exact hpair_bot
      | exact hpair_left
      | (rw [add_comm]; exact hpair_bot)
      | (rw [add_comm]; exact hpair_left)
      | (have : w (0, 1) + w (1, 1) = -(w (0, 0) + w (1, 0)) := by omega
         rw [this, mul_neg, abs_neg]; exact hpair_bot)
      | (have : w (1, 1) + w (0, 1) = -(w (0, 0) + w (1, 0)) := by omega
         rw [this, mul_neg, abs_neg]; exact hpair_bot)
      | (have : w (1, 0) + w (1, 1) = -(w (0, 0) + w (0, 1)) := by omega
         rw [this, mul_neg, abs_neg]; exact hpair_left)
      | (have : w (1, 1) + w (1, 0) = -(w (0, 0) + w (0, 1)) := by omega
         rw [this, mul_neg, abs_neg]; exact hpair_left)

-- =========================================================================
-- PART 2: Backward direction (closed-form phi0 + dL + dR + 2-parity rounding)
-- =========================================================================

private def rotPt (D : Nat) (pt : Nat × Nat) : Nat × Nat := (pt.2, D - pt.1)

private def rotPtK (D : Nat) : Fin 4 → Nat × Nat → Nat × Nat
  | ⟨0, _⟩, pt => pt
  | ⟨1, _⟩, pt => rotPt D pt
  | ⟨2, _⟩, pt => rotPt D (rotPt D pt)
  | ⟨3, _⟩, pt => rotPt D (rotPt D (rotPt D pt))

private lemma rotPt_bounds {D : Nat} {pt : Nat × Nat} (h1 : pt.1 ≤ D) (h2 : pt.2 ≤ D) :
    (rotPt D pt).1 ≤ D ∧ (rotPt D pt).2 ≤ D := by
  dsimp only [rotPt]; omega

private lemma rotPt_four {D : Nat} {pt : Nat × Nat} (h1 : pt.1 ≤ D) (h2 : pt.2 ≤ D) :
    rotPt D (rotPt D (rotPt D (rotPt D pt))) = pt := by
  rcases pt with ⟨x, y⟩; dsimp only [rotPt] at *; apply Prod.ext <;> dsimp <;> omega

private lemma rotPtK_1 {D x y : Nat} : rotPtK D 1 (x, y) = (y, D - x) := rfl

private lemma rotPtK_2 {D x y : Nat} (_hx : x ≤ D) (_hy : y ≤ D) :
    rotPtK D 2 (x, y) = (D - x, D - y) := rfl

private lemma rotPtK_3 {D x y : Nat} (hx : x ≤ D) (_hy : y ≤ D) :
    rotPtK D 3 (x, y) = (D - y, x) := by
  dsimp only [rotPtK, rotPt]; apply Prod.ext <;> dsimp <;> omega

private lemma rotPt_mesh {l b x y : Nat} (hl : 2 ≤ l) (_hb : 0 < b)
    (hx : x ≤ 2 * (b + l) + b) (_hy : y ≤ 2 * (b + l) + b) (hm : mesh l b x y) :
    mesh l b (rotPt (2 * (b + l) + b) (x, y)).1 (rotPt (2 * (b + l) + b) (x, y)).2 := by
  dsimp only [rotPt, mesh] at hm ⊢
  have hrev : ∀ z : Nat, z ≤ 2 * (b + l) + b → z % (b + l) ≤ b → (2 * (b + l) + b - z) % (b + l) ≤ b := by
    intro z hz hzm
    have hqlt : z / (b + l) < 3 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
    have hq : z / (b + l) ≤ 2 := by omega
    have hmod_eq : z = (b + l) * (z / (b + l)) + z % (b + l) := (Nat.div_add_mod z (b + l)).symm
    have hsub : 2 * (b + l) + b - z = (b - z % (b + l)) + (2 - z / (b + l)) * (b + l) := by
      have : (b + l) * (z / (b + l)) + (2 - z / (b + l)) * (b + l) = 2 * (b + l) := by
        have h1 : z / (b + l) + (2 - z / (b + l)) = 2 := by omega
        calc (b + l) * (z / (b + l)) + (2 - z / (b + l)) * (b + l)
            = (z / (b + l) + (2 - z / (b + l))) * (b + l) := by ring
          _ = 2 * (b + l) := by rw [h1]
      omega
    rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : b - z % (b + l) < b + l)]
    omega
  rcases hm with hx' | hy'
  · right; exact hrev x hx hx'
  · left; exact hy'

-- Unoriented cut edge predicate (4 cuts from the 4 holes to the 4 outer sides)
private def isCutDir (l b : Nat) (u v : Nat × Nat) : Prop :=
  let p := b + l
  let D := 2 * p + b
  (u.1 = b ∧ v.1 = b + 1 ∧ u.2 = v.2 ∧ u.2 ≤ b) ∨
  (u.2 = b ∧ v.2 = b + 1 ∧ u.1 = v.1 ∧ 2 * p ≤ u.1 ∧ u.1 ≤ D) ∨
  (u.1 = 2 * p ∧ v.1 = 2 * p - 1 ∧ u.2 = v.2 ∧ 2 * p ≤ u.2 ∧ u.2 ≤ D) ∨
  (u.2 = 2 * p ∧ v.2 = 2 * p - 1 ∧ u.1 = v.1 ∧ u.1 ≤ b)

private def isCut (l b : Nat) (u v : Nat × Nat) : Prop :=
  isCutDir l b u v ∨ isCutDir l b v u

private lemma isCut_symm {l b : Nat} {u v : Nat × Nat} :
    isCut l b u v ↔ isCut l b v u := by
  dsimp only [isCut]; exact or_comm

private lemma rotPt_isCutDir {l b : Nat} (hl : 2 ≤ l) (hb : 0 < b) {u v : Nat × Nat}
    (hu1 : u.1 ≤ 2 * (b + l) + b) (hu2 : u.2 ≤ 2 * (b + l) + b)
    (hv1 : v.1 ≤ 2 * (b + l) + b) (hv2 : v.2 ≤ 2 * (b + l) + b) :
    isCutDir l b (rotPt (2 * (b + l) + b) u) (rotPt (2 * (b + l) + b) v) ↔ isCutDir l b u v := by
  dsimp only [isCutDir, rotPt]
  constructor <;> rintro (h | h | h | h)
  · right; left; omega
  · right; right; left; omega
  · right; right; right; omega
  · left; omega
  · right; right; right; omega
  · left; omega
  · right; left; omega
  · right; right; left; omega

private lemma rotPt_isCut {l b : Nat} (hl : 2 ≤ l) (hb : 0 < b) {u v : Nat × Nat}
    (hu1 : u.1 ≤ 2 * (b + l) + b) (hu2 : u.2 ≤ 2 * (b + l) + b)
    (hv1 : v.1 ≤ 2 * (b + l) + b) (hv2 : v.2 ≤ 2 * (b + l) + b) :
    isCut l b (rotPt (2 * (b + l) + b) u) (rotPt (2 * (b + l) + b) v) ↔ isCut l b u v := by
  dsimp only [isCut]
  rw [rotPt_isCutDir hl hb hu1 hu2 hv1 hv2, rotPt_isCutDir hl hb hv1 hv2 hu1 hu2]

-- Three 4-line closed-form distance functions on G_cut: phi0, dL, dR (using max for omega!)
private def phi0 (l b : Nat) (pt : Nat × Nat) : Int :=
  let p : Int := b + l
  let x : Int := pt.1
  let y : Int := pt.2
  if x ≤ b ∧ y < 2 * p then (if y ≤ b then min x y else x)
  else if p ≤ y ∧ y ≤ p + b then x
  else if p + b < y then p + max (x - p) (p - x) + (y - (p + b))
  else p + max (x - p) (p - x) + (p - y)

private def dL (l b : Nat) (pt : Nat × Nat) : Int :=
  let p : Int := b + l
  let x : Int := pt.1
  let y : Int := pt.2
  if x ≤ b ∧ y < 2 * p then (b - x) + max (y - b) (b - y)
  else if p ≤ y ∧ y ≤ p + b then (x - b) + (y - b)
  else if p + b < y then p + l + max (x - p) (p - x) + (y - (p + b))
  else 2 * l + max (x - p) (p - x) + (p - y)

private def dR (l b : Nat) (pt : Nat × Nat) : Int :=
  let p : Int := b + l
  let x : Int := pt.1
  let y : Int := pt.2
  if y ≤ b ∧ b < x then (x - (b + 1)) + (b - y)
  else if p ≤ x ∧ x ≤ p + b then (x - (b + 1)) + (y - b)
  else if p + b < x then (if p ≤ y then (x - (b + 1)) + (y - b) else (x - (b + 1)) + l + (p - y))
  else (if p ≤ y then (l - 1) + (p - x) + (y - b) else (2 * l - 1) + (p - x) + (p - y))

-- Helper: unpack mesh condition into explicit coordinate bands!
private lemma mesh_cases {l b x y : Nat} (hl : 2 ≤ l) (hb : 0 < b)
    (hx : x ≤ 2 * (b + l) + b) (hy : y ≤ 2 * (b + l) + b) (hm : mesh l b x y) :
    (x ≤ b ∨ (b + l ≤ x ∧ x ≤ b + l + b) ∨ (2 * (b + l) ≤ x ∧ x ≤ 2 * (b + l) + b)) ∨
    (y ≤ b ∨ (b + l ≤ y ∧ y ≤ b + l + b) ∨ (2 * (b + l) ≤ y ∧ y ≤ 2 * (b + l) + b)) := by
  have h1 : ∀ z : Nat, z ≤ 2 * (b + l) + b → z % (b + l) ≤ b →
      z ≤ b ∨ (b + l ≤ z ∧ z ≤ b + l + b) ∨ (2 * (b + l) ≤ z ∧ z ≤ 2 * (b + l) + b) := by
    intro z hz hzm
    have hdiv := Nat.div_add_mod z (b + l)
    have hqlt : z / (b + l) < 3 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
    generalize z / (b + l) = q at hqlt hdiv
    have hq : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    rcases hq with rfl | rfl | rfl
    · left; omega
    · right; left; omega
    · right; right; omega
  rcases hm with hmx | hmy
  · exact Or.inl (h1 x hx hmx)
  · exact Or.inr (h1 y hy hmy)

private lemma mesh_edge_h {l b x y : Nat} (hl : 2 ≤ l) (hb : 0 < b)
    (hx : x + 1 ≤ 2 * (b + l) + b) (hy : y ≤ 2 * (b + l) + b)
    (hm1 : mesh l b x y) (hm2 : mesh l b (x + 1) y) (hnc : ¬ isCut l b (x, y) (x + 1, y)) :
    (x + 1 ≤ b) ∨
    (b + l ≤ x ∧ x + 1 ≤ b + l + b) ∨
    (2 * (b + l) ≤ x) ∨
    (y ≤ b ∧ b < x) ∨
    (b + l ≤ y ∧ y ≤ b + l + b) ∨
    (2 * (b + l) ≤ y ∧ x + 1 < 2 * (b + l)) := by
  have h1 := mesh_cases hl hb (by omega) hy hm1
  have h2 := mesh_cases hl hb hx hy hm2
  dsimp only [isCut, isCutDir] at hnc
  rcases h1 with (hx1 | hx1 | hx1) | (hy1 | hy1 | hy1)
  · rcases h2 with (hx2 | hx2 | hx2) | (hy2 | hy2 | hy2)
    · exact Or.inl hx2
    · omega
    · omega
    · by_cases hxb : x < b
      · exact Or.inl (by omega)
      · exfalso; apply hnc; left; left; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hy2))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hy2.1, by omega⟩))))
  · rcases h2 with (hx2 | hx2 | hx2) | (hy2 | hy2 | hy2)
    · omega
    · exact Or.inr (Or.inl ⟨hx1.1, hx2.2⟩)
    · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hy2, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hy2))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hy2.1, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inl hx1.1))
  · by_cases hxb : x < b
    · exact Or.inl (by omega)
    · by_cases hxbe : x = b
      · exfalso; apply hnc; left; left; omega
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hy1, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hy1))))
  · by_cases hx2p : 2 * (b + l) ≤ x
    · exact Or.inr (Or.inr (Or.inl hx2p))
    · by_cases hxe : x + 1 = 2 * (b + l)
      · exfalso; apply hnc; right; right; right; left; omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hy1.1, by omega⟩))))

private lemma mesh_edge_v {l b x y : Nat} (hl : 2 ≤ l) (hb : 0 < b)
    (hx : x ≤ 2 * (b + l) + b) (hy : y + 1 ≤ 2 * (b + l) + b)
    (hm1 : mesh l b x y) (hm2 : mesh l b x (y + 1)) (hnc : ¬ isCut l b (x, y) (x, y + 1)) :
    (y + 1 ≤ b) ∨
    (b + l ≤ y ∧ y + 1 ≤ b + l + b) ∨
    (2 * (b + l) ≤ y) ∨
    (x ≤ b ∧ y + 1 < 2 * (b + l)) ∨
    (b + l ≤ x ∧ x ≤ b + l + b) ∨
    (2 * (b + l) ≤ x ∧ b < y) := by
  have h1 := mesh_cases hl hb hx (by omega) hm1
  have h2 := mesh_cases hl hb hx hy hm2
  dsimp only [isCut, isCutDir] at hnc
  rcases h1 with (hx1 | hx1 | hx1) | (hy1 | hy1 | hy1)
  · by_cases hy2p : 2 * (b + l) ≤ y
    · exact Or.inr (Or.inr (Or.inl hy2p))
    · by_cases hye : y + 1 = 2 * (b + l)
      · exfalso; apply hnc; right; right; right; right; omega
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx1, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx1))))
  · by_cases hyb : y < b
    · exact Or.inl (by omega)
    · by_cases hybe : y = b
      · exfalso; apply hnc; left; right; left; omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx1.1, by omega⟩))))
  · rcases h2 with (hx2 | hx2 | hx2) | (hy2 | hy2 | hy2)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx2, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx2))))
    · by_cases hyb : y < b
      · exact Or.inl (by omega)
      · exfalso; apply hnc; left; right; left; omega
    · exact Or.inl hy2
    · omega
    · omega
  · rcases h2 with (hx2 | hx2 | hx2) | (hy2 | hy2 | hy2)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx2, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx2))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx2.1, by omega⟩))))
    · omega
    · exact Or.inr (Or.inl ⟨hy1.1, hy2.2⟩)
    · omega
  · exact Or.inr (Or.inr (Or.inl hy1.1))

private lemma lip_of_hv {l b : Nat} {g : Nat × Nat → Int}
    (hh : ∀ x y, x + 1 ≤ 2 * (b + l) + b → y ≤ 2 * (b + l) + b →
      mesh l b x y → mesh l b (x + 1) y → ¬ isCut l b (x, y) (x + 1, y) →
      |g (x, y) - g (x + 1, y)| ≤ 1)
    (hv : ∀ x y, x ≤ 2 * (b + l) + b → y + 1 ≤ 2 * (b + l) + b →
      mesh l b x y → mesh l b x (y + 1) → ¬ isCut l b (x, y) (x, y + 1) →
      |g (x, y) - g (x, y + 1)| ≤ 1)
    {u v : Nat × Nat}
    (hu1 : u.1 ≤ 2 * (b + l) + b) (hu2 : u.2 ≤ 2 * (b + l) + b)
    (hv1 : v.1 ≤ 2 * (b + l) + b) (hv2 : v.2 ≤ 2 * (b + l) + b)
    (hum : mesh l b u.1 u.2) (hvm : mesh l b v.1 v.2)
    (hadj : (u.1 + 1 = v.1 ∧ u.2 = v.2) ∨ (v.1 + 1 = u.1 ∧ u.2 = v.2) ∨
            (u.2 + 1 = v.2 ∧ u.1 = v.1) ∨ (v.2 + 1 = u.2 ∧ u.1 = v.1))
    (hnc : ¬ isCut l b u v) :
    |g u - g v| ≤ 1 := by
  rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  dsimp only at hu1 hu2 hv1 hv2 hum hvm hadj
  rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hh ux uy hv1 hu2 hum hvm hnc
  · rw [abs_sub_comm]; exact hh vx uy hu1 hu2 hvm hum (fun h => hnc (isCut_symm.mpr h))
  · exact hv ux uy hu1 hv2 hum hvm hnc
  · rw [abs_sub_comm]; exact hv ux vy hu1 hu2 hvm hum (fun h => hnc (isCut_symm.mpr h))

private lemma phi0_lip {l b : Nat} (hl : 2 ≤ l) (hb : 0 < b) {u v : Nat × Nat}
    (hu1 : u.1 ≤ 2 * (b + l) + b) (hu2 : u.2 ≤ 2 * (b + l) + b)
    (hv1 : v.1 ≤ 2 * (b + l) + b) (hv2 : v.2 ≤ 2 * (b + l) + b)
    (hum : mesh l b u.1 u.2) (hvm : mesh l b v.1 v.2)
    (hadj : (u.1 + 1 = v.1 ∧ u.2 = v.2) ∨ (v.1 + 1 = u.1 ∧ u.2 = v.2) ∨
            (u.2 + 1 = v.2 ∧ u.1 = v.1) ∨ (v.2 + 1 = u.2 ∧ u.1 = v.1))
    (hnc : ¬ isCut l b u v) :
    |phi0 l b u - phi0 l b v| ≤ 1 := by
  refine lip_of_hv ?_ ?_ hu1 hu2 hv1 hv2 hum hvm hadj hnc
  · intro x y hx hy hm1 hm2 hcut
    have hc := mesh_edge_h hl hb hx hy hm1 hm2 hcut
    clear hm1 hm2 hcut
    dsimp only [phi0]; rw [abs_le]
    rcases hc with h | h | h | h | h | h <;> split_ifs <;> omega
  · intro x y hx hy hm1 hm2 hcut
    have hc := mesh_edge_v hl hb hx hy hm1 hm2 hcut
    clear hm1 hm2 hcut
    dsimp only [phi0]; rw [abs_le]
    rcases hc with h | h | h | h | h | h <;> split_ifs <;> omega

private lemma dL_lip {l b : Nat} (hl : 2 ≤ l) (hb : 0 < b) {u v : Nat × Nat}
    (hu1 : u.1 ≤ 2 * (b + l) + b) (hu2 : u.2 ≤ 2 * (b + l) + b)
    (hv1 : v.1 ≤ 2 * (b + l) + b) (hv2 : v.2 ≤ 2 * (b + l) + b)
    (hum : mesh l b u.1 u.2) (hvm : mesh l b v.1 v.2)
    (hadj : (u.1 + 1 = v.1 ∧ u.2 = v.2) ∨ (v.1 + 1 = u.1 ∧ u.2 = v.2) ∨
            (u.2 + 1 = v.2 ∧ u.1 = v.1) ∨ (v.2 + 1 = u.2 ∧ u.1 = v.1))
    (hnc : ¬ isCut l b u v) :
    |dL l b u - dL l b v| ≤ 1 := by
  refine lip_of_hv ?_ ?_ hu1 hu2 hv1 hv2 hum hvm hadj hnc
  · intro x y hx hy hm1 hm2 hcut
    have hc := mesh_edge_h hl hb hx hy hm1 hm2 hcut
    clear hm1 hm2 hcut
    dsimp only [dL]; rw [abs_le]
    rcases hc with h | h | h | h | h | h <;> split_ifs <;> omega
  · intro x y hx hy hm1 hm2 hcut
    have hc := mesh_edge_v hl hb hx hy hm1 hm2 hcut
    clear hm1 hm2 hcut
    dsimp only [dL]; rw [abs_le]
    rcases hc with h | h | h | h | h | h <;> split_ifs <;> omega

private lemma dR_eq_ge_p {l b x y : Nat} (hl : 2 ≤ l) (hb : 0 < b) (hyp : b + l ≤ y) :
    dR l b (x, y) = (l - 1 : Int) + max ((x : Int) - (b + l)) ((b + l : Int) - x) + ((y : Int) - b) := by
  dsimp only [dR]; split_ifs <;> omega

private lemma dR_lip_h {l b x y : Nat} (hl : 2 ≤ l) (hb : 0 < b)
    (hx : x + 1 ≤ 2 * (b + l) + b) (hy : y ≤ 2 * (b + l) + b)
    (hm1 : mesh l b x y) (hm2 : mesh l b (x + 1) y) (hnc : ¬ isCut l b (x, y) (x + 1, y)) :
    |dR l b (x, y) - dR l b (x + 1, y)| ≤ 1 := by
  by_cases hyp : b + l ≤ y
  · rw [dR_eq_ge_p hl hb hyp, dR_eq_ge_p hl hb hyp, abs_le]; omega
  · have hc := mesh_edge_h hl hb hx hy hm1 hm2 hnc
    clear hm1 hm2 hnc
    rw [abs_le]
    by_cases hyb : y ≤ b
    · have h1 : x + 1 ≤ b ∨ b < x := by rcases hc with h | h | h | h | h | h <;> omega
      rcases h1 with hxb | hxb
      · have e1 : dR l b (x, y) = (2 * l - 1) + ((b + l : Int) - x) + ((b + l : Int) - y) := by dsimp [dR]; split_ifs <;> omega
        have e2 : dR l b (x + 1, y) = (2 * l - 1) + ((b + l : Int) - (x + 1 : Nat)) + ((b + l : Int) - y) := by dsimp [dR]; split_ifs <;> omega
        rw [e1, e2]; omega
      · have e1 : dR l b (x, y) = ((x : Int) - (b + 1)) + ((b : Int) - y) := by dsimp [dR]; split_ifs <;> omega
        have e2 : dR l b (x + 1, y) = (((x + 1 : Nat) : Int) - (b + 1)) + ((b : Int) - y) := by dsimp [dR]; split_ifs <;> omega
        rw [e1, e2]; omega
    · have h1 : (x + 1 ≤ b) ∨ (b + l ≤ x ∧ x + 1 ≤ b + l + b) ∨ (2 * (b + l) ≤ x) := by
        rcases hc with h | h | h | h | h | h <;> omega
      rcases h1 with hxb | ⟨hx1, hx2⟩ | hx2p
      · have e1 : dR l b (x, y) = (2 * l - 1) + ((b + l : Int) - x) + ((b + l : Int) - y) := by dsimp [dR]; split_ifs <;> omega
        have e2 : dR l b (x + 1, y) = (2 * l - 1) + ((b + l : Int) - (x + 1 : Nat)) + ((b + l : Int) - y) := by dsimp [dR]; split_ifs <;> omega
        rw [e1, e2]; omega
      · have e1 : dR l b (x, y) = ((x : Int) - (b + 1)) + ((y : Int) - b) := by dsimp [dR]; split_ifs <;> omega
        have e2 : dR l b (x + 1, y) = (((x + 1 : Nat) : Int) - (b + 1)) + ((y : Int) - b) := by dsimp [dR]; split_ifs <;> omega
        rw [e1, e2]; omega
      · have e1 : dR l b (x, y) = ((x : Int) - (b + 1)) + l + ((b + l : Int) - y) := by dsimp [dR]; split_ifs <;> omega
        have e2 : dR l b (x + 1, y) = (((x + 1 : Nat) : Int) - (b + 1)) + l + ((b + l : Int) - y) := by dsimp [dR]; split_ifs <;> omega
        rw [e1, e2]; omega

private lemma dR_lip_v {l b x y : Nat} (hl : 2 ≤ l) (hb : 0 < b)
    (hx : x ≤ 2 * (b + l) + b) (hy : y + 1 ≤ 2 * (b + l) + b)
    (hm1 : mesh l b x y) (hm2 : mesh l b x (y + 1)) (hnc : ¬ isCut l b (x, y) (x, y + 1)) :
    |dR l b (x, y) - dR l b (x, y + 1)| ≤ 1 := by
  have hc := mesh_edge_v hl hb hx hy hm1 hm2 hnc
  clear hm1 hm2 hnc
  rw [abs_le]
  by_cases hyp : b + l ≤ y
  · rw [dR_eq_ge_p hl hb hyp, dR_eq_ge_p hl hb (by omega)]; omega
  · by_cases hxb : x ≤ b
    · have e1 : dR l b (x, y) = (2 * l - 1) + ((b + l : Int) - x) + ((b + l : Int) - y) := by dsimp [dR]; split_ifs <;> omega
      by_cases hyp1 : b + l ≤ y + 1
      · rw [e1, dR_eq_ge_p hl hb hyp1]; omega
      · have e2 : dR l b (x, y + 1) = (2 * l - 1) + ((b + l : Int) - x) + ((b + l : Int) - (y + 1 : Nat)) := by dsimp [dR]; split_ifs <;> omega
        rw [e1, e2]; omega
    · by_cases hxp : b + l ≤ x
      · by_cases hxpb : x ≤ b + l + b
        · have e1 : dR l b (x, y) = ((x : Int) - (b + 1)) + max ((b : Int) - y) ((y : Int) - b) := by dsimp [dR]; split_ifs <;> omega
          have e2 : dR l b (x, y + 1) = ((x : Int) - (b + 1)) + max ((b : Int) - (y + 1 : Nat)) (((y + 1 : Nat) : Int) - b) := by dsimp [dR]; split_ifs <;> omega
          rw [e1, e2]; omega
        · have h1 : y + 1 ≤ b ∨ b < y := by rcases hc with h | h | h | h | h | h <;> omega
          rcases h1 with hyb | hyb
          · have e1 : dR l b (x, y) = ((x : Int) - (b + 1)) + ((b : Int) - y) := by dsimp [dR]; split_ifs <;> omega
            have e2 : dR l b (x, y + 1) = ((x : Int) - (b + 1)) + ((b : Int) - (y + 1 : Nat)) := by dsimp [dR]; split_ifs <;> omega
            rw [e1, e2]; omega
          · have e1 : dR l b (x, y) = ((x : Int) - (b + 1)) + l + ((b + l : Int) - y) := by dsimp [dR]; split_ifs <;> omega
            by_cases hyp1 : b + l ≤ y + 1
            · rw [e1, dR_eq_ge_p hl hb hyp1]; omega
            · have e2 : dR l b (x, y + 1) = ((x : Int) - (b + 1)) + l + ((b + l : Int) - (y + 1 : Nat)) := by dsimp [dR]; split_ifs <;> omega
              rw [e1, e2]; omega
      · have hyb : y + 1 ≤ b := by rcases hc with h | h | h | h | h | h <;> omega
        have e1 : dR l b (x, y) = ((x : Int) - (b + 1)) + ((b : Int) - y) := by dsimp [dR]; split_ifs <;> omega
        have e2 : dR l b (x, y + 1) = ((x : Int) - (b + 1)) + ((b : Int) - (y + 1 : Nat)) := by dsimp [dR]; split_ifs <;> omega
        rw [e1, e2]; omega

private lemma dR_lip {l b : Nat} (hl : 2 ≤ l) (hb : 0 < b) {u v : Nat × Nat}
    (hu1 : u.1 ≤ 2 * (b + l) + b) (hu2 : u.2 ≤ 2 * (b + l) + b)
    (hv1 : v.1 ≤ 2 * (b + l) + b) (hv2 : v.2 ≤ 2 * (b + l) + b)
    (hum : mesh l b u.1 u.2) (hvm : mesh l b v.1 v.2)
    (hadj : (u.1 + 1 = v.1 ∧ u.2 = v.2) ∨ (v.1 + 1 = u.1 ∧ u.2 = v.2) ∨
            (u.2 + 1 = v.2 ∧ u.1 = v.1) ∨ (v.2 + 1 = u.2 ∧ u.1 = v.1))
    (hnc : ¬ isCut l b u v) :
    |dR l b u - dR l b v| ≤ 1 :=
  lip_of_hv (fun _ _ hx hy hm1 hm2 hcut => dR_lip_h hl hb hx hy hm1 hm2 hcut)
            (fun _ _ hx hy hm1 hm2 hcut => dR_lip_v hl hb hx hy hm1 hm2 hcut)
            hu1 hu2 hv1 hv2 hum hvm hadj hnc

-- Windings / offsets / potential definitions
private def validW (l b : Nat) (w : Fin 2 × Fin 2 → Int) : Prop :=
  let p := b + l
  let D := 2 * p + b
  w (0, 0) + w (1, 0) + w (0, 1) + w (1, 1) = 0 ∧
  |6 * w (0, 0)| ≤ min (4 * l : Int) (2 * p) ∧
  |6 * w (1, 0)| ≤ min (4 * l : Int) (2 * p) ∧
  |6 * w (1, 1)| ≤ min (4 * l : Int) (2 * p) ∧
  |6 * w (0, 1)| ≤ min (4 * l : Int) (2 * p) ∧
  |6 * (w (0, 0) + w (1, 0))| ≤ (2 * (D / 2) : Nat) ∧
  |6 * (w (0, 0) + w (0, 1))| ≤ (2 * (D / 2) : Nat)

private def rotW (w : Fin 2 × Fin 2 → Int) : Fin 2 × Fin 2 → Int
  | (⟨0, _⟩, ⟨0, _⟩) => w (1, 0)
  | (⟨1, _⟩, ⟨0, _⟩) => w (1, 1)
  | (⟨1, _⟩, ⟨1, _⟩) => w (0, 1)
  | (⟨0, _⟩, ⟨1, _⟩) => w (0, 0)

private lemma validW_rotW {l b : Nat} {w : Fin 2 × Fin 2 → Int} (hw : validW l b w) :
    validW l b (rotW w) := by
  rcases hw with ⟨hs, h00, h10, h11, h01, hp1, hp2⟩
  dsimp only [validW, rotW]
  refine ⟨by omega, h10, h11, h01, h00, ?_, ?_⟩
  · have : w (1, 0) + w (1, 1) = -(w (0, 0) + w (0, 1)) := by omega
    rw [this, mul_neg, abs_neg]; exact hp2
  · rw [add_comm]; exact hp1

private def Oof (w : Fin 2 × Fin 2 → Int) : Fin 4 → Int
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => -6 * w (0, 0)
  | ⟨2, _⟩ => -6 * (w (0, 0) + w (1, 0))
  | ⟨3, _⟩ => 6 * w (0, 1)

private def wOf (w : Fin 2 × Fin 2 → Int) : Fin 4 → Int
  | ⟨0, _⟩ => w (0, 0)
  | ⟨1, _⟩ => w (1, 0)
  | ⟨2, _⟩ => w (1, 1)
  | ⟨3, _⟩ => w (0, 1)

private def cornerU (l b : Nat) : Fin 4 → Nat × Nat
  | ⟨0, _⟩ => (b, b)
  | ⟨1, _⟩ => (2 * (b + l), b)
  | ⟨2, _⟩ => (2 * (b + l), 2 * (b + l))
  | ⟨3, _⟩ => (b, 2 * (b + l))

private def cornerV (l b : Nat) : Fin 4 → Nat × Nat
  | ⟨0, _⟩ => (b + 1, b)
  | ⟨1, _⟩ => (2 * (b + l), b + 1)
  | ⟨2, _⟩ => (2 * (b + l) - 1, 2 * (b + l))
  | ⟨3, _⟩ => (b, 2 * (b + l) - 1)

private def h0Pot (l b : Nat) (w : Fin 2 × Fin 2 → Int) (pt : Nat × Nat) : Int :=
  let D := 2 * (b + l) + b
  min (min (Oof w 0 + phi0 l b (rotPtK D 0 pt)) (Oof w 1 + phi0 l b (rotPtK D 1 pt)))
      (min (Oof w 2 + phi0 l b (rotPtK D 2 pt)) (Oof w 3 + phi0 l b (rotPtK D 3 pt)))

private def hPot (l b : Nat) (w : Fin 2 × Fin 2 → Int) (pt : Nat × Nat) : Int :=
  let D := 2 * (b + l) + b
  let cR : Fin 4 → Int := fun k => h0Pot l b w (cornerU l b k) + 1 - 6 * wOf w k + dR l b (rotPtK D k pt)
  let cL : Fin 4 → Int := fun k => h0Pot l b w (cornerV l b k) + 1 + 6 * wOf w k + dL l b (rotPtK D k pt)
  min (h0Pot l b w pt)
    (min (min (min (cR 0) (cR 1)) (min (cR 2) (cR 3)))
         (min (min (cL 0) (cL 1)) (min (cL 2) (cL 3))))

private lemma min4_perm (a b c d : Int) :
    min (min b c) (min d a) = min (min a b) (min c d) := by omega

private lemma min_add_const (a b c : Int) :
    min (a + c) (b + c) = min a b + c := by omega

private lemma abs_min_sub_min_le {a1 a2 b1 b2 : Int} (h1 : |a1 - b1| ≤ 1) (h2 : |a2 - b2| ≤ 1) :
    |min a1 a2 - min b1 b2| ≤ 1 := by
  rw [abs_le] at h1 h2 ⊢; omega

private lemma abs_add_const_sub {c a b : Int} (h : |a - b| ≤ 1) :
    |(c + a) - (c + b)| ≤ 1 := by
  rw [abs_le] at h ⊢; omega

private lemma h0Pot_rot {l b : Nat} {w : Fin 2 × Fin 2 → Int} (hs : w (0, 0) + w (1, 0) + w (0, 1) + w (1, 1) = 0)
    {pt : Nat × Nat} (h1 : pt.1 ≤ 2 * (b + l) + b) (h2 : pt.2 ≤ 2 * (b + l) + b) :
    h0Pot l b (rotW w) (rotPt (2 * (b + l) + b) pt) = h0Pot l b w pt + 6 * w (0, 0) := by
  dsimp only [h0Pot, rotPtK, Oof, rotW]
  have h4 := rotPt_four h1 h2
  rw [h4]
  omega

private lemma hPot_rot {l b : Nat} (hl : 2 ≤ l) (hb : 0 < b)
    {w : Fin 2 × Fin 2 → Int} (hs : w (0, 0) + w (1, 0) + w (0, 1) + w (1, 1) = 0)
    {pt : Nat × Nat} (h1 : pt.1 ≤ 2 * (b + l) + b) (h2 : pt.2 ≤ 2 * (b + l) + b) :
    hPot l b (rotW w) (rotPt (2 * (b + l) + b) pt) = hPot l b w pt + 6 * w (0, 0) := by
  let D := 2 * (b + l) + b
  have hu0 : rotPt D (cornerU l b 1) = cornerU l b 0 := by
    change rotPt D (2 * (b + l), b) = (b, b); dsimp [rotPt, D]; apply Prod.ext <;> dsimp <;> omega
  have hu1 : rotPt D (cornerU l b 2) = cornerU l b 1 := by
    change rotPt D (2 * (b + l), 2 * (b + l)) = (2 * (b + l), b); dsimp [rotPt, D]; apply Prod.ext <;> dsimp <;> omega
  have hu2 : rotPt D (cornerU l b 3) = cornerU l b 2 := by
    change rotPt D (b, 2 * (b + l)) = (2 * (b + l), 2 * (b + l)); dsimp [rotPt, D]; apply Prod.ext <;> dsimp <;> omega
  have hu3 : rotPt D (cornerU l b 0) = cornerU l b 3 := by
    change rotPt D (b, b) = (b, 2 * (b + l)); dsimp [rotPt, D]; apply Prod.ext <;> dsimp <;> omega
  have hv0 : rotPt D (cornerV l b 1) = cornerV l b 0 := by
    change rotPt D (2 * (b + l), b + 1) = (b + 1, b); dsimp [rotPt, D]; apply Prod.ext <;> dsimp <;> omega
  have hv1 : rotPt D (cornerV l b 2) = cornerV l b 1 := by
    change rotPt D (2 * (b + l) - 1, 2 * (b + l)) = (2 * (b + l), b + 1); dsimp [rotPt, D]; apply Prod.ext <;> dsimp <;> omega
  have hv2 : rotPt D (cornerV l b 3) = cornerV l b 2 := by
    change rotPt D (b, 2 * (b + l) - 1) = (2 * (b + l) - 1, 2 * (b + l)); dsimp [rotPt, D]; apply Prod.ext <;> dsimp <;> omega
  have hv3 : rotPt D (cornerV l b 0) = cornerV l b 3 := by
    change rotPt D (b + 1, b) = (b, 2 * (b + l) - 1); dsimp [rotPt, D]; apply Prod.ext <;> dsimp <;> omega
  have h0u0 : h0Pot l b (rotW w) (cornerU l b 0) = h0Pot l b w (cornerU l b 1) + 6 * w (0, 0) := by
    rw [← hu0]; exact h0Pot_rot hs (by change 2 * (b + l) ≤ D; omega) (by change b ≤ D; omega)
  have h0u1 : h0Pot l b (rotW w) (cornerU l b 1) = h0Pot l b w (cornerU l b 2) + 6 * w (0, 0) := by
    rw [← hu1]; exact h0Pot_rot hs (by change 2 * (b + l) ≤ D; omega) (by change 2 * (b + l) ≤ D; omega)
  have h0u2 : h0Pot l b (rotW w) (cornerU l b 2) = h0Pot l b w (cornerU l b 3) + 6 * w (0, 0) := by
    rw [← hu2]; exact h0Pot_rot hs (by change b ≤ D; omega) (by change 2 * (b + l) ≤ D; omega)
  have h0u3 : h0Pot l b (rotW w) (cornerU l b 3) = h0Pot l b w (cornerU l b 0) + 6 * w (0, 0) := by
    rw [← hu3]; exact h0Pot_rot hs (by change b ≤ D; omega) (by change b ≤ D; omega)
  have h0v0 : h0Pot l b (rotW w) (cornerV l b 0) = h0Pot l b w (cornerV l b 1) + 6 * w (0, 0) := by
    rw [← hv0]; exact h0Pot_rot hs (by change 2 * (b + l) ≤ D; omega) (by change b + 1 ≤ D; omega)
  have h0v1 : h0Pot l b (rotW w) (cornerV l b 1) = h0Pot l b w (cornerV l b 2) + 6 * w (0, 0) := by
    rw [← hv1]; exact h0Pot_rot hs (by change 2 * (b + l) - 1 ≤ D; omega) (by change 2 * (b + l) ≤ D; omega)
  have h0v2 : h0Pot l b (rotW w) (cornerV l b 2) = h0Pot l b w (cornerV l b 3) + 6 * w (0, 0) := by
    rw [← hv2]; exact h0Pot_rot hs (by change b ≤ D; omega) (by change 2 * (b + l) - 1 ≤ D; omega)
  have h0v3 : h0Pot l b (rotW w) (cornerV l b 3) = h0Pot l b w (cornerV l b 0) + 6 * w (0, 0) := by
    rw [← hv3]; exact h0Pot_rot hs (by change b + 1 ≤ D; omega) (by change b ≤ D; omega)
  have h0pt := h0Pot_rot hs h1 h2
  have h4 := rotPt_four h1 h2
  dsimp only [hPot, rotPtK, wOf, rotW]
  rw [h0pt, h0u0, h0u1, h0u2, h0u3, h0v0, h0v1, h0v2, h0v3, h4]
  have hr : ∀ a b c d s : Int,
      min (min (b + s) (c + s)) (min (d + s) (a + s)) = min (min a b) (min c d) + s := by
    intro a b c d s; rw [min_add_const, min_add_const, min_add_const, min4_perm]
  have hrR :
      min (min (h0Pot l b w (cornerU l b 1) + 6 * w (0, 0) + 1 - 6 * w (1, 0) + dR l b (rotPt D pt))
               (h0Pot l b w (cornerU l b 2) + 6 * w (0, 0) + 1 - 6 * w (1, 1) + dR l b (rotPt D (rotPt D pt))))
          (min (h0Pot l b w (cornerU l b 3) + 6 * w (0, 0) + 1 - 6 * w (0, 1) + dR l b (rotPt D (rotPt D (rotPt D pt))))
               (h0Pot l b w (cornerU l b 0) + 6 * w (0, 0) + 1 - 6 * w (0, 0) + dR l b pt)) =
      min (min (h0Pot l b w (cornerU l b 0) + 1 - 6 * w (0, 0) + dR l b pt)
               (h0Pot l b w (cornerU l b 1) + 1 - 6 * w (1, 0) + dR l b (rotPt D pt)))
          (min (h0Pot l b w (cornerU l b 2) + 1 - 6 * w (1, 1) + dR l b (rotPt D (rotPt D pt)))
               (h0Pot l b w (cornerU l b 3) + 1 - 6 * w (0, 1) + dR l b (rotPt D (rotPt D (rotPt D pt))))) + 6 * w (0, 0) := by
    have e0 : h0Pot l b w (cornerU l b 1) + 6 * w (0, 0) + 1 - 6 * w (1, 0) + dR l b (rotPt D pt) =
              (h0Pot l b w (cornerU l b 1) + 1 - 6 * w (1, 0) + dR l b (rotPt D pt)) + 6 * w (0, 0) := by ring
    have e1 : h0Pot l b w (cornerU l b 2) + 6 * w (0, 0) + 1 - 6 * w (1, 1) + dR l b (rotPt D (rotPt D pt)) =
              (h0Pot l b w (cornerU l b 2) + 1 - 6 * w (1, 1) + dR l b (rotPt D (rotPt D pt))) + 6 * w (0, 0) := by ring
    have e2 : h0Pot l b w (cornerU l b 3) + 6 * w (0, 0) + 1 - 6 * w (0, 1) + dR l b (rotPt D (rotPt D (rotPt D pt))) =
              (h0Pot l b w (cornerU l b 3) + 1 - 6 * w (0, 1) + dR l b (rotPt D (rotPt D (rotPt D pt)))) + 6 * w (0, 0) := by ring
    have e3 : h0Pot l b w (cornerU l b 0) + 6 * w (0, 0) + 1 - 6 * w (0, 0) + dR l b pt =
              (h0Pot l b w (cornerU l b 0) + 1 - 6 * w (0, 0) + dR l b pt) + 6 * w (0, 0) := by ring
    rw [e0, e1, e2, e3]; exact hr _ _ _ _ _
  have hrL :
      min (min (h0Pot l b w (cornerV l b 1) + 6 * w (0, 0) + 1 + 6 * w (1, 0) + dL l b (rotPt D pt))
               (h0Pot l b w (cornerV l b 2) + 6 * w (0, 0) + 1 + 6 * w (1, 1) + dL l b (rotPt D (rotPt D pt))))
          (min (h0Pot l b w (cornerV l b 3) + 6 * w (0, 0) + 1 + 6 * w (0, 1) + dL l b (rotPt D (rotPt D (rotPt D pt))))
               (h0Pot l b w (cornerV l b 0) + 6 * w (0, 0) + 1 + 6 * w (0, 0) + dL l b pt)) =
      min (min (h0Pot l b w (cornerV l b 0) + 1 + 6 * w (0, 0) + dL l b pt)
               (h0Pot l b w (cornerV l b 1) + 1 + 6 * w (1, 0) + dL l b (rotPt D pt)))
          (min (h0Pot l b w (cornerV l b 2) + 1 + 6 * w (1, 1) + dL l b (rotPt D (rotPt D pt)))
               (h0Pot l b w (cornerV l b 3) + 1 + 6 * w (0, 1) + dL l b (rotPt D (rotPt D (rotPt D pt))))) + 6 * w (0, 0) := by
    have e0 : h0Pot l b w (cornerV l b 1) + 6 * w (0, 0) + 1 + 6 * w (1, 0) + dL l b (rotPt D pt) =
              (h0Pot l b w (cornerV l b 1) + 1 + 6 * w (1, 0) + dL l b (rotPt D pt)) + 6 * w (0, 0) := by ring
    have e1 : h0Pot l b w (cornerV l b 2) + 6 * w (0, 0) + 1 + 6 * w (1, 1) + dL l b (rotPt D (rotPt D pt)) =
              (h0Pot l b w (cornerV l b 2) + 1 + 6 * w (1, 1) + dL l b (rotPt D (rotPt D pt))) + 6 * w (0, 0) := by ring
    have e2 : h0Pot l b w (cornerV l b 3) + 6 * w (0, 0) + 1 + 6 * w (0, 1) + dL l b (rotPt D (rotPt D (rotPt D pt))) =
              (h0Pot l b w (cornerV l b 3) + 1 + 6 * w (0, 1) + dL l b (rotPt D (rotPt D (rotPt D pt)))) + 6 * w (0, 0) := by ring
    have e3 : h0Pot l b w (cornerV l b 0) + 6 * w (0, 0) + 1 + 6 * w (0, 0) + dL l b pt =
              (h0Pot l b w (cornerV l b 0) + 1 + 6 * w (0, 0) + dL l b pt) + 6 * w (0, 0) := by ring
    rw [e0, e1, e2, e3]; exact hr _ _ _ _ _
  change min (h0Pot l b w pt + 6 * w (0, 0)) (min _ _) = _
  rw [hrR, hrL, min_add_const, min_add_const]

-- 1-Lipschitz of h0Pot and hPot on every non-cut edge of mesh!
private lemma rotPt_adj {D : Nat} {u v : Nat × Nat}
    (hu1 : u.1 ≤ D) (_hu2 : u.2 ≤ D) (hv1 : v.1 ≤ D) (_hv2 : v.2 ≤ D)
    (hadj : (u.1 + 1 = v.1 ∧ u.2 = v.2) ∨ (v.1 + 1 = u.1 ∧ u.2 = v.2) ∨
            (u.2 + 1 = v.2 ∧ u.1 = v.1) ∨ (v.2 + 1 = u.2 ∧ u.1 = v.1)) :
    let u' := rotPt D u; let v' := rotPt D v
    (u'.1 + 1 = v'.1 ∧ u'.2 = v'.2) ∨ (v'.1 + 1 = u'.1 ∧ u'.2 = v'.2) ∨
    (u'.2 + 1 = v'.2 ∧ u'.1 = v'.1) ∨ (v'.2 + 1 = u'.2 ∧ u'.1 = v'.1) := by
  dsimp only [rotPt]; omega

private lemma h0Pot_lip {l b : Nat} (hl : 2 ≤ l) (hb : 0 < b) (w : Fin 2 × Fin 2 → Int)
    {u v : Nat × Nat}
    (hu1 : u.1 ≤ 2 * (b + l) + b) (hu2 : u.2 ≤ 2 * (b + l) + b)
    (hv1 : v.1 ≤ 2 * (b + l) + b) (hv2 : v.2 ≤ 2 * (b + l) + b)
    (hum : mesh l b u.1 u.2) (hvm : mesh l b v.1 v.2)
    (hadj : (u.1 + 1 = v.1 ∧ u.2 = v.2) ∨ (v.1 + 1 = u.1 ∧ u.2 = v.2) ∨
            (u.2 + 1 = v.2 ∧ u.1 = v.1) ∨ (v.2 + 1 = u.2 ∧ u.1 = v.1))
    (hnc : ¬ isCut l b u v) :
    |h0Pot l b w u - h0Pot l b w v| ≤ 1 := by
  let D := 2 * (b + l) + b
  have hr1u := rotPt_bounds hu1 hu2; have hr1v := rotPt_bounds hv1 hv2
  have hr2u := rotPt_bounds hr1u.1 hr1u.2; have hr2v := rotPt_bounds hr1v.1 hr1v.2
  have hr3u := rotPt_bounds hr2u.1 hr2u.2; have hr3v := rotPt_bounds hr2v.1 hr2v.2
  have hm1u := rotPt_mesh hl hb hu1 hu2 hum; have hm1v := rotPt_mesh hl hb hv1 hv2 hvm
  have hm2u := rotPt_mesh hl hb hr1u.1 hr1u.2 hm1u; have hm2v := rotPt_mesh hl hb hr1v.1 hr1v.2 hm1v
  have hm3u := rotPt_mesh hl hb hr2u.1 hr2u.2 hm2u; have hm3v := rotPt_mesh hl hb hr2v.1 hr2v.2 hm2v
  have ha1 := rotPt_adj hu1 hu2 hv1 hv2 hadj
  have ha2 := rotPt_adj hr1u.1 hr1u.2 hr1v.1 hr1v.2 ha1
  have ha3 := rotPt_adj hr2u.1 hr2u.2 hr2v.1 hr2v.2 ha2
  have hc1 : ¬ isCut l b (rotPt D u) (rotPt D v) := by rwa [rotPt_isCut hl hb hu1 hu2 hv1 hv2]
  have hc2 : ¬ isCut l b (rotPt D (rotPt D u)) (rotPt D (rotPt D v)) := by rwa [rotPt_isCut hl hb hr1u.1 hr1u.2 hr1v.1 hr1v.2]
  have hc3 : ¬ isCut l b (rotPt D (rotPt D (rotPt D u))) (rotPt D (rotPt D (rotPt D v))) := by rwa [rotPt_isCut hl hb hr2u.1 hr2u.2 hr2v.1 hr2v.2]
  have hp0 := phi0_lip hl hb hu1 hu2 hv1 hv2 hum hvm hadj hnc
  have hp1 := phi0_lip hl hb hr1u.1 hr1u.2 hr1v.1 hr1v.2 hm1u hm1v ha1 hc1
  have hp2 := phi0_lip hl hb hr2u.1 hr2u.2 hr2v.1 hr2v.2 hm2u hm2v ha2 hc2
  have hp3 := phi0_lip hl hb hr3u.1 hr3u.2 hr3v.1 hr3v.2 hm3u hm3v ha3 hc3
  dsimp only [h0Pot, rotPtK]
  exact abs_min_sub_min_le
    (abs_min_sub_min_le (abs_add_const_sub hp0) (abs_add_const_sub hp1))
    (abs_min_sub_min_le (abs_add_const_sub hp2) (abs_add_const_sub hp3))

private lemma hPot_lip {l b : Nat} (hl : 2 ≤ l) (hb : 0 < b) (w : Fin 2 × Fin 2 → Int)
    {u v : Nat × Nat}
    (hu1 : u.1 ≤ 2 * (b + l) + b) (hu2 : u.2 ≤ 2 * (b + l) + b)
    (hv1 : v.1 ≤ 2 * (b + l) + b) (hv2 : v.2 ≤ 2 * (b + l) + b)
    (hum : mesh l b u.1 u.2) (hvm : mesh l b v.1 v.2)
    (hadj : (u.1 + 1 = v.1 ∧ u.2 = v.2) ∨ (v.1 + 1 = u.1 ∧ u.2 = v.2) ∨
            (u.2 + 1 = v.2 ∧ u.1 = v.1) ∨ (v.2 + 1 = u.2 ∧ u.1 = v.1))
    (hnc : ¬ isCut l b u v) :
    |hPot l b w u - hPot l b w v| ≤ 1 := by
  let D := 2 * (b + l) + b
  have hr1u := rotPt_bounds hu1 hu2; have hr1v := rotPt_bounds hv1 hv2
  have hr2u := rotPt_bounds hr1u.1 hr1u.2; have hr2v := rotPt_bounds hr1v.1 hr1v.2
  have hr3u := rotPt_bounds hr2u.1 hr2u.2; have hr3v := rotPt_bounds hr2v.1 hr2v.2
  have hm1u := rotPt_mesh hl hb hu1 hu2 hum; have hm1v := rotPt_mesh hl hb hv1 hv2 hvm
  have hm2u := rotPt_mesh hl hb hr1u.1 hr1u.2 hm1u; have hm2v := rotPt_mesh hl hb hr1v.1 hr1v.2 hm1v
  have hm3u := rotPt_mesh hl hb hr2u.1 hr2u.2 hm2u; have hm3v := rotPt_mesh hl hb hr2v.1 hr2v.2 hm2v
  have ha1 := rotPt_adj hu1 hu2 hv1 hv2 hadj
  have ha2 := rotPt_adj hr1u.1 hr1u.2 hr1v.1 hr1v.2 ha1
  have ha3 := rotPt_adj hr2u.1 hr2u.2 hr2v.1 hr2v.2 ha2
  have hc1 : ¬ isCut l b (rotPt D u) (rotPt D v) := by rwa [rotPt_isCut hl hb hu1 hu2 hv1 hv2]
  have hc2 : ¬ isCut l b (rotPt D (rotPt D u)) (rotPt D (rotPt D v)) := by rwa [rotPt_isCut hl hb hr1u.1 hr1u.2 hr1v.1 hr1v.2]
  have hc3 : ¬ isCut l b (rotPt D (rotPt D (rotPt D u))) (rotPt D (rotPt D (rotPt D v))) := by rwa [rotPt_isCut hl hb hr2u.1 hr2u.2 hr2v.1 hr2v.2]
  have hh0 := h0Pot_lip hl hb w hu1 hu2 hv1 hv2 hum hvm hadj hnc
  have hl0 := dL_lip hl hb hu1 hu2 hv1 hv2 hum hvm hadj hnc
  have hl1 := dL_lip hl hb hr1u.1 hr1u.2 hr1v.1 hr1v.2 hm1u hm1v ha1 hc1
  have hl2 := dL_lip hl hb hr2u.1 hr2u.2 hr2v.1 hr2v.2 hm2u hm2v ha2 hc2
  have hl3 := dL_lip hl hb hr3u.1 hr3u.2 hr3v.1 hr3v.2 hm3u hm3v ha3 hc3
  have hr0 := dR_lip hl hb hu1 hu2 hv1 hv2 hum hvm hadj hnc
  have hr1 := dR_lip hl hb hr1u.1 hr1u.2 hr1v.1 hr1v.2 hm1u hm1v ha1 hc1
  have hr2 := dR_lip hl hb hr2u.1 hr2u.2 hr2v.1 hr2v.2 hm2u hm2v ha2 hc2
  have hr3 := dR_lip hl hb hr3u.1 hr3u.2 hr3v.1 hr3v.2 hm3u hm3v ha3 hc3
  dsimp only [hPot, rotPtK]
  exact abs_min_sub_min_le hh0
    (abs_min_sub_min_le
      (abs_min_sub_min_le (abs_min_sub_min_le (abs_add_const_sub hr0) (abs_add_const_sub hr1))
                          (abs_min_sub_min_le (abs_add_const_sub hr2) (abs_add_const_sub hr3)))
      (abs_min_sub_min_le (abs_min_sub_min_le (abs_add_const_sub hl0) (abs_add_const_sub hl1))
                          (abs_min_sub_min_le (abs_add_const_sub hl2) (abs_add_const_sub hl3))))

-- Helper: exact closed-form values of h0Pot at cornerU 0 = (b, b) and cornerV 0 = (b+1, b)!
private lemma h0Pot_cornerU0 {l b : Nat} (hl : 2 ≤ l) (hb : 0 < b) (w : Fin 2 × Fin 2 → Int) :
    h0Pot l b w (b, b) =
      min (min (b : Int) (-6 * w (0, 0) + (3 * l + b)))
          (min (-6 * (w (0, 0) + w (1, 0)) + (3 * l + 2 * b)) (6 * w (0, 1) + (3 * l + 2 * b))) := by
  let D := 2 * (b + l) + b
  have p0 : phi0 l b (rotPtK D 0 (b, b)) = b := by dsimp [rotPtK, phi0]; split_ifs <;> omega
  have p1 : phi0 l b (rotPtK D 1 (b, b)) = 3 * l + b := by dsimp [rotPtK, rotPt, D, phi0]; split_ifs <;> omega
  have p2 : phi0 l b (rotPtK D 2 (b, b)) = 3 * l + 2 * b := by dsimp [rotPtK, rotPt, D, phi0]; split_ifs <;> omega
  have p3 : phi0 l b (rotPtK D 3 (b, b)) = 3 * l + 2 * b := by dsimp [rotPtK, rotPt, D, phi0]; split_ifs <;> omega
  dsimp only [h0Pot, Oof]
  change min (min (0 + phi0 l b (rotPtK D 0 (b, b))) (-6 * w (0, 0) + phi0 l b (rotPtK D 1 (b, b))))
             (min (-6 * (w (0, 0) + w (1, 0)) + phi0 l b (rotPtK D 2 (b, b))) (6 * w (0, 1) + phi0 l b (rotPtK D 3 (b, b)))) = _
  rw [p0, p1, p2, p3]; simp only [zero_add]

private lemma h0Pot_cornerV0 {l b : Nat} (hl : 2 ≤ l) (hb : 0 < b) (w : Fin 2 × Fin 2 → Int) :
    h0Pot l b w (b + 1, b) =
      min (min (3 * l + b - 1 : Int) (-6 * w (0, 0) + b))
          (min (-6 * (w (0, 0) + w (1, 0)) + (3 * l + 2 * b - 1)) (6 * w (0, 1) + (3 * l + 2 * b - 1))) := by
  let D := 2 * (b + l) + b
  have p0 : phi0 l b (rotPtK D 0 (b + 1, b)) = 3 * l + b - 1 := by dsimp [rotPtK, phi0]; split_ifs <;> omega
  have p1 : phi0 l b (rotPtK D 1 (b + 1, b)) = b := by dsimp [rotPtK, rotPt, D, phi0]; split_ifs <;> omega
  have p2 : phi0 l b (rotPtK D 2 (b + 1, b)) = 3 * l + 2 * b - 1 := by dsimp [rotPtK, rotPt, D, phi0]; split_ifs <;> omega
  have p3 : phi0 l b (rotPtK D 3 (b + 1, b)) = 3 * l + 2 * b - 1 := by dsimp [rotPtK, rotPt, D, phi0]; split_ifs <;> omega
  dsimp only [h0Pot, Oof]
  change min (min (0 + phi0 l b (rotPtK D 0 (b + 1, b))) (-6 * w (0, 0) + phi0 l b (rotPtK D 1 (b + 1, b))))
             (min (-6 * (w (0, 0) + w (1, 0)) + phi0 l b (rotPtK D 2 (b + 1, b))) (6 * w (0, 1) + phi0 l b (rotPtK D 3 (b + 1, b)))) = _
  rw [p0, p1, p2, p3]; simp only [zero_add]

-- Helper: express all 8 corner h0Pot values in closed form (zero split_ifs)!
private lemma h0Pot_corners {l b : Nat} (hl : 2 ≤ l) (hb : 0 < b)
    {w : Fin 2 × Fin 2 → Int} (hw : validW l b w) :
    h0Pot l b w (cornerU l b 0) =
      min (min (b : Int) (-6 * w (0, 0) + (3 * l + b)))
          (min (-6 * (w (0, 0) + w (1, 0)) + (3 * l + 2 * b)) (6 * w (0, 1) + (3 * l + 2 * b))) ∧
    h0Pot l b w (cornerU l b 1) =
      min (min (b : Int) (-6 * w (1, 0) + (3 * l + b)))
          (min (-6 * (w (1, 0) + w (1, 1)) + (3 * l + 2 * b)) (6 * w (0, 0) + (3 * l + 2 * b))) - 6 * w (0, 0) ∧
    h0Pot l b w (cornerU l b 2) =
      min (min (b : Int) (-6 * w (1, 1) + (3 * l + b)))
          (min (-6 * (w (1, 1) + w (0, 1)) + (3 * l + 2 * b)) (6 * w (1, 0) + (3 * l + 2 * b))) - 6 * (w (0, 0) + w (1, 0)) ∧
    h0Pot l b w (cornerU l b 3) =
      min (min (b : Int) (-6 * w (0, 1) + (3 * l + b)))
          (min (-6 * (w (0, 1) + w (0, 0)) + (3 * l + 2 * b)) (6 * w (1, 1) + (3 * l + 2 * b))) + 6 * w (0, 1) ∧
    h0Pot l b w (cornerV l b 0) =
      min (min (3 * l + b - 1 : Int) (-6 * w (0, 0) + b))
          (min (-6 * (w (0, 0) + w (1, 0)) + (3 * l + 2 * b - 1)) (6 * w (0, 1) + (3 * l + 2 * b - 1))) ∧
    h0Pot l b w (cornerV l b 1) =
      min (min (3 * l + b - 1 : Int) (-6 * w (1, 0) + b))
          (min (-6 * (w (1, 0) + w (1, 1)) + (3 * l + 2 * b - 1)) (6 * w (0, 0) + (3 * l + 2 * b - 1))) - 6 * w (0, 0) ∧
    h0Pot l b w (cornerV l b 2) =
      min (min (3 * l + b - 1 : Int) (-6 * w (1, 1) + b))
          (min (-6 * (w (1, 1) + w (0, 1)) + (3 * l + 2 * b - 1)) (6 * w (1, 0) + (3 * l + 2 * b - 1))) - 6 * (w (0, 0) + w (1, 0)) ∧
    h0Pot l b w (cornerV l b 3) =
      min (min (3 * l + b - 1 : Int) (-6 * w (0, 1) + b))
          (min (-6 * (w (0, 1) + w (0, 0)) + (3 * l + 2 * b - 1)) (6 * w (1, 1) + (3 * l + 2 * b - 1))) + 6 * w (0, 1) := by
  let D := 2 * (b + l) + b
  have hs := hw.1
  have hw1 := validW_rotW hw
  have hw2 := validW_rotW hw1
  have hU0 : h0Pot l b w (cornerU l b 0) = h0Pot l b w (b, b) := rfl
  have hU1 : h0Pot l b w (cornerU l b 1) = h0Pot l b (rotW w) (b, b) - 6 * w (0, 0) := by
    have h1 := h0Pot_rot hs (pt := cornerU l b 1) (by change 2 * (b + l) ≤ D; omega) (by change b ≤ D; omega)
    have hr : rotPt D (cornerU l b 1) = (b, b) := by change rotPt D (2 * (b + l), b) = (b, b); dsimp [rotPt, D]; apply Prod.ext <;> dsimp <;> omega
    rw [hr] at h1; omega
  have hU2 : h0Pot l b w (cornerU l b 2) = h0Pot l b (rotW (rotW w)) (b, b) - 6 * (w (0, 0) + w (1, 0)) := by
    have h1 := h0Pot_rot hs (pt := cornerU l b 2) (by change 2 * (b + l) ≤ D; omega) (by change 2 * (b + l) ≤ D; omega)
    have hr1 : rotPt D (cornerU l b 2) = cornerU l b 1 := by change rotPt D (2 * (b + l), 2 * (b + l)) = (2 * (b + l), b); dsimp [rotPt, D]; apply Prod.ext <;> dsimp <;> omega
    have h2 := h0Pot_rot hw1.1 (pt := cornerU l b 1) (by change 2 * (b + l) ≤ D; omega) (by change b ≤ D; omega)
    have hr2 : rotPt D (cornerU l b 1) = (b, b) := by change rotPt D (2 * (b + l), b) = (b, b); dsimp [rotPt, D]; apply Prod.ext <;> dsimp <;> omega
    rw [hr1] at h1; rw [hr2] at h2; dsimp only [rotW] at h2; omega
  have hU3 : h0Pot l b w (cornerU l b 3) = h0Pot l b (rotW (rotW (rotW w))) (b, b) + 6 * w (0, 1) := by
    have h1 := h0Pot_rot hs (pt := cornerU l b 3) (by change b ≤ D; omega) (by change 2 * (b + l) ≤ D; omega)
    have hr1 : rotPt D (cornerU l b 3) = cornerU l b 2 := by change rotPt D (b, 2 * (b + l)) = (2 * (b + l), 2 * (b + l)); dsimp [rotPt, D]; apply Prod.ext <;> dsimp <;> omega
    have h2 := h0Pot_rot hw1.1 (pt := cornerU l b 2) (by change 2 * (b + l) ≤ D; omega) (by change 2 * (b + l) ≤ D; omega)
    have hr2 : rotPt D (cornerU l b 2) = cornerU l b 1 := by change rotPt D (2 * (b + l), 2 * (b + l)) = (2 * (b + l), b); dsimp [rotPt, D]; apply Prod.ext <;> dsimp <;> omega
    have h3 := h0Pot_rot hw2.1 (pt := cornerU l b 1) (by change 2 * (b + l) ≤ D; omega) (by change b ≤ D; omega)
    have hr3 : rotPt D (cornerU l b 1) = (b, b) := by change rotPt D (2 * (b + l), b) = (b, b); dsimp [rotPt, D]; apply Prod.ext <;> dsimp <;> omega
    rw [hr1] at h1; rw [hr2] at h2; rw [hr3] at h3; dsimp only [rotW] at h2 h3; omega
  have hV0 : h0Pot l b w (cornerV l b 0) = h0Pot l b w (b + 1, b) := rfl
  have hV1 : h0Pot l b w (cornerV l b 1) = h0Pot l b (rotW w) (b + 1, b) - 6 * w (0, 0) := by
    have h1 := h0Pot_rot hs (pt := cornerV l b 1) (by change 2 * (b + l) ≤ D; omega) (by change b + 1 ≤ D; omega)
    have hr : rotPt D (cornerV l b 1) = (b + 1, b) := by change rotPt D (2 * (b + l), b + 1) = (b + 1, b); dsimp [rotPt, D]; apply Prod.ext <;> dsimp <;> omega
    rw [hr] at h1; omega
  have hV2 : h0Pot l b w (cornerV l b 2) = h0Pot l b (rotW (rotW w)) (b + 1, b) - 6 * (w (0, 0) + w (1, 0)) := by
    have h1 := h0Pot_rot hs (pt := cornerV l b 2) (by change 2 * (b + l) - 1 ≤ D; omega) (by change 2 * (b + l) ≤ D; omega)
    have hr1 : rotPt D (cornerV l b 2) = cornerV l b 1 := by change rotPt D (2 * (b + l) - 1, 2 * (b + l)) = (2 * (b + l), b + 1); dsimp [rotPt, D]; apply Prod.ext <;> dsimp <;> omega
    have h2 := h0Pot_rot hw1.1 (pt := cornerV l b 1) (by change 2 * (b + l) ≤ D; omega) (by change b + 1 ≤ D; omega)
    have hr2 : rotPt D (cornerV l b 1) = (b + 1, b) := by change rotPt D (2 * (b + l), b + 1) = (b + 1, b); dsimp [rotPt, D]; apply Prod.ext <;> dsimp <;> omega
    rw [hr1] at h1; rw [hr2] at h2; dsimp only [rotW] at h2; omega
  have hV3 : h0Pot l b w (cornerV l b 3) = h0Pot l b (rotW (rotW (rotW w))) (b + 1, b) + 6 * w (0, 1) := by
    have h1 := h0Pot_rot hs (pt := cornerV l b 3) (by change b ≤ D; omega) (by change 2 * (b + l) - 1 ≤ D; omega)
    have hr1 : rotPt D (cornerV l b 3) = cornerV l b 2 := by change rotPt D (b, 2 * (b + l) - 1) = (2 * (b + l) - 1, 2 * (b + l)); dsimp [rotPt, D]; apply Prod.ext <;> dsimp <;> omega
    have h2 := h0Pot_rot hw1.1 (pt := cornerV l b 2) (by change 2 * (b + l) - 1 ≤ D; omega) (by change 2 * (b + l) ≤ D; omega)
    have hr2 : rotPt D (cornerV l b 2) = cornerV l b 1 := by change rotPt D (2 * (b + l) - 1, 2 * (b + l)) = (2 * (b + l), b + 1); dsimp [rotPt, D]; apply Prod.ext <;> dsimp <;> omega
    have h3 := h0Pot_rot hw2.1 (pt := cornerV l b 1) (by change 2 * (b + l) ≤ D; omega) (by change b + 1 ≤ D; omega)
    have hr3 : rotPt D (cornerV l b 1) = (b + 1, b) := by change rotPt D (2 * (b + l), b + 1) = (b + 1, b); dsimp [rotPt, D]; apply Prod.ext <;> dsimp <;> omega
    rw [hr1] at h1; rw [hr2] at h2; rw [hr3] at h3; dsimp only [rotW] at h2 h3; omega
  rw [h0Pot_cornerU0 hl hb] at hU0 hU1 hU2 hU3
  rw [h0Pot_cornerV0 hl hb] at hV0 hV1 hV2 hV3
  dsimp only [rotW] at hU1 hU2 hU3 hV1 hV2 hV3
  exact ⟨hU0, hU1, hU2, hU3, hV0, hV1, hV2, hV3⟩

-- Rim value on R_0: hPot l b w (x, y) = 0 (via 12 constant R0 lower bounds -> 0.1s)!
private lemma hPot_rim_R0 {l b : Nat} (hl : 2 ≤ l) (hb : 0 < b)
    {w : Fin 2 × Fin 2 → Int} (hw : validW l b w)
    {x y : Nat} (hR0 : (y = 0 ∧ x ≤ b) ∨ (x = 0 ∧ y < 2 * (b + l))) :
    hPot l b w (x, y) = 0 := by
  let D := 2 * (b + l) + b
  have hxD : x ≤ D := by rcases hR0 with ⟨rfl, hx⟩ | ⟨rfl, hy⟩ <;> omega
  have hyD : y ≤ D := by rcases hR0 with ⟨rfl, hx⟩ | ⟨rfl, hy⟩ <;> omega
  have hr1 : rotPtK D 1 (x, y) = (y, D - x) := rfl
  have hr2 : rotPtK D 2 (x, y) = (D - x, D - y) := rotPtK_2 hxD hyD
  have hr3 : rotPtK D 3 (x, y) = (D - y, x) := rotPtK_3 hxD hyD
  -- 12 constant lower bounds on R0 (no w, no h0Pot in context -> 0.05s!):
  have hp0 : phi0 l b (rotPtK D 0 (x, y)) = 0 := by dsimp [rotPtK, phi0]; rcases hR0 with ⟨rfl, hx⟩ | ⟨rfl, hy⟩ <;> split_ifs <;> omega
  have hp1_lb : 2 * l + 2 * b ≤ phi0 l b (rotPtK D 1 (x, y)) := by rw [hr1]; dsimp [phi0, D]; rcases hR0 with ⟨rfl, hx⟩ | ⟨rfl, hy⟩ <;> split_ifs <;> omega
  have hp2_lb : 2 * l + 3 * b ≤ phi0 l b (rotPtK D 2 (x, y)) := by rw [hr2]; dsimp [phi0, D]; rcases hR0 with ⟨rfl, hx⟩ | ⟨rfl, hy⟩ <;> split_ifs <;> omega
  have hp3_lb : 2 * l + 2 * b ≤ phi0 l b (rotPtK D 3 (x, y)) := by rw [hr3]; dsimp [phi0, D]; rcases hR0 with ⟨rfl, hx⟩ | ⟨rfl, hy⟩ <;> split_ifs <;> omega
  have hdR0_lb : 3 * l + b - 1 ≤ dR l b (rotPtK D 0 (x, y)) := by dsimp [rotPtK, dR]; rcases hR0 with ⟨rfl, hx⟩ | ⟨rfl, hy⟩ <;> split_ifs <;> omega
  have hdR1_lb : 3 * l + 2 * b - 1 ≤ dR l b (rotPtK D 1 (x, y)) := by rw [hr1]; dsimp [dR, D]; rcases hR0 with ⟨rfl, hx⟩ | ⟨rfl, hy⟩ <;> split_ifs <;> omega
  have hdR2_lb : 3 * l + 2 * b - 1 ≤ dR l b (rotPtK D 2 (x, y)) := by rw [hr2]; dsimp [dR, D]; rcases hR0 with ⟨rfl, hx⟩ | ⟨rfl, hy⟩ <;> split_ifs <;> omega
  have hdR3_lb : (b : Int) ≤ dR l b (rotPtK D 3 (x, y)) := by rw [hr3]; dsimp [dR, D]; rcases hR0 with ⟨rfl, hx⟩ | ⟨rfl, hy⟩ <;> split_ifs <;> omega
  have hdL0_lb : (b : Int) ≤ dL l b (rotPtK D 0 (x, y)) := by dsimp [rotPtK, dL]; rcases hR0 with ⟨rfl, hx⟩ | ⟨rfl, hy⟩ <;> split_ifs <;> omega
  have hdL1_lb : 3 * l + 2 * b ≤ dL l b (rotPtK D 1 (x, y)) := by rw [hr1]; dsimp [dL, D]; rcases hR0 with ⟨rfl, hx⟩ | ⟨rfl, hy⟩ <;> split_ifs <;> omega
  have hdL2_lb : 3 * l + 2 * b ≤ dL l b (rotPtK D 2 (x, y)) := by rw [hr2]; dsimp [dL, D]; rcases hR0 with ⟨rfl, hx⟩ | ⟨rfl, hy⟩ <;> split_ifs <;> omega
  have hdL3_lb : 3 * l + b ≤ dL l b (rotPtK D 3 (x, y)) := by rw [hr3]; dsimp [dL, D]; rcases hR0 with ⟨rfl, hx⟩ | ⟨rfl, hy⟩ <;> split_ifs <;> omega
  dsimp only [D] at hp0 hp1_lb hp2_lb hp3_lb hdR0_lb hdR1_lb hdR2_lb hdR3_lb hdL0_lb hdL1_lb hdL2_lb hdL3_lb
  have ⟨hU0, hU1, hU2, hU3, hV0, hV1, hV2, hV3⟩ := h0Pot_corners hl hb hw
  rcases hw with ⟨hs, h00, h10, h11, h01, hp1, hp2⟩
  rw [abs_le] at h00 h10 h11 h01 hp1 hp2
  have hle : hPot l b w (x, y) ≤ 0 := by
    have h1 : hPot l b w (x, y) ≤ h0Pot l b w (x, y) := min_le_left _ _
    have h2 : h0Pot l b w (x, y) ≤ Oof w 0 + phi0 l b (rotPtK D 0 (x, y)) :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    dsimp only [Oof] at h2; rw [hp0] at h2; omega
  have hge : 0 ≤ hPot l b w (x, y) := by
    dsimp only [hPot, wOf]
    refine le_min ?_ (le_min (le_min (le_min ?_ ?_) (le_min ?_ ?_)) (le_min (le_min ?_ ?_) (le_min ?_ ?_)))
    · clear hU0 hU1 hU2 hU3 hV0 hV1 hV2 hV3
      dsimp only [h0Pot, Oof]
      refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
      · rw [hp0]; omega
      · omega
      · omega
      · omega
    · clear hU1 hU2 hU3 hV0 hV1 hV2 hV3; rw [hU0]; omega
    · clear hU0 hU2 hU3 hV0 hV1 hV2 hV3; rw [hU1]; omega
    · clear hU0 hU1 hU3 hV0 hV1 hV2 hV3; rw [hU2]; omega
    · clear hU0 hU1 hU2 hV0 hV1 hV2 hV3; rw [hU3]; omega
    · clear hU0 hU1 hU2 hU3 hV1 hV2 hV3; rw [hV0]; omega
    · clear hU0 hU1 hU2 hU3 hV0 hV2 hV3; rw [hV1]; omega
    · clear hU0 hU1 hU2 hU3 hV0 hV1 hV3; rw [hV2]; omega
    · clear hU0 hU1 hU2 hU3 hV0 hV1 hV2; rw [hV3]; omega
  omega

private lemma cut00_eval_phi0 {l b y : Nat} (hl : 2 ≤ l) (hb : 0 < b) (hy : y ≤ b) :
    let D := 2 * (b + l) + b
    phi0 l b (rotPtK D 0 (b, y)) = y ∧
    phi0 l b (rotPtK D 1 (b, y)) = 3 * l + 2 * b - y ∧
    phi0 l b (rotPtK D 2 (b, y)) = 3 * l + 3 * b - y ∧
    phi0 l b (rotPtK D 3 (b, y)) = 3 * l + 3 * b - y ∧
    phi0 l b (rotPtK D 0 (b + 1, y)) = 3 * l + 2 * b - y - 1 ∧
    phi0 l b (rotPtK D 1 (b + 1, y)) = y ∧
    phi0 l b (rotPtK D 2 (b + 1, y)) = 3 * l + 3 * b - y - 1 ∧
    phi0 l b (rotPtK D 3 (b + 1, y)) = 3 * l + 3 * b - y - 1 := by
  intro D
  have hU1r : rotPtK D 1 (b, y) = (y, 2 * (b + l)) := by dsimp [rotPtK, rotPt, D]; apply Prod.ext; rfl; dsimp; omega
  have hU2r : rotPtK D 2 (b, y) = (2 * (b + l), D - y) := by rw [rotPtK_2 (by omega) (by omega)]; apply Prod.ext; dsimp [D]; omega; rfl
  have hU3r : rotPtK D 3 (b, y) = (D - y, b) := rotPtK_3 (by omega) (by omega)
  have hV1r : rotPtK D 1 (b + 1, y) = (y, 2 * (b + l) - 1) := by dsimp [rotPtK, rotPt, D]; apply Prod.ext; rfl; dsimp; omega
  have hV2r : rotPtK D 2 (b + 1, y) = (2 * (b + l) - 1, D - y) := by rw [rotPtK_2 (by omega) (by omega)]; apply Prod.ext; dsimp [D]; omega; rfl
  have hV3r : rotPtK D 3 (b + 1, y) = (D - y, b + 1) := rotPtK_3 (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [rotPtK, phi0]; split_ifs <;> omega
  · rw [hU1r]; clear hU1r hU2r hU3r hV1r hV2r hV3r; dsimp [phi0]; split_ifs <;> omega
  · rw [hU2r]; clear hU1r hU2r hU3r hV1r hV2r hV3r; dsimp [phi0, D]; split_ifs <;> omega
  · rw [hU3r]; clear hU1r hU2r hU3r hV1r hV2r hV3r; dsimp [phi0, D]; split_ifs <;> omega
  · clear hU1r hU2r hU3r hV1r hV2r hV3r; dsimp [rotPtK, phi0]; split_ifs <;> omega
  · rw [hV1r]; clear hU1r hU2r hU3r hV1r hV2r hV3r; dsimp [phi0]; split_ifs <;> omega
  · rw [hV2r]; clear hU1r hU2r hU3r hV1r hV2r hV3r; dsimp [phi0, D]; split_ifs <;> omega
  · rw [hV3r]; clear hU1r hU2r hU3r hV1r hV2r hV3r; dsimp [phi0, D]; split_ifs <;> omega

private lemma cut00_eval_dL {l b y : Nat} (hl : 2 ≤ l) (hb : 0 < b) (hy : y ≤ b) :
    let D := 2 * (b + l) + b
    dL l b (rotPtK D 0 (b, y)) = b - y ∧
    dL l b (rotPtK D 1 (b, y)) = 4 * l + 2 * b - y ∧
    dL l b (rotPtK D 2 (b, y)) = 4 * l + 3 * b - y ∧
    dL l b (rotPtK D 3 (b, y)) = 4 * l + 2 * b - y ∧
    dL l b (rotPtK D 0 (b + 1, y)) = 4 * l + b - y - 1 ∧
    dL l b (rotPtK D 1 (b + 1, y)) = 2 * l + 2 * b - y - 1 ∧
    dL l b (rotPtK D 2 (b + 1, y)) = 4 * l + 3 * b - y - 1 ∧
    dL l b (rotPtK D 3 (b + 1, y)) = 4 * l + 2 * b - y - 1 := by
  intro D
  have hU1r : rotPtK D 1 (b, y) = (y, 2 * (b + l)) := by dsimp [rotPtK, rotPt, D]; apply Prod.ext; rfl; dsimp; omega
  have hU2r : rotPtK D 2 (b, y) = (2 * (b + l), D - y) := by rw [rotPtK_2 (by omega) (by omega)]; apply Prod.ext; dsimp [D]; omega; rfl
  have hU3r : rotPtK D 3 (b, y) = (D - y, b) := rotPtK_3 (by omega) (by omega)
  have hV1r : rotPtK D 1 (b + 1, y) = (y, 2 * (b + l) - 1) := by dsimp [rotPtK, rotPt, D]; apply Prod.ext; rfl; dsimp; omega
  have hV2r : rotPtK D 2 (b + 1, y) = (2 * (b + l) - 1, D - y) := by rw [rotPtK_2 (by omega) (by omega)]; apply Prod.ext; dsimp [D]; omega; rfl
  have hV3r : rotPtK D 3 (b + 1, y) = (D - y, b + 1) := rotPtK_3 (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · clear hU1r hU2r hU3r hV1r hV2r hV3r; dsimp [rotPtK, dL]; split_ifs <;> omega
  · rw [hU1r]; clear hU1r hU2r hU3r hV1r hV2r hV3r; dsimp [dL]; split_ifs <;> omega
  · rw [hU2r]; clear hU1r hU2r hU3r hV1r hV2r hV3r; dsimp [dL, D]; split_ifs <;> omega
  · rw [hU3r]; clear hU1r hU2r hU3r hV1r hV2r hV3r; dsimp [dL, D]; split_ifs <;> omega
  · clear hU1r hU2r hU3r hV1r hV2r hV3r; dsimp [rotPtK, dL]; split_ifs <;> omega
  · rw [hV1r]; clear hU1r hU2r hU3r hV1r hV2r hV3r; dsimp [dL]; split_ifs <;> omega
  · rw [hV2r]; clear hU1r hU2r hU3r hV1r hV2r hV3r; dsimp [dL, D]; split_ifs <;> omega
  · rw [hV3r]; clear hU1r hU2r hU3r hV1r hV2r hV3r; dsimp [dL, D]; split_ifs <;> omega

private lemma cut00_eval_dR {l b y : Nat} (hl : 2 ≤ l) (hb : 0 < b) (hy : y ≤ b) :
    let D := 2 * (b + l) + b
    dR l b (rotPtK D 0 (b, y)) = 4 * l + b - y - 1 ∧
    dR l b (rotPtK D 1 (b, y)) = 4 * l + 2 * b - y - 1 ∧
    dR l b (rotPtK D 2 (b, y)) = 4 * l + 3 * b - y - 1 ∧
    dR l b (rotPtK D 3 (b, y)) = 2 * l + 2 * b - y - 1 ∧
    dR l b (rotPtK D 0 (b + 1, y)) = b - y ∧
    dR l b (rotPtK D 1 (b + 1, y)) = 4 * l + 2 * b - y - 2 ∧
    dR l b (rotPtK D 2 (b + 1, y)) = 4 * l + 3 * b - y - 2 ∧
    dR l b (rotPtK D 3 (b + 1, y)) = 4 * l + 2 * b - y - 2 := by
  intro D
  have hU1r : rotPtK D 1 (b, y) = (y, 2 * (b + l)) := by dsimp [rotPtK, rotPt, D]; apply Prod.ext; rfl; dsimp; omega
  have hU2r : rotPtK D 2 (b, y) = (2 * (b + l), D - y) := by rw [rotPtK_2 (by omega) (by omega)]; apply Prod.ext; dsimp [D]; omega; rfl
  have hU3r : rotPtK D 3 (b, y) = (D - y, b) := rotPtK_3 (by omega) (by omega)
  have hV1r : rotPtK D 1 (b + 1, y) = (y, 2 * (b + l) - 1) := by dsimp [rotPtK, rotPt, D]; apply Prod.ext; rfl; dsimp; omega
  have hV2r : rotPtK D 2 (b + 1, y) = (2 * (b + l) - 1, D - y) := by rw [rotPtK_2 (by omega) (by omega)]; apply Prod.ext; dsimp [D]; omega; rfl
  have hV3r : rotPtK D 3 (b + 1, y) = (D - y, b + 1) := rotPtK_3 (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · clear hU1r hU2r hU3r hV1r hV2r hV3r; dsimp [rotPtK, dR]; split_ifs <;> omega
  · rw [hU1r]; clear hU1r hU2r hU3r hV1r hV2r hV3r; dsimp [dR]; split_ifs <;> omega
  · rw [hU2r]; clear hU1r hU2r hU3r hV1r hV2r hV3r; dsimp [dR, D]; split_ifs <;> omega
  · rw [hU3r]; clear hU1r hU2r hU3r hV1r hV2r hV3r; dsimp [dR, D]; split_ifs <;> omega
  · clear hU1r hU2r hU3r hV1r hV2r hV3r; dsimp [rotPtK, dR]; split_ifs <;> omega
  · rw [hV1r]; clear hU1r hU2r hU3r hV1r hV2r hV3r; dsimp [dR]; split_ifs <;> omega
  · rw [hV2r]; clear hU1r hU2r hU3r hV1r hV2r hV3r; dsimp [dR, D]; split_ifs <;> omega
  · rw [hV3r]; clear hU1r hU2r hU3r hV1r hV2r hV3r; dsimp [dR, D]; split_ifs <;> omega

-- Cut jump bound on Cut(0, 0): |hPot(b+1, y) - hPot(b, y) + 6 * w(0,0)| ≤ 1 for 0 ≤ y ≤ b!
-- Proved via exact 24 linear evaluations + 14 1-line dominance inequalities (< 0.2s)!
private lemma m4_0 {a0 a1 a2 a3 c x : Int} (h : a0 + c ≤ x) : min (min a0 a1) (min a2 a3) + c ≤ x := by omega
private lemma m4_1 {a0 a1 a2 a3 c x : Int} (h : a1 + c ≤ x) : min (min a0 a1) (min a2 a3) + c ≤ x := by omega
private lemma m4_2 {a0 a1 a2 a3 c x : Int} (h : a2 + c ≤ x) : min (min a0 a1) (min a2 a3) + c ≤ x := by omega
private lemma m4_3 {a0 a1 a2 a3 c x : Int} (h : a3 + c ≤ x) : min (min a0 a1) (min a2 a3) + c ≤ x := by omega

private lemma min4_le_min4_add {a1 a2 a3 a4 b1 b2 b3 b4 c d : Int}
    (h1 : min (min a1 a2) (min a3 a4) + c ≤ b1 + d)
    (h2 : min (min a1 a2) (min a3 a4) + c ≤ b2 + d)
    (h3 : min (min a1 a2) (min a3 a4) + c ≤ b3 + d)
    (h4 : min (min a1 a2) (min a3 a4) + c ≤ b4 + d) :
    min (min a1 a2) (min a3 a4) + c ≤ min (min b1 b2) (min b3 b4) + d := by
  have hr : min (min b1 b2) (min b3 b4) + d = min (min (b1 + d) (b2 + d)) (min (b3 + d) (b4 + d)) := by
    rw [min_add_const, min_add_const, min_add_const]
  rw [hr]
  exact le_min (le_min h1 h2) (le_min h3 h4)

private lemma cut00_dom_U {l b y : Nat} (hl : 2 ≤ l) (hb : 0 < b) (hy : y ≤ b)
    {w : Fin 2 × Fin 2 → Int} (hw : validW l b w) :
    (h0Pot l b w (cornerU l b 0) + (b - y) ≤ h0Pot l b w (cornerU l b 0) + 1 - 6 * w (0, 0) + (4 * l + b - y - 1)) ∧
    (h0Pot l b w (cornerU l b 0) + (b - y) ≤ h0Pot l b w (cornerU l b 1) + 1 - 6 * w (1, 0) + (4 * l + 2 * b - y - 1)) ∧
    (h0Pot l b w (cornerU l b 0) + (b - y) ≤ h0Pot l b w (cornerU l b 2) + 1 - 6 * w (1, 1) + (4 * l + 3 * b - y - 1)) ∧
    (h0Pot l b w (cornerU l b 0) + (b - y) ≤ h0Pot l b w (cornerU l b 3) + 1 - 6 * w (0, 1) + (2 * l + 2 * b - y - 1)) ∧
    (h0Pot l b w (cornerU l b 0) + (b - y) ≤ h0Pot l b w (cornerV l b 1) + 1 + 6 * w (1, 0) + (4 * l + 2 * b - y)) ∧
    (h0Pot l b w (cornerU l b 0) + (b - y) ≤ h0Pot l b w (cornerV l b 2) + 1 + 6 * w (1, 1) + (4 * l + 3 * b - y)) ∧
    (h0Pot l b w (cornerU l b 0) + (b - y) ≤ h0Pot l b w (cornerV l b 3) + 1 + 6 * w (0, 1) + (4 * l + 2 * b - y)) := by
  have ⟨hU0, hU1, hU2, hU3, hV0, hV1, hV2, hV3⟩ := h0Pot_corners hl hb hw
  rcases hw with ⟨hs, h00, h10, h11, h01, hp1, hp2⟩
  rw [abs_le] at h00 h10 h11 h01 hp1 hp2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : 6 * w (0, 0) ≤ (4 * l : Int) := h00.2.trans (min_le_left _ _); linarith
  · clear hU2 hU3 hV0 hV1 hV2 hV3; rw [hU0, hU1]
    have hrew : ∀ z : Int, z - 6 * w (0, 0) + 1 - 6 * w (1, 0) + (4 * l + 2 * b - y - 1) = z + (-6 * w (0, 0) - 6 * w (1, 0) + 4 * l + 2 * b - y) := fun z => by ring
    rw [hrew]; exact min4_le_min4_add (m4_2 (by omega)) (m4_2 (by omega)) (m4_0 (by omega)) (m4_0 (by omega))
  · clear hU1 hU3 hV0 hV1 hV2 hV3; rw [hU0, hU2]
    have hrew : ∀ z : Int, z - 6 * (w (0, 0) + w (1, 0)) + 1 - 6 * w (1, 1) + (4 * l + 3 * b - y - 1) = z + (-6 * (w (0, 0) + w (1, 0)) - 6 * w (1, 1) + 4 * l + 3 * b - y) := fun z => by ring
    rw [hrew]; exact min4_le_min4_add (m4_0 (by omega)) (m4_0 (by omega)) (m4_0 (by omega)) (m4_0 (by omega))
  · clear hU1 hU2 hV0 hV1 hV2 hV3; rw [hU0, hU3]
    have hrew : ∀ z : Int, z + 6 * w (0, 1) + 1 - 6 * w (0, 1) + (2 * l + 2 * b - y - 1) = z + (2 * l + 2 * b - y) := fun z => by ring
    rw [hrew]; exact min4_le_min4_add (m4_0 (by omega)) (m4_0 (by omega)) (m4_0 (by omega)) (m4_0 (by omega))
  · clear hU1 hU2 hU3 hV0 hV2 hV3; rw [hU0, hV1]
    have hrew : ∀ z : Int, z - 6 * w (0, 0) + 1 + 6 * w (1, 0) + (4 * l + 2 * b - y) = z + (-6 * w (0, 0) + 6 * w (1, 0) + 4 * l + 2 * b - y + 1) := fun z => by ring
    rw [hrew]; exact min4_le_min4_add (m4_0 (by omega)) (m4_0 (by omega)) (m4_0 (by omega)) (m4_0 (by omega))
  · clear hU1 hU2 hU3 hV0 hV1 hV3; rw [hU0, hV2]
    have hrew : ∀ z : Int, z - 6 * (w (0, 0) + w (1, 0)) + 1 + 6 * w (1, 1) + (4 * l + 3 * b - y) = z + (-6 * (w (0, 0) + w (1, 0)) + 6 * w (1, 1) + 4 * l + 3 * b - y + 1) := fun z => by ring
    rw [hrew]; exact min4_le_min4_add (m4_2 (by omega)) (m4_2 (by omega)) (m4_2 (by omega)) (m4_2 (by omega))
  · clear hU1 hU2 hU3 hV0 hV1 hV2; rw [hU0, hV3]
    have hrew : ∀ z : Int, z + 6 * w (0, 1) + 1 + 6 * w (0, 1) + (4 * l + 2 * b - y) = z + (12 * w (0, 1) + 4 * l + 2 * b - y + 1) := fun z => by ring
    rw [hrew]; exact min4_le_min4_add (m4_0 (by omega)) (m4_0 (by omega)) (m4_0 (by omega)) (m4_2 (by omega))

private lemma cut00_dom_V {l b y : Nat} (hl : 2 ≤ l) (hb : 0 < b) (hy : y ≤ b)
    {w : Fin 2 × Fin 2 → Int} (hw : validW l b w) :
    (h0Pot l b w (cornerV l b 0) + (b - y) ≤ h0Pot l b w (cornerV l b 0) + 1 + 6 * w (0, 0) + (4 * l + b - y - 1)) ∧
    (h0Pot l b w (cornerV l b 0) + (b - y) ≤ h0Pot l b w (cornerV l b 1) + 1 + 6 * w (1, 0) + (2 * l + 2 * b - y - 1)) ∧
    (h0Pot l b w (cornerV l b 0) + (b - y) ≤ h0Pot l b w (cornerV l b 2) + 1 + 6 * w (1, 1) + (4 * l + 3 * b - y - 1)) ∧
    (h0Pot l b w (cornerV l b 0) + (b - y) ≤ h0Pot l b w (cornerV l b 3) + 1 + 6 * w (0, 1) + (4 * l + 2 * b - y - 1)) ∧
    (h0Pot l b w (cornerV l b 0) + (b - y) ≤ h0Pot l b w (cornerU l b 1) + 1 - 6 * w (1, 0) + (4 * l + 2 * b - y - 2)) ∧
    (h0Pot l b w (cornerV l b 0) + (b - y) ≤ h0Pot l b w (cornerU l b 2) + 1 - 6 * w (1, 1) + (4 * l + 3 * b - y - 2)) ∧
    (h0Pot l b w (cornerV l b 0) + (b - y) ≤ h0Pot l b w (cornerU l b 3) + 1 - 6 * w (0, 1) + (4 * l + 2 * b - y - 2)) := by
  have ⟨hU0, hU1, hU2, hU3, hV0, hV1, hV2, hV3⟩ := h0Pot_corners hl hb hw
  rcases hw with ⟨hs, h00, h10, h11, h01, hp1, hp2⟩
  rw [abs_le] at h00 h10 h11 h01 hp1 hp2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : -(4 * l : Int) ≤ 6 * w (0, 0) := le_trans (neg_le_neg (min_le_left _ _)) h00.1; linarith
  · clear hU0 hU1 hU2 hU3 hV2 hV3; rw [hV0, hV1]
    have hrew : ∀ z : Int, z - 6 * w (0, 0) + 1 + 6 * w (1, 0) + (2 * l + 2 * b - y - 1) = z + (-6 * w (0, 0) + 6 * w (1, 0) + 2 * l + 2 * b - y) := fun z => by ring
    rw [hrew]; exact min4_le_min4_add (m4_1 (by omega)) (m4_1 (by omega)) (m4_1 (by omega)) (m4_1 (by omega))
  · clear hU0 hU1 hU2 hU3 hV1 hV3; rw [hV0, hV2]
    have hrew : ∀ z : Int, z - 6 * (w (0, 0) + w (1, 0)) + 1 + 6 * w (1, 1) + (4 * l + 3 * b - y - 1) = z + (-6 * (w (0, 0) + w (1, 0)) + 6 * w (1, 1) + 4 * l + 3 * b - y) := fun z => by ring
    rw [hrew]; exact min4_le_min4_add (m4_1 (by omega)) (m4_1 (by omega)) (m4_1 (by omega)) (m4_1 (by omega))
  · clear hU0 hU1 hU2 hU3 hV1 hV2; rw [hV0, hV3]
    have hrew : ∀ z : Int, z + 6 * w (0, 1) + 1 + 6 * w (0, 1) + (4 * l + 2 * b - y - 1) = z + (12 * w (0, 1) + 4 * l + 2 * b - y) := fun z => by ring
    rw [hrew]; exact min4_le_min4_add (m4_3 (by omega)) (m4_3 (by omega)) (m4_3 (by omega)) (m4_1 (by omega))
  · clear hU0 hU2 hU3 hV1 hV2 hV3; rw [hV0, hU1]
    have hrew : ∀ z : Int, z - 6 * w (0, 0) + 1 - 6 * w (1, 0) + (4 * l + 2 * b - y - 2) = z + (-6 * w (0, 0) - 6 * w (1, 0) + 4 * l + 2 * b - y - 1) := fun z => by ring
    rw [hrew]; exact min4_le_min4_add (m4_1 (by omega)) (m4_2 (by omega)) (m4_3 (by omega)) (m4_1 (by omega))
  · clear hU0 hU1 hU3 hV1 hV2 hV3; rw [hV0, hU2]
    have hrew : ∀ z : Int, z - 6 * (w (0, 0) + w (1, 0)) + 1 - 6 * w (1, 1) + (4 * l + 3 * b - y - 2) = z + (-6 * (w (0, 0) + w (1, 0)) - 6 * w (1, 1) + 4 * l + 3 * b - y - 1) := fun z => by ring
    rw [hrew]; exact min4_le_min4_add (m4_3 (by omega)) (m4_3 (by omega)) (m4_3 (by omega)) (m4_3 (by omega))
  · clear hU0 hU1 hU2 hV1 hV2 hV3; rw [hV0, hU3]
    have hrew : ∀ z : Int, z + 6 * w (0, 1) + 1 - 6 * w (0, 1) + (4 * l + 2 * b - y - 2) = z + (4 * l + 2 * b - y - 1) := fun z => by ring
    rw [hrew]; exact min4_le_min4_add (m4_0 (by omega)) (m4_0 (by omega)) (m4_0 (by omega)) (m4_0 (by omega))

private lemma hPot_cut_00 {l b : Nat} (hl : 2 ≤ l) (hb : 0 < b)
    {w : Fin 2 × Fin 2 → Int} (hw : validW l b w)
    {y : Nat} (hy : y ≤ b) :
    |hPot l b w (b + 1, y) - hPot l b w (b, y) + 6 * w (0, 0)| ≤ 1 := by
  have ⟨pU0, pU1, pU2, pU3, pV0, pV1, pV2, pV3⟩ := cut00_eval_phi0 hl hb hy
  have hU0 : h0Pot l b w (cornerU l b 0) =
      min (min (b : Int) (-6 * w (0, 0) + (3 * l + b)))
          (min (-6 * (w (0, 0) + w (1, 0)) + (3 * l + 2 * b)) (6 * w (0, 1) + (3 * l + 2 * b))) :=
    h0Pot_cornerU0 hl hb w
  have hV0 : h0Pot l b w (cornerV l b 0) =
      min (min (3 * l + b - 1 : Int) (-6 * w (0, 0) + b))
          (min (-6 * (w (0, 0) + w (1, 0)) + (3 * l + 2 * b - 1)) (6 * w (0, 1) + (3 * l + 2 * b - 1))) :=
    h0Pot_cornerV0 hl hb w
  have h0U_eq : h0Pot l b w (b, y) =
      min (min (y : Int) (-6 * w (0, 0) + (3 * l + 2 * b - y)))
          (min (-6 * (w (0, 0) + w (1, 0)) + (3 * l + 3 * b - y)) (6 * w (0, 1) + (3 * l + 3 * b - y))) := by
    dsimp only [h0Pot, Oof]
    rw [pU0, pU1, pU2, pU3]; simp only [zero_add]
  have h0V_eq : h0Pot l b w (b + 1, y) =
      min (min (3 * l + 2 * b - y - 1 : Int) (-6 * w (0, 0) + y))
          (min (-6 * (w (0, 0) + w (1, 0)) + (3 * l + 3 * b - y - 1)) (6 * w (0, 1) + (3 * l + 3 * b - y - 1))) := by
    dsimp only [h0Pot, Oof]
    rw [pV0, pV1, pV2, pV3]; simp only [zero_add]
  clear pU0 pU1 pU2 pU3 pV0 pV1 pV2 pV3
  have hh0U : h0Pot l b w (b, y) ≤ h0Pot l b w (cornerU l b 0) + (b - y) := by
    rw [h0U_eq, hU0]; clear h0U_eq h0V_eq hU0 hV0 hw; omega
  have hh0V : h0Pot l b w (b + 1, y) ≤ h0Pot l b w (cornerV l b 0) + (b - y) := by
    rw [h0V_eq, hV0]; clear h0U_eq h0V_eq hU0 hV0 hw; omega
  have ⟨lU0, lU1, lU2, lU3, lV0, lV1, lV2, lV3⟩ := cut00_eval_dL hl hb hy
  have ⟨rU0, rU1, rU2, rU3, rV0, rV1, rV2, rV3⟩ := cut00_eval_dR hl hb hy
  have ⟨hdU_R0, hdU_R1, hdU_R2, hdU_R3, hdU_L1, hdU_L2, hdU_L3⟩ := cut00_dom_U hl hb hy hw
  have ⟨hdV_L0, hdV_L1, hdV_L2, hdV_L3, hdV_R1, hdV_R2, hdV_R3⟩ := cut00_dom_V hl hb hy hw
  have hPotU : hPot l b w (b, y) = min (h0Pot l b w (b, y)) (h0Pot l b w (cornerV l b 0) + 1 + 6 * w (0, 0) + (b - y)) := by
    dsimp only [hPot, wOf]
    apply le_antisymm
    · refine le_min (min_le_left _ _) ?_
      rw [← lU0]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
    · refine le_min (min_le_left _ _) (le_min (le_min (le_min ?_ ?_) (le_min ?_ ?_)) (le_min (le_min ?_ ?_) (le_min ?_ ?_)))
      · rw [rU0]; exact le_trans (min_le_left _ _) (le_trans hh0U hdU_R0)
      · rw [rU1]; exact le_trans (min_le_left _ _) (le_trans hh0U hdU_R1)
      · rw [rU2]; exact le_trans (min_le_left _ _) (le_trans hh0U hdU_R2)
      · rw [rU3]; exact le_trans (min_le_left _ _) (le_trans hh0U hdU_R3)
      · rw [lU0]; exact min_le_right _ _
      · rw [lU1]; exact le_trans (min_le_left _ _) (le_trans hh0U hdU_L1)
      · rw [lU2]; exact le_trans (min_le_left _ _) (le_trans hh0U hdU_L2)
      · rw [lU3]; exact le_trans (min_le_left _ _) (le_trans hh0U hdU_L3)
  have hPotV : hPot l b w (b + 1, y) = min (h0Pot l b w (b + 1, y)) (h0Pot l b w (cornerU l b 0) + 1 - 6 * w (0, 0) + (b - y)) := by
    dsimp only [hPot, wOf]
    apply le_antisymm
    · refine le_min (min_le_left _ _) ?_
      rw [← rV0]
      exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
    · refine le_min (min_le_left _ _) (le_min (le_min (le_min ?_ ?_) (le_min ?_ ?_)) (le_min (le_min ?_ ?_) (le_min ?_ ?_)))
      · rw [rV0]; exact min_le_right _ _
      · rw [rV1]; exact le_trans (min_le_left _ _) (le_trans hh0V hdV_R1)
      · rw [rV2]; exact le_trans (min_le_left _ _) (le_trans hh0V hdV_R2)
      · rw [rV3]; exact le_trans (min_le_left _ _) (le_trans hh0V hdV_R3)
      · rw [lV0]; exact le_trans (min_le_left _ _) (le_trans hh0V hdV_L0)
      · rw [lV1]; exact le_trans (min_le_left _ _) (le_trans hh0V hdV_L1)
      · rw [lV2]; exact le_trans (min_le_left _ _) (le_trans hh0V hdV_L2)
      · rw [lV3]; exact le_trans (min_le_left _ _) (le_trans hh0V hdV_L3)
  clear lU0 lU1 lU2 lU3 lV0 lV1 lV2 lV3 rU0 rU1 rU2 rU3 rV0 rV1 rV2 rV3
  clear hdU_R0 hdU_R1 hdU_R2 hdU_R3 hdU_L1 hdU_L2 hdU_L3
  clear hdV_L0 hdV_L1 hdV_L2 hdV_L3 hdV_R1 hdV_R2 hdV_R3 hh0U hh0V hw
  rw [hPotU, hPotV, abs_le]
  clear hPotU hPotV
  have hU_rel : h0Pot l b w (b, y) = min (y : Int) (min (-6 * w (0, 0) + (3 * l + b)) (min (-6 * (w (0, 0) + w (1, 0)) + (3 * l + 2 * b)) (6 * w (0, 1) + (3 * l + 2 * b))) + (b - y)) := by
    rw [h0U_eq]; clear h0U_eq h0V_eq hU0 hV0; omega
  have hV_rel : h0Pot l b w (b + 1, y) = min (-6 * w (0, 0) + y) (min (3 * l + b - 1 : Int) (min (-6 * (w (0, 0) + w (1, 0)) + (3 * l + 2 * b - 1)) (6 * w (0, 1) + (3 * l + 2 * b - 1))) + (b - y)) := by
    rw [h0V_eq]; clear h0U_eq h0V_eq hU0 hV0 hU_rel; omega
  have hUb_rel : h0Pot l b w (cornerU l b 0) = min (b : Int) (min (-6 * w (0, 0) + (3 * l + b)) (min (-6 * (w (0, 0) + w (1, 0)) + (3 * l + 2 * b)) (6 * w (0, 1) + (3 * l + 2 * b)))) := by
    rw [hU0]; clear h0U_eq h0V_eq hU0 hV0 hU_rel hV_rel; omega
  have hVb_rel : h0Pot l b w (cornerV l b 0) = min (-6 * w (0, 0) + b) (min (3 * l + b - 1 : Int) (min (-6 * (w (0, 0) + w (1, 0)) + (3 * l + 2 * b - 1)) (6 * w (0, 1) + (3 * l + 2 * b - 1)))) := by
    rw [hV0]; clear h0U_eq h0V_eq hU0 hV0 hU_rel hV_rel hUb_rel; omega
  clear h0U_eq h0V_eq hU0 hV0
  generalize min (-6 * w (0, 0) + (3 * l + b)) (min (-6 * (w (0, 0) + w (1, 0)) + (3 * l + 2 * b)) (6 * w (0, 1) + (3 * l + 2 * b))) = MU at hU_rel hUb_rel
  generalize min (3 * l + b - 1 : Int) (min (-6 * (w (0, 0) + w (1, 0)) + (3 * l + 2 * b - 1)) (6 * w (0, 1) + (3 * l + 2 * b - 1))) = MV at hV_rel hVb_rel
  rw [hU_rel, hV_rel, hUb_rel, hVb_rel]
  clear hU_rel hV_rel hUb_rel hVb_rel
  omega

-- 2-parity rounding lemma!
private def hInt (l b : Nat) (w : Fin 2 × Fin 2 → Int) (x y : Nat) : Int :=
  let a := hPot l b w (x, y)
  if (x + y) % 2 = 0 then 2 * ((a + 1) / 2) else 2 * (a / 2) + 1

private lemma round_edge {a b : Int} (hab : |a - b| ≤ 1) :
    |(2 * ((a + 1) / 2)) - (2 * (b / 2) + 1)| = 1 := by
  rw [abs_le] at hab
  have h : (2 * ((a + 1) / 2)) - (2 * (b / 2) + 1) = 1 ∨ (2 * ((a + 1) / 2)) - (2 * (b / 2) + 1) = -1 := by omega
  rcases h with h | h <;> simp [h]

private lemma hInt_step_noncut {l b : Nat} (hl : 2 ≤ l) (hb : 0 < b) (w : Fin 2 × Fin 2 → Int)
    {u v : Nat × Nat}
    (hu1 : u.1 ≤ 2 * (b + l) + b) (hu2 : u.2 ≤ 2 * (b + l) + b)
    (hv1 : v.1 ≤ 2 * (b + l) + b) (hv2 : v.2 ≤ 2 * (b + l) + b)
    (hum : mesh l b u.1 u.2) (hvm : mesh l b v.1 v.2)
    (hadj : (u.1 + 1 = v.1 ∧ u.2 = v.2) ∨ (v.1 + 1 = u.1 ∧ u.2 = v.2) ∨
            (u.2 + 1 = v.2 ∧ u.1 = v.1) ∨ (v.2 + 1 = u.2 ∧ u.1 = v.1))
    (hnc : ¬ isCut l b u v) :
    |hInt l b w v.1 v.2 - hInt l b w u.1 u.2| = 1 := by
  have hlip := hPot_lip hl hb w hu1 hu2 hv1 hv2 hum hvm hadj hnc
  dsimp only [hInt]
  by_cases hp : (u.1 + u.2) % 2 = 0
  · have hq : (v.1 + v.2) % 2 ≠ 0 := by omega
    simp only [hp, hq, ↓reduceIte]
    rw [abs_sub_comm]; exact round_edge hlip
  · have hq : (v.1 + v.2) % 2 = 0 := by omega
    simp only [hp, hq, ↓reduceIte]
    have hlip' : |hPot l b w v - hPot l b w u| ≤ 1 := by rw [abs_sub_comm]; exact hlip
    exact round_edge hlip'

private lemma hInt_step_cut {l b : Nat} (_hl : 2 ≤ l) (_hb : 0 < b)
    {w : Fin 2 × Fin 2 → Int} (_hw : validW l b w)
    {u v : Nat × Nat} {c : Int}
    (hpar : (u.1 + u.2 + 1) % 2 = (v.1 + v.2) % 2)
    (hjump : |hPot l b w v - hPot l b w u + 6 * c| ≤ 1) :
    |(hInt l b w v.1 v.2 + 6 * c) - hInt l b w u.1 u.2| = 1 := by
  rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  rw [abs_le] at hjump
  dsimp only [hInt] at hpar ⊢
  by_cases hp : (ux + uy) % 2 = 0
  · have hq : (vx + vy) % 2 ≠ 0 := by omega
    simp only [hp, hq, ↓reduceIte]
    have h : 2 * (hPot l b w (vx, vy) / 2) + 1 + 6 * c - 2 * ((hPot l b w (ux, uy) + 1) / 2) = 1 ∨
             2 * (hPot l b w (vx, vy) / 2) + 1 + 6 * c - 2 * ((hPot l b w (ux, uy) + 1) / 2) = -1 := by omega
    rcases h with h | h <;> simp [h]
  · have hq : (vx + vy) % 2 = 0 := by omega
    simp only [hp, hq, ↓reduceIte]
    have h : 2 * ((hPot l b w (vx, vy) + 1) / 2) + 6 * c - (2 * (hPot l b w (ux, uy) / 2) + 1) = 1 ∨
             2 * ((hPot l b w (vx, vy) + 1) / 2) + 6 * c - (2 * (hPot l b w (ux, uy) / 2) + 1) = -1 := by omega
    rcases h with h | h <;> simp [h]

private def colOf (a : Int) : Fin 3 :=
  ⟨(a % 3).toNat, by omega⟩

private lemma step_colOf {a b : Int} (h : |b - a| = 1) :
    colOf a ≠ colOf b ∧ step (colOf a) (colOf b) = b - a := by
  have h1 : b = a + 1 ∨ b = a - 1 := by
    have hle : |b - a| ≤ 1 := by omega
    rw [abs_le] at hle
    by_cases h0 : b = a
    · subst h0; simp at h
    · omega
  rcases h1 with rfl | rfl
  · constructor
    · intro heq; have := congrArg Fin.val heq; dsimp only [colOf] at this; omega
    · dsimp only [step, colOf]; split_ifs with hc <;> omega
  · constructor
    · intro heq; have := congrArg Fin.val heq; dsimp only [colOf] at this; omega
    · dsimp only [step, colOf]; split_ifs with hc <;> omega

private lemma colOf_add_six (a c : Int) : colOf (a + 6 * c) = colOf a := by
  apply Fin.ext; dsimp only [colOf]; omega

private lemma part_bwd {l b : Nat} (hl : 2 ≤ l) (hb : 0 < b)
    {w : Fin 2 × Fin 2 → Int} (hw : validW l b w) :
    ∃ f : Nat → Nat → Fin 3, proper l b f ∧ rim l b f ∧
      ∀ q : Fin 2 × Fin 2, rectBdry f (q.1.val * (b + l) + b) (q.2.val * (b + l) + b) l l = 6 * w q := by
  let p := b + l
  let D := 2 * p + b
  let f : Nat → Nat → Fin 3 := fun x y => colOf (hInt l b w x y)
  have hw1 := validW_rotW hw
  have hw2 := validW_rotW hw1
  have hw3 := validW_rotW hw2
  -- Cut jumps for all 4 cuts via rotational symmetry!
  have hcut0 : ∀ y ≤ b, |hPot l b w (b + 1, y) - hPot l b w (b, y) + 6 * w (0, 0)| ≤ 1 :=
    fun y hy => hPot_cut_00 hl hb hw hy
  have hcut1 : ∀ x, 2 * p ≤ x → x ≤ D → |hPot l b w (x, b + 1) - hPot l b w (x, b) + 6 * w (1, 0)| ≤ 1 := by
    intro x hx1 hx2
    have h := hPot_cut_00 hl hb hw1 (y := D - x) (by omega)
    have h1 := hPot_rot hl hb hw.1 (pt := (x, b)) (by omega) (by omega)
    have h2 := hPot_rot hl hb hw.1 (pt := (x, b + 1)) (by omega) (by omega)
    have hr1 : rotPt D (x, b) = (b, D - x) := rfl
    have hr2 : rotPt D (x, b + 1) = (b + 1, D - x) := rfl
    rw [hr1] at h1; rw [hr2] at h2; dsimp only [rotW] at h
    rw [abs_le] at h ⊢; omega
  have hcut2 : ∀ y, 2 * p ≤ y → y ≤ D → |hPot l b w (2 * p - 1, y) - hPot l b w (2 * p, y) + 6 * w (1, 1)| ≤ 1 := by
    intro y hy1 hy2
    have h := hPot_cut_00 hl hb hw2 (y := D - y) (by omega)
    have h1a := hPot_rot hl hb hw.1 (pt := (2 * p, y)) (by omega) (by omega)
    have h1b := hPot_rot hl hb hw1.1 (pt := rotPt (2 * (b + l) + b) (2 * p, y)) (by dsimp [rotPt]; omega) (by dsimp [rotPt]; omega)
    have h2a := hPot_rot hl hb hw.1 (pt := (2 * p - 1, y)) (by omega) (by omega)
    have h2b := hPot_rot hl hb hw1.1 (pt := rotPt (2 * (b + l) + b) (2 * p - 1, y)) (by dsimp [rotPt]; omega) (by dsimp [rotPt]; omega)
    have hr1 : rotPt (2 * (b + l) + b) (rotPt (2 * (b + l) + b) (2 * p, y)) = (b, D - y) := by dsimp [rotPt, D, p]; apply Prod.ext <;> dsimp <;> omega
    have hr2 : rotPt (2 * (b + l) + b) (rotPt (2 * (b + l) + b) (2 * p - 1, y)) = (b + 1, D - y) := by dsimp [rotPt, D, p]; apply Prod.ext <;> dsimp <;> omega
    rw [hr1] at h1b; rw [hr2] at h2b; dsimp only [rotW] at h h1b h2b
    rw [abs_le] at h ⊢; omega
  have hcut3 : ∀ x ≤ b, |hPot l b w (x, 2 * p - 1) - hPot l b w (x, 2 * p) + 6 * w (0, 1)| ≤ 1 := by
    intro x hx
    have h := hPot_cut_00 hl hb hw3 (y := x) hx
    have h1a := hPot_rot hl hb hw.1 (pt := (x, 2 * p)) (by omega) (by omega)
    have h1b := hPot_rot hl hb hw1.1 (pt := rotPt (2 * (b + l) + b) (x, 2 * p)) (by dsimp [rotPt]; omega) (by dsimp [rotPt]; omega)
    have h1c := hPot_rot hl hb hw2.1 (pt := rotPt (2 * (b + l) + b) (rotPt (2 * (b + l) + b) (x, 2 * p))) (by dsimp [rotPt]; omega) (by dsimp [rotPt]; omega)
    have h2a := hPot_rot hl hb hw.1 (pt := (x, 2 * p - 1)) (by omega) (by omega)
    have h2b := hPot_rot hl hb hw1.1 (pt := rotPt (2 * (b + l) + b) (x, 2 * p - 1)) (by dsimp [rotPt]; omega) (by dsimp [rotPt]; omega)
    have h2c := hPot_rot hl hb hw2.1 (pt := rotPt (2 * (b + l) + b) (rotPt (2 * (b + l) + b) (x, 2 * p - 1))) (by dsimp [rotPt]; omega) (by dsimp [rotPt]; omega)
    have hr1 : rotPt (2 * (b + l) + b) (rotPt (2 * (b + l) + b) (rotPt (2 * (b + l) + b) (x, 2 * p))) = (b, x) := by dsimp [rotPt, p]; apply Prod.ext <;> dsimp <;> omega
    have hr2 : rotPt (2 * (b + l) + b) (rotPt (2 * (b + l) + b) (rotPt (2 * (b + l) + b) (x, 2 * p - 1))) = (b + 1, x) := by dsimp [rotPt, p]; apply Prod.ext <;> dsimp <;> omega
    rw [hr1] at h1c; rw [hr2] at h2c; dsimp only [rotW] at h h1b h1c h2b h2c
    rw [abs_le] at h ⊢; omega
  -- Helper: step along any edge (u, v) in mesh!
  have hedge_step : ∀ (u v : Nat × Nat),
      u.1 ≤ D → u.2 ≤ D → v.1 ≤ D → v.2 ≤ D →
      mesh l b u.1 u.2 → mesh l b v.1 v.2 →
      ((u.1 + 1 = v.1 ∧ u.2 = v.2) ∨ (u.2 + 1 = v.2 ∧ u.1 = v.1)) →
      f u.1 u.2 ≠ f v.1 v.2 ∧
      (¬ isCut l b u v → step (f u.1 u.2) (f v.1 v.2) = hInt l b w v.1 v.2 - hInt l b w u.1 u.2) := by
    intro u v hu1 hu2 hv1 hv2 hum hvm hadj
    by_cases hcut : isCut l b u v
    · refine ⟨?_, fun h => absurd hcut h⟩
      rcases hcut with (h | h | h | h) | (h | h | h | h)
      · have hj := hInt_step_cut hl hb hw (by omega) (hcut0 u.2 h.2.2.2)
        have hstep := (step_colOf hj).1
        rw [colOf_add_six] at hstep
        have hu1' : u.1 = b := h.1
        have hv1' : v.1 = b + 1 := h.2.1
        have hv2' : v.2 = u.2 := h.2.2.1.symm
        change colOf (hInt l b w u.1 u.2) ≠ colOf (hInt l b w v.1 v.2)
        rw [hu1', hv1', hv2']; exact hstep
      · have hj := hInt_step_cut hl hb hw (by omega) (hcut1 u.1 h.2.2.2.1 h.2.2.2.2)
        have hstep := (step_colOf hj).1
        rw [colOf_add_six] at hstep
        have hu2' : u.2 = b := h.1
        have hv2' : v.2 = b + 1 := h.2.1
        have hv1' : v.1 = u.1 := h.2.2.1.symm
        change colOf (hInt l b w u.1 u.2) ≠ colOf (hInt l b w v.1 v.2)
        rw [hu2', hv2', hv1']; exact hstep
      · omega
      · omega
      · omega
      · omega
      · have hj := hInt_step_cut hl hb hw (by omega) (hcut2 v.2 h.2.2.2.1 h.2.2.2.2)
        have hstep := (step_colOf hj).1
        rw [colOf_add_six] at hstep
        have hv1' : v.1 = 2 * p := h.1
        have hu1' : u.1 = 2 * p - 1 := h.2.1
        have hu2' : u.2 = v.2 := h.2.2.1.symm
        change colOf (hInt l b w u.1 u.2) ≠ colOf (hInt l b w v.1 v.2)
        rw [hu1', hu2', hv1']; exact hstep.symm
      · have hj := hInt_step_cut hl hb hw (by omega) (hcut3 v.1 h.2.2.2)
        have hstep := (step_colOf hj).1
        rw [colOf_add_six] at hstep
        have hv2' : v.2 = 2 * p := h.1
        have hu2' : u.2 = 2 * p - 1 := h.2.1
        have hu1' : u.1 = v.1 := h.2.2.1.symm
        change colOf (hInt l b w u.1 u.2) ≠ colOf (hInt l b w v.1 v.2)
        rw [hu1', hu2', hv2']; exact hstep.symm
    · have hj := hInt_step_noncut hl hb w hu1 hu2 hv1 hv2 hum hvm (by rcases hadj with h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h))) hcut
      exact ⟨(step_colOf hj).1, fun _ => (step_colOf hj).2⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · -- proper l b f
    intro x hx y hy hm
    constructor
    · intro hxlt hmx
      exact (hedge_step (x, y) (x + 1, y) hx hy (by omega) hy hm hmx (Or.inl ⟨rfl, rfl⟩)).1
    · intro hylt hmy
      exact (hedge_step (x, y) (x, y + 1) hx hy hx (by omega) hm hmy (Or.inr ⟨rfl, rfl⟩)).1
  · -- rim l b f
    intro x hx y hy hrim_pt
    have hpot_val : ∃ c : Int, hPot l b w (x, y) = 6 * c := by
      by_cases h0 : (y = 0 ∧ x ≤ b) ∨ (x = 0 ∧ y < 2 * p)
      · exact ⟨0, by rw [hPot_rim_R0 hl hb hw h0]; omega⟩
      · by_cases h1 : (y = 0 ∧ b < x) ∨ (x = D ∧ y ≤ b)
        · have hr : ((rotPt (2 * (b + l) + b) (x, y)).2 = 0 ∧ (rotPt (2 * (b + l) + b) (x, y)).1 ≤ b) ∨
                    ((rotPt (2 * (b + l) + b) (x, y)).1 = 0 ∧ (rotPt (2 * (b + l) + b) (x, y)).2 < 2 * p) := by dsimp [rotPt, D, p]; omega
          have h := hPot_rim_R0 hl hb hw1 hr
          rw [Prod.mk.eta] at h
          have hs' := hPot_rot hl hb hw.1 (pt := (x, y)) hx hy
          exact ⟨-w (0, 0), by omega⟩
        · by_cases h2 : (x = D ∧ b < y) ∨ (y = D ∧ 2 * p ≤ x)
          · have hr : ((rotPt (2 * (b + l) + b) (rotPt (2 * (b + l) + b) (x, y))).2 = 0 ∧ (rotPt (2 * (b + l) + b) (rotPt (2 * (b + l) + b) (x, y))).1 ≤ b) ∨
                      ((rotPt (2 * (b + l) + b) (rotPt (2 * (b + l) + b) (x, y))).1 = 0 ∧ (rotPt (2 * (b + l) + b) (rotPt (2 * (b + l) + b) (x, y))).2 < 2 * p) := by dsimp [rotPt, D, p]; omega
            have h := hPot_rim_R0 hl hb hw2 hr
            rw [Prod.mk.eta] at h
            have hs1 := hPot_rot hl hb hw.1 (pt := (x, y)) hx hy
            have hs2 := hPot_rot hl hb hw1.1 (pt := rotPt (2 * (b + l) + b) (x, y)) (by dsimp [rotPt]; omega) (by dsimp [rotPt]; omega)
            dsimp only [rotW] at hs2
            exact ⟨-(w (0, 0) + w (1, 0)), by omega⟩
          · have hr : ((rotPt (2 * (b + l) + b) (rotPt (2 * (b + l) + b) (rotPt (2 * (b + l) + b) (x, y)))).2 = 0 ∧ (rotPt (2 * (b + l) + b) (rotPt (2 * (b + l) + b) (rotPt (2 * (b + l) + b) (x, y)))).1 ≤ b) ∨
                      ((rotPt (2 * (b + l) + b) (rotPt (2 * (b + l) + b) (rotPt (2 * (b + l) + b) (x, y)))).1 = 0 ∧ (rotPt (2 * (b + l) + b) (rotPt (2 * (b + l) + b) (rotPt (2 * (b + l) + b) (x, y)))).2 < 2 * p) := by dsimp [rotPt, D, p]; omega
            have h := hPot_rim_R0 hl hb hw3 hr
            rw [Prod.mk.eta] at h
            have hs1 := hPot_rot hl hb hw.1 (pt := (x, y)) hx hy
            have hs2 := hPot_rot hl hb hw1.1 (pt := rotPt (2 * (b + l) + b) (x, y)) (by dsimp [rotPt]; omega) (by dsimp [rotPt]; omega)
            have hs3 := hPot_rot hl hb hw2.1 (pt := rotPt (2 * (b + l) + b) (rotPt (2 * (b + l) + b) (x, y))) (by dsimp [rotPt]; omega) (by dsimp [rotPt]; omega)
            dsimp only [rotW] at hs2 hs3
            exact ⟨w (0, 1), by have := hw.1; omega⟩
    obtain ⟨c, hc⟩ := hpot_val
    dsimp only [f, colOf, hInt]
    rw [hc]
    split_ifs <;> omega
  · -- face f q = 6 * w q via telescoping hInt around each hole!
    have htele_h : ∀ (x0 y dx : Nat),
        x0 + dx ≤ D → y ≤ D →
        (∀ i < dx, mesh l b (x0 + i) y ∧ mesh l b (x0 + i + 1) y ∧ ¬ isCut l b (x0 + i, y) (x0 + i + 1, y)) →
        (∑ i ∈ Finset.range dx, step (f (x0 + i) y) (f (x0 + i + 1) y)) =
          hInt l b w (x0 + dx) y - hInt l b w x0 y := by
      intro x0 y dx hxD hyD hok
      induction dx with
      | zero => simp
      | succ dx ih =>
        rw [Finset.sum_range_succ, ih (by omega) (fun i hi => hok i (Nat.lt_succ_of_lt hi))]
        have hstep := (hedge_step (x0 + dx, y) (x0 + dx + 1, y) (by omega) hyD (by omega) hyD
          (hok dx (Nat.lt_succ_self dx)).1 (hok dx (Nat.lt_succ_self dx)).2.1 (Or.inl ⟨rfl, rfl⟩)).2
          (hok dx (Nat.lt_succ_self dx)).2.2
        rw [hstep, show x0 + (dx + 1) = x0 + dx + 1 by omega]; ring
    have htele_v : ∀ (x y0 dy : Nat),
        x ≤ D → y0 + dy ≤ D →
        (∀ j < dy, mesh l b x (y0 + j) ∧ mesh l b x (y0 + j + 1) ∧ ¬ isCut l b (x, y0 + j) (x, y0 + j + 1)) →
        (∑ j ∈ Finset.range dy, step (f x (y0 + j)) (f x (y0 + j + 1))) =
          hInt l b w x (y0 + dy) - hInt l b w x y0 := by
      intro x y0 dy hxD hyD hok
      induction dy with
      | zero => simp
      | succ dy ih =>
        rw [Finset.sum_range_succ, ih (by omega) (fun j hj => hok j (Nat.lt_succ_of_lt hj))]
        have hstep := (hedge_step (x, y0 + dy) (x, y0 + dy + 1) hxD (by omega) hxD (by omega)
          (hok dy (Nat.lt_succ_self dy)).1 (hok dy (Nat.lt_succ_self dy)).2.1 (Or.inr ⟨rfl, rfl⟩)).2
          (hok dy (Nat.lt_succ_self dy)).2.2
        rw [hstep, show y0 + (dy + 1) = y0 + dy + 1 by omega]; ring
    rintro ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
    have hq : (q1 = 0 ∧ q2 = 0) ∨ (q1 = 0 ∧ q2 = 1) ∨ (q1 = 1 ∧ q2 = 0) ∨ (q1 = 1 ∧ q2 = 1) := by omega
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- Hole (0, 0)
      change rectBdry f (0 * p + b) (0 * p + b) l l = 6 * w (0, 0)
      simp only [zero_mul, zero_add]
      dsimp only [rectBdry]; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      have hbot : (∑ i ∈ Finset.range l, step (f (b + i) b) (f (b + i + 1) b)) =
          step (f b b) (f (b + 1) b) + ∑ i ∈ Finset.range (l - 1), step (f ((b + 1) + i) b) (f ((b + 1) + i + 1) b) := by
        have h1 : l = 1 + (l - 1) := by omega
        conv_lhs => rw [h1, Finset.sum_range_add]
        simp only [Finset.sum_range_one, Nat.add_zero]
        congr 1; refine Finset.sum_congr rfl (fun i _ => by simp only [Nat.add_assoc])
      have hbot_first : step (f b b) (f (b + 1) b) = hInt l b w (b + 1) b - hInt l b w b b + 6 * w (0, 0) := by
        have hj := hInt_step_cut hl hb hw (by omega) (hcut0 b le_rfl)
        have hs := (step_colOf hj).2
        rw [colOf_add_six] at hs; dsimp only at hs; change step (colOf (hInt l b w b b)) (colOf (hInt l b w (b + 1) b)) = _; rw [hs]; omega
      have hbot_rest := htele_h (b + 1) b (l - 1) (by omega) (by omega) (fun i hi =>
        ⟨mesh_band_y (by omega) (Or.inl le_rfl), mesh_band_y (by omega) (Or.inl le_rfl), by dsimp [isCut, isCutDir]; omega⟩)
      have htop := htele_h b (b + l) l (by omega) (by omega) (fun i hi =>
        ⟨mesh_band_y (by omega) (Or.inr (Or.inl ⟨le_rfl, by omega⟩)), mesh_band_y (by omega) (Or.inr (Or.inl ⟨le_rfl, by omega⟩)), by dsimp [isCut, isCutDir]; omega⟩)
      have hright := htele_v (b + l) b l (by omega) (by omega) (fun j hj =>
        ⟨mesh_band_x (by omega) (Or.inr (Or.inl ⟨le_rfl, by omega⟩)), mesh_band_x (by omega) (Or.inr (Or.inl ⟨le_rfl, by omega⟩)), by dsimp [isCut, isCutDir]; omega⟩)
      have hleft := htele_v b b l (by omega) (by omega) (fun j hj =>
        ⟨mesh_band_x (by omega) (Or.inl le_rfl), mesh_band_x (by omega) (Or.inl le_rfl), by dsimp [isCut, isCutDir]; omega⟩)
      rw [hbot, hbot_first, hbot_rest, htop, hright, hleft]
      rw [show b + 1 + (l - 1) = b + l by omega]; omega
    · -- Hole (0, 1)
      change rectBdry f (0 * p + b) (1 * p + b) l l = 6 * w (0, 1)
      simp only [zero_mul, zero_add, one_mul]
      dsimp only [rectBdry]; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      have hleft : (∑ j ∈ Finset.range l, step (f b (p + b + j)) (f b (p + b + j + 1))) =
          (∑ j ∈ Finset.range (l - 1), step (f b (p + b + j)) (f b (p + b + j + 1))) + step (f b (2 * p - 1)) (f b (2 * p)) := by
        have h1 : l = (l - 1) + 1 := by omega
        conv_lhs => rw [h1, Finset.sum_range_succ]
        rw [show p + b + (l - 1) = 2 * p - 1 by omega, show 2 * p - 1 + 1 = 2 * p by omega]
      have hleft_last : step (f b (2 * p - 1)) (f b (2 * p)) = hInt l b w b (2 * p) - hInt l b w b (2 * p - 1) - 6 * w (0, 1) := by
        have hj := hInt_step_cut hl hb hw (by omega) (hcut3 b le_rfl)
        have h1 := step_colOf hj
        rw [colOf_add_six] at h1
        have hanti := step_antisymm h1.1
        change step (f b (2 * p)) (f b (2 * p - 1)) + step (f b (2 * p - 1)) (f b (2 * p)) = 0 at hanti
        have hs : step (f b (2 * p)) (f b (2 * p - 1)) = hInt l b w b (2 * p - 1) + 6 * w (0, 1) - hInt l b w b (2 * p) := h1.2
        omega
      have hleft_rest := htele_v b (p + b) (l - 1) (by omega) (by omega) (fun j hj =>
        ⟨mesh_band_x (by omega) (Or.inl le_rfl), mesh_band_x (by omega) (Or.inl le_rfl), by dsimp [isCut, isCutDir]; omega⟩)
      have hbot := htele_h b (p + b) l (by omega) (by omega) (fun i hi =>
        ⟨mesh_band_y (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)), mesh_band_y (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)), by dsimp [isCut, isCutDir]; omega⟩)
      have htop := htele_h b (p + b + l) l (by omega) (by omega) (fun i hi =>
        ⟨mesh_band_y (by omega) (Or.inr (Or.inr ⟨by omega, by omega⟩)), mesh_band_y (by omega) (Or.inr (Or.inr ⟨by omega, by omega⟩)), by dsimp [isCut, isCutDir]; omega⟩)
      have hright := htele_v (b + l) (p + b) l (by omega) (by omega) (fun j hj =>
        ⟨mesh_band_x (by omega) (Or.inr (Or.inl ⟨le_rfl, by omega⟩)), mesh_band_x (by omega) (Or.inr (Or.inl ⟨le_rfl, by omega⟩)), by dsimp [isCut, isCutDir]; omega⟩)
      rw [hleft, hleft_last, hleft_rest, hbot, htop, hright]
      rw [show p + b + (l - 1) = 2 * p - 1 by omega, show p + b + l = 2 * p by omega]; omega
    · -- Hole (1, 0)
      change rectBdry f (1 * p + b) (0 * p + b) l l = 6 * w (1, 0)
      simp only [zero_mul, zero_add, one_mul]
      dsimp only [rectBdry]; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      have hright : (∑ j ∈ Finset.range l, step (f (p + b + l) (b + j)) (f (p + b + l) (b + j + 1))) =
          step (f (2 * p) b) (f (2 * p) (b + 1)) + ∑ j ∈ Finset.range (l - 1), step (f (2 * p) ((b + 1) + j)) (f (2 * p) ((b + 1) + j + 1)) := by
        rw [show p + b + l = 2 * p by omega]
        have h1 : l = 1 + (l - 1) := by omega
        conv_lhs => rw [h1, Finset.sum_range_add]
        simp only [Finset.sum_range_one, Nat.add_zero]
        congr 1; refine Finset.sum_congr rfl (fun j _ => by simp only [Nat.add_assoc])
      have hright_first : step (f (2 * p) b) (f (2 * p) (b + 1)) =
          hInt l b w (2 * p) (b + 1) - hInt l b w (2 * p) b + 6 * w (1, 0) := by
        have hj := hInt_step_cut hl hb hw (by omega) (hcut1 (2 * p) le_rfl (by omega))
        have hs := (step_colOf hj).2
        rw [colOf_add_six] at hs; dsimp only at hs; change step (colOf (hInt l b w (2 * p) b)) (colOf (hInt l b w (2 * p) (b + 1))) = _; rw [hs]; omega
      have hright_rest := htele_v (2 * p) (b + 1) (l - 1) (by omega) (by omega) (fun j hj =>
        ⟨mesh_band_x (by omega) (Or.inr (Or.inr ⟨le_rfl, by omega⟩)), mesh_band_x (by omega) (Or.inr (Or.inr ⟨le_rfl, by omega⟩)), by dsimp [isCut, isCutDir]; omega⟩)
      have hbot := htele_h (p + b) b l (by omega) (by omega) (fun i hi =>
        ⟨mesh_band_y (by omega) (Or.inl le_rfl), mesh_band_y (by omega) (Or.inl le_rfl), by dsimp [isCut, isCutDir]; omega⟩)
      have htop := htele_h (p + b) (b + l) l (by omega) (by omega) (fun i hi =>
        ⟨mesh_band_y (by omega) (Or.inr (Or.inl ⟨le_rfl, by omega⟩)), mesh_band_y (by omega) (Or.inr (Or.inl ⟨le_rfl, by omega⟩)), by dsimp [isCut, isCutDir]; omega⟩)
      have hleft := htele_v (p + b) b l (by omega) (by omega) (fun j hj =>
        ⟨mesh_band_x (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)), mesh_band_x (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)), by dsimp [isCut, isCutDir]; omega⟩)
      rw [hright, hright_first, hright_rest, hbot, htop, hleft]
      rw [show b + 1 + (l - 1) = b + l by omega, show p + b + l = 2 * p by omega]; omega
    · -- Hole (1, 1)
      change rectBdry f (1 * p + b) (1 * p + b) l l = 6 * w (1, 1)
      simp only [one_mul]
      dsimp only [rectBdry]; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      have htop : (∑ i ∈ Finset.range l, step (f (p + b + i) (p + b + l)) (f (p + b + i + 1) (p + b + l))) =
          (∑ i ∈ Finset.range (l - 1), step (f (p + b + i) (2 * p)) (f (p + b + i + 1) (2 * p))) + step (f (2 * p - 1) (2 * p)) (f (2 * p) (2 * p)) := by
        rw [show p + b + l = 2 * p by omega]
        have h1 : l = (l - 1) + 1 := by omega
        conv_lhs => rw [h1, Finset.sum_range_succ]
        rw [show p + b + (l - 1) = 2 * p - 1 by omega, show 2 * p - 1 + 1 = 2 * p by omega]
      have htop_last : step (f (2 * p - 1) (2 * p)) (f (2 * p) (2 * p)) =
          hInt l b w (2 * p) (2 * p) - hInt l b w (2 * p - 1) (2 * p) - 6 * w (1, 1) := by
        have hj := hInt_step_cut hl hb hw (by omega) (hcut2 (2 * p) le_rfl (by omega))
        have h1 := step_colOf hj
        rw [colOf_add_six] at h1
        have hanti := step_antisymm h1.1
        change step (f (2 * p) (2 * p)) (f (2 * p - 1) (2 * p)) + step (f (2 * p - 1) (2 * p)) (f (2 * p) (2 * p)) = 0 at hanti
        have hs : step (f (2 * p) (2 * p)) (f (2 * p - 1) (2 * p)) = hInt l b w (2 * p - 1) (2 * p) + 6 * w (1, 1) - hInt l b w (2 * p) (2 * p) := h1.2
        omega
      have htop_rest := htele_h (p + b) (2 * p) (l - 1) (by omega) (by omega) (fun i hi =>
        ⟨mesh_band_y (by omega) (Or.inr (Or.inr ⟨le_rfl, by omega⟩)), mesh_band_y (by omega) (Or.inr (Or.inr ⟨le_rfl, by omega⟩)), by dsimp [isCut, isCutDir]; omega⟩)
      have hbot := htele_h (p + b) (p + b) l (by omega) (by omega) (fun i hi =>
        ⟨mesh_band_y (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)), mesh_band_y (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)), by dsimp [isCut, isCutDir]; omega⟩)
      have hright := htele_v (p + b + l) (p + b) l (by omega) (by omega) (fun j hj =>
        ⟨mesh_band_x (by omega) (Or.inr (Or.inr ⟨by omega, by omega⟩)), mesh_band_x (by omega) (Or.inr (Or.inr ⟨by omega, by omega⟩)), by dsimp [isCut, isCutDir]; omega⟩)
      have hleft := htele_v (p + b) (p + b) l (by omega) (by omega) (fun j hj =>
        ⟨mesh_band_x (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)), mesh_band_x (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)), by dsimp [isCut, isCutDir]; omega⟩)
      rw [htop, htop_last, htop_rest, hbot, hright, hleft]
      rw [show p + b + (l - 1) = 2 * p - 1 by omega, show p + b + l = 2 * p by omega]; omega

private lemma validW_of_conds {l b : Nat} {w : Fin 2 × Fin 2 → Int}
    (hsum : (∑ q : Fin 2 × Fin 2, w q) = 0)
    (hind : ∀ q : Fin 2 × Fin 2, |6 * w q| ≤ (min (4 * l) (2 * (b + l)) : Nat))
    (hpair : ∀ q t : Fin 2 × Fin 2, q ≠ t → (q.1 = t.1 ∨ q.2 = t.2) →
      |6 * (w q + w t)| ≤ (2 * ((2 * (b + l) + b) / 2) : Nat)) :
    validW l b w := by
  have hsum' : w (0, 0) + w (1, 0) + w (0, 1) + w (1, 1) = 0 := by
    rw [Fintype.sum_prod_type] at hsum; simp [Fin.sum_univ_two] at hsum; omega
  have hcast : ((min (4 * l) (2 * (b + l)) : Nat) : Int) = min (4 * l : Int) (2 * (b + l : Int)) := by
    omega
  refine ⟨hsum', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hind (0, 0); rw [hcast] at this; exact this
  · have := hind (1, 0); rw [hcast] at this; exact this
  · have := hind (1, 1); rw [hcast] at this; exact this
  · have := hind (0, 1); rw [hcast] at this; exact this
  · exact hpair (0, 0) (1, 0) (by decide) (Or.inr rfl)
  · exact hpair (0, 0) (0, 1) (by decide) (Or.inl rfl)


private lemma attainable_iff {l b : Nat} (hl : 2 ≤ l) (hb : 0 < b) (w : Fin 2 × Fin 2 → Int) :
    (∃ f : Nat → Nat → Fin 3, proper l b f ∧ rim l b f ∧
      ∀ q : Fin 2 × Fin 2, rectBdry f (q.1.val * (b + l) + b) (q.2.val * (b + l) + b) l l = 6 * w q) ↔
    (∑ q : Fin 2 × Fin 2, w q) = 0 ∧
    (∀ q : Fin 2 × Fin 2, |6 * w q| ≤ (min (4 * l) (2 * (b + l)) : Nat)) ∧
    (∀ q t : Fin 2 × Fin 2, q ≠ t → (q.1 = t.1 ∨ q.2 = t.2) →
      |6 * (w q + w t)| ≤ (2 * ((2 * (b + l) + b) / 2) : Nat)) := by
  constructor
  · rintro ⟨f, hf, hrim, hface⟩
    exact part_fwd hl hb w f hf hrim hface
  · rintro ⟨hsum, hind, hpair⟩
    exact part_bwd hl hb (validW_of_conds hsum hind hpair)

private lemma corollary_2137 (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    let l := 6 * a
    let p := b + l
    let D := 2 * p + b
    let F := Fin 2 × Fin 2
    let att := fun (w : F → Int) =>
      ∃ f : Nat → Nat → Fin 3, proper l b f ∧ rim l b f ∧
        ∀ q : F, rectBdry f (q.1.val * p + b) (q.2.val * p + b) l l = 6 * w q
    let K : Int := (min (4 * a) (2 * a + b / 3) : Nat)
    let bad := fun (q : F) => if q.2.val = 0 then K else -K
    (b < 2 * l →
      (∑ q : F, bad q) = 0 ∧ ¬ att bad ∧
      (∀ q : F, ∃ w : F → Int, att w ∧ w q = bad q) ∧
      (∀ q t : F, ∃ w : F → Int, att w ∧ w q - w t = bad q - bad t)) ∧
    (2 * l ≤ b → ∀ w : F → Int, att w ↔
      (∑ q : F, w q) = 0 ∧ ∀ q, |w q| ≤ 4 * (a : Int)) := by
  intro l p D F att K bad
  have hl : 2 ≤ l := by dsimp [l]; omega
  have hK6 : 6 * K ≤ (min (4 * l) (2 * (b + l)) : Nat) := by
    dsimp only [K, l]; omega
  have hK2p : 6 * K ≤ (2 * ((2 * (b + l) + b) / 2) : Nat) := by
    dsimp only [K, l]; omega
  have hK0 : 0 ≤ K := by dsimp only [K]; omega
  have hpair_att : ∀ (q t : F), q ≠ t → bad t = -bad q →
      att (fun r => if r = q then bad q else if r = t then bad t else 0) := by
    intro q t hne hneg
    dsimp only [att, p]
    rw [attainable_iff hl hb]
    have hsum : (∑ r : F, if r = q then bad q else if r = t then bad t else 0) = 0 := by
      have h1 : ∀ r : F, (if r = q then bad q else if r = t then bad t else 0) =
          (if r = q then bad q else 0) + (if r = t then bad t else 0) := by
        intro r
        by_cases hrq : r = q
        · subst hrq; simp [hne]
        · by_cases hrt : r = t
          · subst hrt; simp [hrq]
          · simp [hrq, hrt]
      simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      omega
    refine ⟨hsum, ?_, ?_⟩
    · intro r
      by_cases hrq : r = q
      · rw [if_pos hrq]; dsimp only [bad]; split_ifs <;> rw [abs_le] <;> omega
      · by_cases hrt : r = t
        · rw [if_neg hrq, if_pos hrt]; dsimp only [bad]; split_ifs <;> rw [abs_le] <;> omega
        · rw [if_neg hrq, if_neg hrt]; simp; omega
    · intro u v huv _
      have hba : |bad q| ≤ K := by dsimp only [bad]; split_ifs <;> rw [abs_le] <;> omega
      rw [abs_le] at hba
      by_cases huq : u = q
      · subst huq
        have hvq : v ≠ u := huv.symm
        by_cases hvt : v = t
        · subst hvt; simp only [↓reduceIte, hvq, hne.symm]; rw [abs_le]; omega
        · simp only [↓reduceIte, hvq, hvt]; rw [abs_le]; omega
      · by_cases hut : u = t
        · subst hut
          have hvt : v ≠ u := huv.symm
          by_cases hvq : v = q
          · subst hvq; simp only [↓reduceIte, huq, hvt]; rw [abs_le]; omega
          · simp only [↓reduceIte, huq, hvq, hvt]; rw [abs_le]; omega
        · by_cases hvq : v = q
          · subst hvq; simp only [↓reduceIte, huq, hut]; rw [abs_le]; omega
          · by_cases hvt : v = t
            · subst hvt; simp only [↓reduceIte, huq, hut, hvq]; rw [abs_le]; omega
            · simp only [↓reduceIte, huq, hut, hvq, hvt]; rw [abs_le]; omega
  constructor
  · intro hblt
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Fintype.sum_prod_type]; simp [Fin.sum_univ_two, bad]
    · intro hatt
      have h := (attainable_iff hl hb bad).1 hatt
      have hp := h.2.2 (0, 0) (1, 0) (by decide) (Or.inr rfl)
      dsimp only [bad] at hp
      simp only [Fin.val_zero, ↓reduceIte] at hp
      rw [abs_le] at hp
      dsimp only [K, l] at hp hblt
      omega
    · intro q
      let t : F := (q.1, ⟨1 - q.2.val, by omega⟩)
      have hne : q ≠ t := by
        intro heq; have := congrArg (fun z : F => z.2.val) heq; dsimp only [t] at this; omega
      have hneg : bad t = -bad q := by
        dsimp only [bad, t]
        have hq2 : q.2.val = 0 ∨ q.2.val = 1 := by omega
        rcases hq2 with h0 | h1
        · simp [h0]
        · simp [h1]
      refine ⟨fun r => if r = q then bad q else if r = t then bad t else 0, hpair_att q t hne hneg, ?_⟩
      simp
    · intro q t
      by_cases hsame : q.2.val = t.2.val
      · refine ⟨fun _ => 0, ?_, ?_⟩
        · dsimp only [att, p]; rw [attainable_iff hl hb]
          refine ⟨by simp, fun _ => by simp; omega, fun _ _ _ _ => by simp; omega⟩
        · dsimp only [bad]; simp [hsame]
      · have hne : q ≠ t := by intro heq; apply hsame; rw [heq]
        have hneg : bad t = -bad q := by
          dsimp only [bad]
          have hq2 : q.2.val = 0 ∨ q.2.val = 1 := by omega
          have ht2 : t.2.val = 0 ∨ t.2.val = 1 := by omega
          rcases hq2 with h0 | h1 <;> rcases ht2 with k0 | k1 <;> simp_all
        refine ⟨fun r => if r = q then bad q else if r = t then bad t else 0, hpair_att q t hne hneg, ?_⟩
        simp [hne.symm]
  · intro hble w
    dsimp only [att, p]
    rw [attainable_iff hl hb w]
    constructor
    · rintro ⟨hsum, hind, _⟩
      refine ⟨hsum, fun q => ?_⟩
      have hq := hind q
      rw [abs_le] at hq ⊢
      dsimp only [l, p] at hq hble
      omega
    · rintro ⟨hsum, hbd⟩
      refine ⟨hsum, ?_, ?_⟩
      · intro q
        have hq := hbd q
        rw [abs_le] at hq ⊢
        dsimp only [l, p] at hble ⊢
        omega
      · intro q t _ _
        have hq := hbd q; have ht := hbd t
        rw [abs_le] at hq ht ⊢
        dsimp only [l, p, D] at hble ⊢
        omega

end PEqualNP.Outside.L_lib_2137_aux

theorem PEqualNP.Outside.L_lib_2137 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ a b : Nat, 0 < a → 0 < b →
      let l := 6*a
      let p := b+l
      let D := 2*p+b
      let C := Nat → Nat → Fin 3
      let F := Fin 2 × Fin 2
      let mesh := fun (x y : Nat) => x % p ≤ b ∨ y % p ≤ b
      let proper := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
        (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
        (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
      let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D,
        (x = 0 ∨ x = D ∨ y = 0 ∨ y = D) → (f x y).val = (x+y) % 2
      let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
      let face := fun (f : C) (q : F) =>
        let x := q.1.val*p+b
        let y := q.2.val*p+b
        ∑ i ∈ Finset.range l,
          (step (f (x+i) y) (f (x+i+1) y) + step (f (x+l) (y+i)) (f (x+l) (y+i+1)) -
           step (f (x+i) (y+l)) (f (x+i+1) (y+l)) - step (f x (y+i)) (f x (y+i+1)))
      let attainable := fun (w : F → Int) =>
        ∃ f : C, proper f ∧ rim f ∧ ∀ q, face f q = 6*w q
      let K : Int := (min (4*a) (2*a+b/3) : Nat)
      let bad := fun (q : F) => if q.2.val = 0 then K else -K
      (b < 2*l →
        (∑ q : F, bad q) = 0 ∧ ¬ attainable bad ∧
        (∀ q : F, ∃ w : F → Int, attainable w ∧ w q = bad q) ∧
        (∀ q t : F, ∃ w : F → Int, attainable w ∧ w q - w t = bad q - bad t)) ∧
      (2*l ≤ b → ∀ w : F → Int, attainable w ↔
        (∑ q : F, w q) = 0 ∧ ∀ q, |w q| ≤ 4*(a : Int)) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro a b ha hb
  dsimp only
  have hstep_eq : ∀ u v : Fin 3,
      (if (u.val + 1) % 3 = v.val then (1 : Int) else -1) = PEqualNP.Outside.L_lib_2137_aux.step u v := by
    intro u v; unfold PEqualNP.Outside.L_lib_2137_aux.step
    by_cases h : (u.val + 1) % 3 = v.val <;> simp [h]
  have hatt_eq : ∀ w : Fin 2 × Fin 2 → Int,
      (∃ f : Nat → Nat → Fin 3,
        (∀ x ≤ 2 * (b + 6 * a) + b, ∀ y ≤ 2 * (b + 6 * a) + b, (x % (b + 6 * a) ≤ b ∨ y % (b + 6 * a) ≤ b) →
          (x < 2 * (b + 6 * a) + b → ((x + 1) % (b + 6 * a) ≤ b ∨ y % (b + 6 * a) ≤ b) → f x y ≠ f (x + 1) y) ∧
          (y < 2 * (b + 6 * a) + b → (x % (b + 6 * a) ≤ b ∨ (y + 1) % (b + 6 * a) ≤ b) → f x y ≠ f x (y + 1))) ∧
        (∀ x ≤ 2 * (b + 6 * a) + b, ∀ y ≤ 2 * (b + 6 * a) + b,
          (x = 0 ∨ x = 2 * (b + 6 * a) + b ∨ y = 0 ∨ y = 2 * (b + 6 * a) + b) → (f x y).val = (x + y) % 2) ∧
        ∀ q : Fin 2 × Fin 2,
          (∑ i ∈ Finset.range (6 * a),
            ((if ((f (q.1.val * (b + 6 * a) + b + i) (q.2.val * (b + 6 * a) + b)).val + 1) % 3 = (f (q.1.val * (b + 6 * a) + b + i + 1) (q.2.val * (b + 6 * a) + b)).val then (1 : Int) else -1) +
             (if ((f (q.1.val * (b + 6 * a) + b + 6 * a) (q.2.val * (b + 6 * a) + b + i)).val + 1) % 3 = (f (q.1.val * (b + 6 * a) + b + 6 * a) (q.2.val * (b + 6 * a) + b + i + 1)).val then (1 : Int) else -1) -
             (if ((f (q.1.val * (b + 6 * a) + b + i) (q.2.val * (b + 6 * a) + b + 6 * a)).val + 1) % 3 = (f (q.1.val * (b + 6 * a) + b + i + 1) (q.2.val * (b + 6 * a) + b + 6 * a)).val then (1 : Int) else -1) -
             (if ((f (q.1.val * (b + 6 * a) + b) (q.2.val * (b + 6 * a) + b + i)).val + 1) % 3 = (f (q.1.val * (b + 6 * a) + b) (q.2.val * (b + 6 * a) + b + i + 1)).val then (1 : Int) else -1))) = 6 * w q) ↔
      (∃ f : Nat → Nat → Fin 3, PEqualNP.Outside.L_lib_2137_aux.proper (6 * a) b f ∧ PEqualNP.Outside.L_lib_2137_aux.rim (6 * a) b f ∧
        ∀ q : Fin 2 × Fin 2, PEqualNP.Outside.L_lib_2137_aux.rectBdry f (q.1.val * (b + 6 * a) + b) (q.2.val * (b + 6 * a) + b) (6 * a) (6 * a) = 6 * w q) := by
    intro w
    constructor
    · rintro ⟨f, hf, hrim, hface⟩
      refine ⟨f, hf, hrim, fun q => ?_⟩
      rw [← PEqualNP.Outside.L_lib_2137_aux.face_eq_rectBdry (6 * a) b f q]
      simpa only [hstep_eq] using hface q
    · rintro ⟨f, hf, hrim, hface⟩
      refine ⟨f, hf, hrim, fun q => ?_⟩
      simp only [hstep_eq]
      rw [PEqualNP.Outside.L_lib_2137_aux.face_eq_rectBdry (6 * a) b f q]
      exact hface q
  have hcor := PEqualNP.Outside.L_lib_2137_aux.corollary_2137 a b ha hb
  dsimp only at hcor
  have hbad_eq : ∀ q : Fin 2 × Fin 2,
      (if q.2.val = 0 then ((min (4 * a) (2 * a + b / 3) : Nat) : Int) else -((min (4 * a) (2 * a + b / 3) : Nat) : Int)) =
      (@ite Int (q.2.val = 0) (instDecidableEqNat _ _) ((min (4 * a) (2 * a + b / 3) : Nat) : Int) (-((min (4 * a) (2 * a + b / 3) : Nat) : Int))) := by
    intro q; by_cases h : q.2.val = 0 <;> simp [h]
  constructor
  · intro hblt
    have h1 := hcor.1 hblt
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [hbad_eq]; exact h1.1
    · intro h
      have h' : ∃ f : Nat → Nat → Fin 3, PEqualNP.Outside.L_lib_2137_aux.proper (6 * a) b f ∧ PEqualNP.Outside.L_lib_2137_aux.rim (6 * a) b f ∧
          ∀ q : Fin 2 × Fin 2, PEqualNP.Outside.L_lib_2137_aux.rectBdry f (q.1.val * (b + 6 * a) + b) (q.2.val * (b + 6 * a) + b) (6 * a) (6 * a) =
          6 * (@ite Int (q.2.val = 0) (instDecidableEqNat _ _) ((min (4 * a) (2 * a + b / 3) : Nat) : Int) (-((min (4 * a) (2 * a + b / 3) : Nat) : Int))) := by
        have := (hatt_eq _).1 h
        simpa only [hbad_eq] using this
      exact h1.2.1 h'
    · intro q
      obtain ⟨w, hw1, hw2⟩ := h1.2.2.1 q
      refine ⟨w, (hatt_eq w).2 hw1, ?_⟩
      rw [hbad_eq q]; exact hw2
    · intro q t
      obtain ⟨w, hw1, hw2⟩ := h1.2.2.2 q t
      refine ⟨w, (hatt_eq w).2 hw1, ?_⟩
      rw [hbad_eq q, hbad_eq t]; exact hw2
  · intro hble w
    rw [hatt_eq w]
    exact hcor.2 hble w
