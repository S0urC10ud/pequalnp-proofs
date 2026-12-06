import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.L_lib_2409_aux

open Classical

private lemma perm_apply_inv {α : Type*} (π : Equiv.Perm α) (x : α) : π (π⁻¹ x) = x :=
  π.apply_symm_apply x

private lemma rtg_mono {α : Type*} {r s : α → α → Prop}
    (h : ∀ a b, r a b → s a b) {a b : α} (hab : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen s a b := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (h _ _ hstep)

private lemma even_finset_sum {α : Type*} (s : Finset α) (f : α → Nat)
    (h : ∀ a ∈ s, Even (f a)) : Even (∑ a ∈ s, f a) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private lemma fin2_add_self (b : Fin 2) : b + 1 + 1 = b := by
  rcases b with ⟨_ | _ | n, hn⟩
  · rfl
  · rfl
  · omega

private lemma fin2_add_ne (b : Fin 2) : b + 1 ≠ b := by
  rcases b with ⟨_ | _ | n, hn⟩
  · intro h; have := congrArg Fin.val h; simp at this
  · intro h; have := congrArg Fin.val h; simp at this
  · omega

private lemma fin2_eq_or_add (a b : Fin 2) : a = b ∨ a = b + 1 := by
  rcases a with ⟨_ | _ | n, hn⟩ <;> rcases b with ⟨_ | _ | m, hm⟩
  · left; rfl
  · right; rfl
  · omega
  · right; rfl
  · left; rfl
  · omega
  · omega
  · omega
  · omega

/-! ### Part 1: Generic Bridge-Lift Counting Lemma -/

private def flip {C : Type*} (t : C × Fin 2) : C × Fin 2 :=
  (t.1, t.2 + 1)

private lemma flip_flip {C : Type*} (t : C × Fin 2) : flip (flip t) = t := by
  rcases t with ⟨c, b⟩
  exact Prod.ext rfl (fin2_add_self b)

private lemma flip_ne {C : Type*} (t : C × Fin 2) : flip t ≠ t := by
  intro h
  exact fin2_add_ne t.2 (congrArg Prod.snd h)

private def toggle {C : Type*} (b : Bool) (t : C × Fin 2) : C × Fin 2 :=
  if b then flip t else t

private lemma toggle_xor {C : Type*} (b1 b2 : Bool) (t : C × Fin 2) :
    toggle b1 (toggle b2 t) = toggle (xor b1 b2) t := by
  cases b1 <;> cases b2 <;> simp [toggle, flip_flip]

private lemma toggle_false {C : Type*} (t : C × Fin 2) : toggle false t = t := rfl

private lemma toggle_fst {C : Type*} (b : Bool) (t : C × Fin 2) : (toggle b t).1 = t.1 := by
  cases b <;> rfl

private def fiberPerm {C : Type*} (bits : C → Bool) : Equiv.Perm (C × Fin 2) where
  toFun t := toggle (bits t.1) t
  invFun t := toggle (bits t.1) t
  left_inv t := by dsimp only; rw [toggle_fst, toggle_xor]; simp [toggle_false]
  right_inv t := by dsimp only; rw [toggle_fst, toggle_xor]; simp [toggle_false]

private lemma fiberPerm_eq_iff {C : Type*} (p : Equiv.Perm (C × Fin 2))
    (h : ∀ t, t.1 = (p t).1) :
    p = fiberPerm (fun c => decide ((p (c, 0)).2 = 1)) := by
  apply Equiv.ext
  rintro ⟨c, b⟩
  have h0 : (p (c, 0)).1 = c := (h (c, 0)).symm
  have h1 : (p (c, 1)).1 = c := (h (c, 1)).symm
  have hne : (p (c, 0)).2 ≠ (p (c, 1)).2 := by
    intro heq
    have hp : p (c, 0) = p (c, 1) := Prod.ext (h0.trans h1.symm) heq
    have := p.injective hp
    simp at this
  apply Prod.ext
  · change (p (c, b)).1 = (toggle _ (c, b)).1
    rw [toggle_fst]; exact (h (c, b)).symm
  · change (p (c, b)).2 = (toggle (decide ((p (c, 0)).2 = 1)) (c, b)).2
    rcases b with ⟨_ | _ | n, hn⟩
    · have hb0 : (⟨0, hn⟩ : Fin 2) = 0 := rfl
      rw [hb0]
      rcases fin2_eq_or_add (p (c, 0)).2 0 with hx | hx
      · rw [hx]; rfl
      · rw [hx]; rfl
    · have hb1 : (⟨1, hn⟩ : Fin 2) = 1 := rfl
      rw [hb1]
      rcases fin2_eq_or_add (p (c, 0)).2 0 with hx | hx <;>
      rcases fin2_eq_or_add (p (c, 1)).2 0 with hy | hy
      · exfalso; exact hne (hx.trans hy.symm)
      · rw [hx, hy]; rfl
      · rw [hx, hy]; rfl
      · exfalso; exact hne (hx.trans hy.symm)
    · omega

private def src9 : Fin 9 → Fin 8 := ![0, 1, 2, 3, 4, 5, 6, 7, 0]
private def dst9 : Fin 9 → Fin 8 := ![1, 2, 3, 0, 5, 6, 7, 4, 4]

private def mkW {C : Type*} (bits : Fin 8 → C → Bool) (π : Equiv.Perm (C × Fin 2)) :
    Fin 9 → Equiv.Perm (C × Fin 2) := fun e =>
  if h : e.val < 8 then fiberPerm (bits ⟨e.val, h⟩) else π

private def monL {C : Type*} (bits : Fin 8 → C → Bool) (c : C) : Bool :=
  xor (xor (bits 0 c) (bits 1 c)) (xor (bits 2 c) (bits 3 c))

private def monR {C : Type*} (bits : Fin 8 → C → Bool) (c : C) : Bool :=
  xor (xor (bits 4 c) (bits 5 c)) (xor (bits 6 c) (bits 7 c))

private def redEdge {C : Type*} (π : Equiv.Perm (C × Fin 2)) (L R : C → Bool)
    (t u : C × Fin 2) : Prop :=
  (L t.1 = true ∧ u = flip t) ∨ (R (π t).1 = true ∧ u = π⁻¹ (flip (π t)))

private lemma redEdge_symm {C : Type*} (π : Equiv.Perm (C × Fin 2)) (L R : C → Bool)
    {t u : C × Fin 2} (h : redEdge π L R t u) : redEdge π L R u t := by
  rcases h with ⟨hL, rfl⟩ | ⟨hR, rfl⟩
  · left; exact ⟨hL, (flip_flip t).symm⟩
  · right
    simp only [perm_apply_inv, flip_flip]
    exact ⟨hR, by simp⟩

private def liftArc {C : Type*} (w : Fin 9 → Equiv.Perm (C × Fin 2))
    (x y : Fin 8 × (C × Fin 2)) : Prop :=
  ∃ e, x.1 = src9 e ∧ y.1 = dst9 e ∧ w e x.2 = y.2

private def liftSymm {C : Type*} (w : Fin 9 → Equiv.Perm (C × Fin 2))
    (x y : Fin 8 × (C × Fin 2)) : Prop :=
  liftArc w x y ∨ liftArc w y x

private def prefL {C : Type*} (bits : Fin 8 → C → Bool) (v : Fin 4) (c : C) : Bool :=
  match v.val with
  | 0 => false
  | 1 => bits 0 c
  | 2 => xor (bits 0 c) (bits 1 c)
  | _ => xor (xor (bits 0 c) (bits 1 c)) (bits 2 c)

private def prefR {C : Type*} (bits : Fin 8 → C → Bool) (v : Fin 4) (c : C) : Bool :=
  match v.val with
  | 0 => false
  | 1 => bits 4 c
  | 2 => xor (bits 4 c) (bits 5 c)
  | _ => xor (xor (bits 4 c) (bits 5 c)) (bits 6 c)

private def proj {C : Type*} (bits : Fin 8 → C → Bool) (π : Equiv.Perm (C × Fin 2))
    (x : Fin 8 × (C × Fin 2)) : C × Fin 2 :=
  if h : x.1.val < 4 then
    toggle (prefL bits ⟨x.1.val, h⟩ x.2.1) x.2
  else
    π⁻¹ (toggle (prefR bits ⟨x.1.val - 4, by omega⟩ x.2.1) x.2)

private lemma proj_val {C : Type*} (bits : Fin 8 → C → Bool) (π : Equiv.Perm (C × Fin 2))
    (t : C × Fin 2) :
    proj bits π (0, t) = t ∧
    proj bits π (1, t) = toggle (bits 0 t.1) t ∧
    proj bits π (2, t) = toggle (xor (bits 0 t.1) (bits 1 t.1)) t ∧
    proj bits π (3, t) = toggle (xor (xor (bits 0 t.1) (bits 1 t.1)) (bits 2 t.1)) t ∧
    proj bits π (4, t) = π⁻¹ t ∧
    proj bits π (5, t) = π⁻¹ (toggle (bits 4 t.1) t) ∧
    proj bits π (6, t) = π⁻¹ (toggle (xor (bits 4 t.1) (bits 5 t.1)) t) ∧
    proj bits π (7, t) = π⁻¹ (toggle (xor (xor (bits 4 t.1) (bits 5 t.1)) (bits 6 t.1)) t) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma proj_arc_step {C : Type*} (bits : Fin 8 → C → Bool) (π : Equiv.Perm (C × Fin 2))
    {x y : Fin 8 × (C × Fin 2)} (h : liftArc (mkW bits π) x y) :
    proj bits π x = proj bits π y ∨
      redEdge π (monL bits) (monR bits) (proj bits π x) (proj bits π y) := by
  rcases h with ⟨e, hx, hy, hw⟩
  rcases x with ⟨vx, tx⟩
  rcases y with ⟨vy, ty⟩
  dsimp only at hx hy hw
  subst hx; subst hy; subst hw
  have hp := proj_val bits π
  fin_cases e
  · left; change proj bits π (0, tx) = proj bits π (1, toggle (bits 0 tx.1) tx)
    rw [(hp tx).1, (hp _).2.1, toggle_fst, toggle_xor, Bool.xor_self, toggle_false]
  · left; change proj bits π (1, tx) = proj bits π (2, toggle (bits 1 tx.1) tx)
    rw [(hp tx).2.1, (hp _).2.2.1, toggle_fst, toggle_xor]
    congr 1; cases bits 0 tx.1 <;> cases bits 1 tx.1 <;> rfl
  · left; change proj bits π (2, tx) = proj bits π (3, toggle (bits 2 tx.1) tx)
    rw [(hp tx).2.2.1, (hp _).2.2.2.1, toggle_fst, toggle_xor]
    congr 1; cases bits 0 tx.1 <;> cases bits 1 tx.1 <;> cases bits 2 tx.1 <;> rfl
  · change proj bits π (3, tx) = proj bits π (0, toggle (bits 3 tx.1) tx) ∨
      redEdge π (monL bits) (monR bits) (proj bits π (3, tx)) (proj bits π (0, toggle (bits 3 tx.1) tx))
    rw [(hp tx).2.2.2.1, (hp _).1]
    cases hL : monL bits tx.1
    · left
      congr 1; revert hL; unfold monL
      cases bits 0 tx.1 <;> cases bits 1 tx.1 <;> cases bits 2 tx.1 <;> cases bits 3 tx.1 <;> decide
    · right; left
      refine ⟨by rw [toggle_fst]; exact hL, ?_⟩
      change toggle (bits 3 tx.1) tx = toggle true (toggle (xor (xor (bits 0 tx.1) (bits 1 tx.1)) (bits 2 tx.1)) tx)
      rw [toggle_xor]; congr 1; revert hL; unfold monL
      cases bits 0 tx.1 <;> cases bits 1 tx.1 <;> cases bits 2 tx.1 <;> cases bits 3 tx.1 <;> decide
  · left; change proj bits π (4, tx) = proj bits π (5, toggle (bits 4 tx.1) tx)
    rw [(hp tx).2.2.2.2.1, (hp _).2.2.2.2.2.1, toggle_fst, toggle_xor, Bool.xor_self, toggle_false]
  · left; change proj bits π (5, tx) = proj bits π (6, toggle (bits 5 tx.1) tx)
    rw [(hp tx).2.2.2.2.2.1, (hp _).2.2.2.2.2.2.1, toggle_fst, toggle_xor]
    congr 2; cases bits 4 tx.1 <;> cases bits 5 tx.1 <;> rfl
  · left; change proj bits π (6, tx) = proj bits π (7, toggle (bits 6 tx.1) tx)
    rw [(hp tx).2.2.2.2.2.2.1, (hp _).2.2.2.2.2.2.2, toggle_fst, toggle_xor]
    congr 2; cases bits 4 tx.1 <;> cases bits 5 tx.1 <;> cases bits 6 tx.1 <;> rfl
  · change proj bits π (7, tx) = proj bits π (4, toggle (bits 7 tx.1) tx) ∨
      redEdge π (monL bits) (monR bits) (proj bits π (7, tx)) (proj bits π (4, toggle (bits 7 tx.1) tx))
    rw [(hp tx).2.2.2.2.2.2.2, (hp _).2.2.2.2.1]
    cases hR : monR bits tx.1
    · left
      congr 2; revert hR; unfold monR
      cases bits 4 tx.1 <;> cases bits 5 tx.1 <;> cases bits 6 tx.1 <;> cases bits 7 tx.1 <;> decide
    · right; right
      simp only [perm_apply_inv, toggle_fst]
      refine ⟨hR, ?_⟩
      congr 1
      change toggle (bits 7 tx.1) tx = toggle true (toggle (xor (xor (bits 4 tx.1) (bits 5 tx.1)) (bits 6 tx.1)) tx)
      rw [toggle_xor]; congr 1; revert hR; unfold monR
      cases bits 4 tx.1 <;> cases bits 5 tx.1 <;> cases bits 6 tx.1 <;> cases bits 7 tx.1 <;> decide
  · left; change proj bits π (0, tx) = proj bits π (4, π tx)
    rw [(hp tx).1, (hp _).2.2.2.2.1]
    simp

private lemma reach_to_base {C : Type*} (bits : Fin 8 → C → Bool) (π : Equiv.Perm (C × Fin 2))
    (x : Fin 8 × (C × Fin 2)) :
    Relation.ReflTransGen (liftSymm (mkW bits π)) (0, proj bits π x) x := by
  have hstep : ∀ (e : Fin 9) (t : C × Fin 2),
      liftSymm (mkW bits π) (src9 e, t) (dst9 e, mkW bits π e t) := fun e t => Or.inl ⟨e, rfl, rfl, rfl⟩
  have h01 : ∀ u, liftSymm (mkW bits π) (0, u) (1, toggle (bits 0 u.1) u) := fun u => hstep 0 u
  have h12 : ∀ u, liftSymm (mkW bits π) (1, u) (2, toggle (bits 1 u.1) u) := fun u => hstep 1 u
  have h23 : ∀ u, liftSymm (mkW bits π) (2, u) (3, toggle (bits 2 u.1) u) := fun u => hstep 2 u
  have h04 : ∀ u, liftSymm (mkW bits π) (0, u) (4, π u) := fun u => hstep 8 u
  have h45 : ∀ u, liftSymm (mkW bits π) (4, u) (5, toggle (bits 4 u.1) u) := fun u => hstep 4 u
  have h56 : ∀ u, liftSymm (mkW bits π) (5, u) (6, toggle (bits 5 u.1) u) := fun u => hstep 5 u
  have h67 : ∀ u, liftSymm (mkW bits π) (6, u) (7, toggle (bits 6 u.1) u) := fun u => hstep 6 u
  have hp := proj_val bits π
  rcases x with ⟨v, t⟩
  fin_cases v
  · change Relation.ReflTransGen _ (0, proj bits π (0, t)) (0, t)
    rw [(hp t).1]
  · change Relation.ReflTransGen _ (0, proj bits π (1, t)) (1, t)
    rw [(hp t).2.1]
    have h1 := h01 (toggle (bits 0 t.1) t)
    rw [toggle_fst, toggle_xor, Bool.xor_self, toggle_false] at h1
    exact Relation.ReflTransGen.single h1
  · change Relation.ReflTransGen _ (0, proj bits π (2, t)) (2, t)
    rw [(hp t).2.2.1]
    set u0 := toggle (xor (bits 0 t.1) (bits 1 t.1)) t
    have s1 := h01 u0
    have s2 := h12 (toggle (bits 0 u0.1) u0)
    have heq : toggle (bits 1 (toggle (bits 0 u0.1) u0).1) (toggle (bits 0 u0.1) u0) = t := by
      simp only [u0, toggle_fst, toggle_xor]
      cases bits 0 t.1 <;> cases bits 1 t.1 <;> rfl
    rw [heq] at s2
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single s1) s2
  · change Relation.ReflTransGen _ (0, proj bits π (3, t)) (3, t)
    rw [(hp t).2.2.2.1]
    set u0 := toggle (xor (xor (bits 0 t.1) (bits 1 t.1)) (bits 2 t.1)) t
    have s1 := h01 u0
    set u1 := toggle (bits 0 u0.1) u0
    have s2 := h12 u1
    set u2 := toggle (bits 1 u1.1) u1
    have s3 := h23 u2
    have heq : toggle (bits 2 u2.1) u2 = t := by
      simp only [u2, u1, u0, toggle_fst, toggle_xor]
      cases bits 0 t.1 <;> cases bits 1 t.1 <;> cases bits 2 t.1 <;> rfl
    rw [heq] at s3
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.single s1) s2) s3
  · change Relation.ReflTransGen _ (0, proj bits π (4, t)) (4, t)
    rw [(hp t).2.2.2.2.1]
    have s0 := h04 (π⁻¹ t)
    rw [perm_apply_inv] at s0
    exact Relation.ReflTransGen.single s0
  · change Relation.ReflTransGen _ (0, proj bits π (5, t)) (5, t)
    rw [(hp t).2.2.2.2.2.1]
    set u4 := toggle (bits 4 t.1) t
    have s0 := h04 (π⁻¹ u4)
    rw [perm_apply_inv] at s0
    have s1 := h45 u4
    have heq : toggle (bits 4 u4.1) u4 = t := by
      simp only [u4, toggle_fst, toggle_xor, Bool.xor_self, toggle_false]
    rw [heq] at s1
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single s0) s1
  · change Relation.ReflTransGen _ (0, proj bits π (6, t)) (6, t)
    rw [(hp t).2.2.2.2.2.2.1]
    set u4 := toggle (xor (bits 4 t.1) (bits 5 t.1)) t
    have s0 := h04 (π⁻¹ u4)
    rw [perm_apply_inv] at s0
    have s1 := h45 u4
    set u5 := toggle (bits 4 u4.1) u4
    have s2 := h56 u5
    have heq : toggle (bits 5 u5.1) u5 = t := by
      simp only [u5, u4, toggle_fst, toggle_xor]
      cases bits 4 t.1 <;> cases bits 5 t.1 <;> rfl
    rw [heq] at s2
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.single s0) s1) s2
  · change Relation.ReflTransGen _ (0, proj bits π (7, t)) (7, t)
    rw [(hp t).2.2.2.2.2.2.2]
    set u4 := toggle (xor (xor (bits 4 t.1) (bits 5 t.1)) (bits 6 t.1)) t
    have s0 := h04 (π⁻¹ u4)
    rw [perm_apply_inv] at s0
    have s1 := h45 u4
    set u5 := toggle (bits 4 u4.1) u4
    have s2 := h56 u5
    set u6 := toggle (bits 5 u5.1) u5
    have s3 := h67 u6
    have heq : toggle (bits 6 u6.1) u6 = t := by
      simp only [u6, u5, u4, toggle_fst, toggle_xor]
      cases bits 4 t.1 <;> cases bits 5 t.1 <;> cases bits 6 t.1 <;> rfl
    rw [heq] at s3
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.single s0) s1) s2) s3

private lemma lift_connected_iff_red {C : Type*} (bits : Fin 8 → C → Bool) (π : Equiv.Perm (C × Fin 2)) :
    (∀ x y : Fin 8 × (C × Fin 2), Relation.ReflTransGen (liftSymm (mkW bits π)) x y) ↔
      (∀ t u : C × Fin 2, Relation.ReflTransGen (redEdge π (monL bits) (monR bits)) t u) := by
  constructor
  · intro hconn t u
    have hp := hconn (0, t) (0, u)
    have hmap : ∀ x y, Relation.ReflTransGen (liftSymm (mkW bits π)) x y →
        Relation.ReflTransGen (redEdge π (monL bits) (monR bits)) (proj bits π x) (proj bits π y) := by
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ha | hb
        · rcases proj_arc_step bits π ha with heq | hred
          · rw [← heq]; exact ih
          · exact Relation.ReflTransGen.tail ih hred
        · rcases proj_arc_step bits π hb with heq | hred
          · rw [heq]; exact ih
          · exact Relation.ReflTransGen.tail ih (redEdge_symm π _ _ hred)
    simpa [(proj_val bits π t).1, (proj_val bits π u).1] using hmap (0, t) (0, u) hp
  · intro hred x y
    have hsymm_rtg : ∀ a b, Relation.ReflTransGen (liftSymm (mkW bits π)) a b →
        Relation.ReflTransGen (liftSymm (mkW bits π)) b a := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact Relation.ReflTransGen.head hstep.symm ih
    have hred_step : ∀ t u, redEdge π (monL bits) (monR bits) t u →
        Relation.ReflTransGen (liftSymm (mkW bits π)) (0, t) (0, u) := by
      intro t u htu
      have hstep : ∀ (e : Fin 9) (s : C × Fin 2),
          liftSymm (mkW bits π) (src9 e, s) (dst9 e, mkW bits π e s) := fun e s => Or.inl ⟨e, rfl, rfl, rfl⟩
      rcases htu with ⟨hL, rfl⟩ | ⟨hR, rfl⟩
      · have s0 : liftSymm (mkW bits π) (0, t) (1, toggle (bits 0 t.1) t) := hstep 0 t
        set t1 := toggle (bits 0 t.1) t
        have s1 : liftSymm (mkW bits π) (1, t1) (2, toggle (bits 1 t1.1) t1) := hstep 1 t1
        set t2 := toggle (bits 1 t1.1) t1
        have s2 : liftSymm (mkW bits π) (2, t2) (3, toggle (bits 2 t2.1) t2) := hstep 2 t2
        set t3 := toggle (bits 2 t2.1) t2
        have s3 : liftSymm (mkW bits π) (3, t3) (0, toggle (bits 3 t3.1) t3) := hstep 3 t3
        have heq : toggle (bits 3 t3.1) t3 = flip t := by
          change toggle (bits 3 t3.1) t3 = toggle true t
          simp only [t3, t2, t1, toggle_fst, toggle_xor]
          congr 1; revert hL; unfold monL
          cases bits 0 t.1 <;> cases bits 1 t.1 <;> cases bits 2 t.1 <;> cases bits 3 t.1 <;> decide
        rw [heq] at s3
        exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail
          (Relation.ReflTransGen.single s0) s1) s2) s3
      · have s0 : liftSymm (mkW bits π) (0, t) (4, π t) := hstep 8 t
        set t4 := π t
        have s1 : liftSymm (mkW bits π) (4, t4) (5, toggle (bits 4 t4.1) t4) := hstep 4 t4
        set t5 := toggle (bits 4 t4.1) t4
        have s2 : liftSymm (mkW bits π) (5, t5) (6, toggle (bits 5 t5.1) t5) := hstep 5 t5
        set t6 := toggle (bits 5 t5.1) t5
        have s3 : liftSymm (mkW bits π) (6, t6) (7, toggle (bits 6 t6.1) t6) := hstep 6 t6
        set t7 := toggle (bits 6 t6.1) t6
        have s4 : liftSymm (mkW bits π) (7, t7) (4, toggle (bits 7 t7.1) t7) := hstep 7 t7
        have heq : toggle (bits 7 t7.1) t7 = flip t4 := by
          change toggle (bits 7 t7.1) t7 = toggle true t4
          simp only [t7, t6, t5, toggle_fst, toggle_xor]
          congr 1; revert hR; unfold monR
          cases bits 4 t4.1 <;> cases bits 5 t4.1 <;> cases bits 6 t4.1 <;> cases bits 7 t4.1 <;> decide
        rw [heq] at s4
        have s5 : liftSymm (mkW bits π) (4, flip t4) (0, π⁻¹ (flip t4)) := by
          right; refine ⟨8, rfl, rfl, ?_⟩; change π (π⁻¹ (flip t4)) = flip t4; simp
        exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail
          (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail
            (Relation.ReflTransGen.single s0) s1) s2) s3) s4) s5
    have hbase : ∀ a b, Relation.ReflTransGen (redEdge π (monL bits) (monR bits)) a b →
        Relation.ReflTransGen (liftSymm (mkW bits π)) (0, a) (0, b) := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact ih.trans (hred_step _ _ hstep)
    exact (hsymm_rtg _ _ (reach_to_base bits π x)).trans
      ((hbase _ _ (hred (proj bits π x) (proj bits π y))).trans (reach_to_base bits π y))

private def fullConn {C : Type*} (π : Equiv.Perm (C × Fin 2)) : Prop :=
  ∀ t u : C × Fin 2, Relation.ReflTransGen (redEdge π (fun _ => true) (fun _ => true)) t u

private def edgeEnds {C : Type*} (π : Equiv.Perm (C × Fin 2)) (e : Bool × C) : (C × Fin 2) × (C × Fin 2) :=
  match e with
  | (false, c) => ((c, 0), (c, 1))
  | (true, c) => (π⁻¹ (c, 0), π⁻¹ (c, 1))

private lemma edgeEnds_ne {C : Type*} (π : Equiv.Perm (C × Fin 2)) (e : Bool × C) :
    (edgeEnds π e).1 ≠ (edgeEnds π e).2 := by
  rcases e with ⟨_ | _, c⟩
  · simp [edgeEnds]
  · simp only [edgeEnds]; intro h; have := π⁻¹.injective h; simp at this

private def redEdgeA {C : Type*} (π : Equiv.Perm (C × Fin 2)) (A : Finset (Bool × C))
    (t u : C × Fin 2) : Prop :=
  ∃ e ∈ A, (t = (edgeEnds π e).1 ∧ u = (edgeEnds π e).2) ∨ (t = (edgeEnds π e).2 ∧ u = (edgeEnds π e).1)

private lemma redEdge_iff_redEdgeA {C : Type*} [Fintype C]
    (π : Equiv.Perm (C × Fin 2)) (L R : C → Bool) (t u : C × Fin 2) :
    redEdge π L R t u ↔
      redEdgeA π (Finset.univ.filter (fun e : Bool × C => if e.1 then R e.2 = true else L e.2 = true)) t u := by
  constructor
  · rintro (⟨hL, rfl⟩ | ⟨hR, rfl⟩)
    · refine ⟨(false, t.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hL⟩, ?_⟩
      rcases t with ⟨c, b⟩
      rcases fin2_eq_or_add b 0 with rfl | rfl
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩
    · refine ⟨(true, (π t).1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hR⟩, ?_⟩
      generalize hpt : π t = p
      have ht : t = π⁻¹ p := by rw [← hpt]; simp
      rcases p with ⟨c, b⟩
      rcases fin2_eq_or_add b 0 with rfl | rfl
      · left; exact ⟨ht, rfl⟩
      · right; exact ⟨ht, rfl⟩
  · rintro ⟨⟨_ | _, c⟩, hA, hends⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true, ↓reduceIte] at hA
      left
      rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hA, rfl⟩
      · exact ⟨hA, by simp [edgeEnds, flip]⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte] at hA
      right
      rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [edgeEnds, flip, hA]
      · simp [edgeEnds, flip, hA]

private lemma comp_card_bound {C : Type*} [Fintype C]
    (π : Equiv.Perm (C × Fin 2)) (A : Finset (Bool × C)) :
    let comp := fun t : C × Fin 2 => Finset.univ.filter (fun u => Relation.ReflTransGen (redEdgeA π A) t u)
    Fintype.card (C × Fin 2) ≤ (Finset.univ.image comp).card + A.card := by
  induction A using Finset.induction_on with
  | empty =>
    dsimp only
    have hcomp : ∀ t : C × Fin 2, Finset.univ.filter (fun u => Relation.ReflTransGen (redEdgeA π ∅) t u) = {t} := by
      intro t; ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; induction h with
        | refl => rfl
        | tail _ hstep _ => rcases hstep with ⟨e, he, _⟩; simp at he
      · rintro rfl; exact Relation.ReflTransGen.refl
    have himg : (Finset.univ.image (fun t : C × Fin 2 =>
        Finset.univ.filter (fun u => Relation.ReflTransGen (redEdgeA π ∅) t u))).card =
        Fintype.card (C × Fin 2) := by
      have : Finset.univ.image (fun t : C × Fin 2 =>
          Finset.univ.filter (fun u => Relation.ReflTransGen (redEdgeA π ∅) t u)) =
          Finset.univ.image (fun t : C × Fin 2 => ({t} : Finset (C × Fin 2))) :=
        Finset.image_congr fun t _ => hcomp t
      rw [this, Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]
    simp [himg]
  | insert e s he ih =>
    dsimp only at ih ⊢
    let compS := fun t : C × Fin 2 => Finset.univ.filter (fun u => Relation.ReflTransGen (redEdgeA π s) t u)
    let compE := fun t : C × Fin 2 => Finset.univ.filter (fun u => Relation.ReflTransGen (redEdgeA π (insert e s)) t u)
    have hsymmS : ∀ {a b}, Relation.ReflTransGen (redEdgeA π s) a b → Relation.ReflTransGen (redEdgeA π s) b a := by
      intro a b h; induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs ih =>
        rcases hs with ⟨f, hf, h1 | h2⟩
        · exact Relation.ReflTransGen.head ⟨f, hf, Or.inr ⟨h1.2, h1.1⟩⟩ ih
        · exact Relation.ReflTransGen.head ⟨f, hf, Or.inl ⟨h2.2, h2.1⟩⟩ ih
    let u0 := (edgeEnds π e).1
    let v0 := (edgeEnds π e).2
    have hcomp_eq : ∀ t : C × Fin 2,
        compE t = compS t ∨ compE t = compS u0 ∪ compS v0 := by
      intro t
      have hsub : ∀ {a b}, Relation.ReflTransGen (redEdgeA π s) a b →
          Relation.ReflTransGen (redEdgeA π (insert e s)) a b := fun hab =>
        rtg_mono (fun _ _ ⟨f, hf, h⟩ => ⟨f, Finset.mem_insert_of_mem hf, h⟩) hab
      have huv : Relation.ReflTransGen (redEdgeA π (insert e s)) u0 v0 :=
        Relation.ReflTransGen.single ⟨e, Finset.mem_insert_self e s, Or.inl ⟨rfl, rfl⟩⟩
      have hvu : Relation.ReflTransGen (redEdgeA π (insert e s)) v0 u0 :=
        Relation.ReflTransGen.single ⟨e, Finset.mem_insert_self e s, Or.inr ⟨rfl, rfl⟩⟩
      have hsplit : ∀ {a b}, Relation.ReflTransGen (redEdgeA π (insert e s)) a b →
          Relation.ReflTransGen (redEdgeA π s) a b ∨
          ((Relation.ReflTransGen (redEdgeA π s) a u0 ∨ Relation.ReflTransGen (redEdgeA π s) a v0) ∧
           (Relation.ReflTransGen (redEdgeA π s) u0 b ∨ Relation.ReflTransGen (redEdgeA π s) v0 b)) := by
        intro a b hab
        induction hab with
        | refl => left; exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          rcases hstep with ⟨f, hf, hfends⟩
          rcases Finset.mem_insert.mp hf with rfl | hfs
          · right
            rcases hfends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases ih with h1 | ⟨h1, _⟩
              · exact ⟨Or.inl h1, Or.inr Relation.ReflTransGen.refl⟩
              · exact ⟨h1, Or.inr Relation.ReflTransGen.refl⟩
            · rcases ih with h1 | ⟨h1, _⟩
              · exact ⟨Or.inr h1, Or.inl Relation.ReflTransGen.refl⟩
              · exact ⟨h1, Or.inl Relation.ReflTransGen.refl⟩
          · have hs : redEdgeA π s _ _ := ⟨f, hfs, hfends⟩
            rcases ih with h1 | ⟨h1, h2 | h2⟩
            · left; exact Relation.ReflTransGen.tail h1 hs
            · right; exact ⟨h1, Or.inl (Relation.ReflTransGen.tail h2 hs)⟩
            · right; exact ⟨h1, Or.inr (Relation.ReflTransGen.tail h2 hs)⟩
      by_cases ht : Relation.ReflTransGen (redEdgeA π s) t u0 ∨ Relation.ReflTransGen (redEdgeA π s) t v0
      · right
        ext w
        simp only [compE, compS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro htw
          rcases hsplit htw with h1 | ⟨_, h2⟩
          · rcases ht with htu | htv
            · left; exact (hsymmS htu).trans h1
            · right; exact (hsymmS htv).trans h1
          · exact h2
        · rintro (huw | hvw)
          · rcases ht with htu | htv
            · exact (hsub htu).trans (hsub huw)
            · exact (hsub htv).trans (hvu.trans (hsub huw))
          · rcases ht with htu | htv
            · exact (hsub htu).trans (huv.trans (hsub hvw))
            · exact (hsub htv).trans (hsub hvw)
      · left
        ext w
        simp only [compE, compS, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro htw
          rcases hsplit htw with h1 | ⟨h1, _⟩
          · exact h1
          · exact absurd h1 ht
        · exact hsub
    have hcard_le : (Finset.univ.image compS).card ≤ (Finset.univ.image compE).card + 1 := by
      have hsub : (Finset.univ.image compS).erase (compS v0) ⊆
          (Finset.univ.image compE).image (fun X => if X = compS u0 ∪ compS v0 then compS u0 else X) := by
        intro Y hY
        rcases Finset.mem_erase.mp hY with ⟨hYne, hYmem⟩
        rcases Finset.mem_image.mp hYmem with ⟨t, -, rfl⟩
        apply Finset.mem_image.mpr
        refine ⟨compE t, Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩, ?_⟩
        rcases hcomp_eq t with heq | heq
        · rw [heq]
          split_ifs with hEq
          · have hv_in : v0 ∈ compS t := by
              rw [hEq]; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩)
            have htv : Relation.ReflTransGen (redEdgeA π s) t v0 := (Finset.mem_filter.mp hv_in).2
            exfalso; apply hYne
            ext w; simp only [compS, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => (hsymmS htv).trans h, fun h => htv.trans h⟩
          · rfl
        · rw [heq, if_pos rfl]
          have ht_in : t ∈ compS u0 ∪ compS v0 := by
            rw [← heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
          rcases Finset.mem_union.mp ht_in with htu | htv
          · have htu' : Relation.ReflTransGen (redEdgeA π s) u0 t := (Finset.mem_filter.mp htu).2
            ext w; simp only [compS, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => (hsymmS htu').trans h, fun h => htu'.trans h⟩
          · have htv' : Relation.ReflTransGen (redEdgeA π s) v0 t := (Finset.mem_filter.mp htv).2
            exfalso; apply hYne
            ext w; simp only [compS, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => htv'.trans h, fun h => (hsymmS htv').trans h⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_image_le (s := Finset.univ.image compE)
        (f := fun X => if X = compS u0 ∪ compS v0 then compS u0 else X)
      have h3 : (Finset.univ.image compS).card ≤ ((Finset.univ.image compS).erase (compS v0)).card + 1 := by
        have := Finset.card_erase_add_one (s := Finset.univ.image compS) (a := compS v0)
          (Finset.mem_image.mpr ⟨v0, Finset.mem_univ _, rfl⟩)
        omega
      omega
    rw [Finset.card_insert_of_notMem he]
    change Fintype.card (C × Fin 2) ≤ (Finset.univ.image compE).card + (s.card + 1)
    change Fintype.card (C × Fin 2) ≤ (Finset.univ.image compS).card + s.card at ih
    omega

private lemma erase_one_still_conn {C : Type*} [Fintype C]
    (π : Equiv.Perm (C × Fin 2)) (hfull : fullConn π) (e : Bool × C) :
    ∀ t u : C × Fin 2, Relation.ReflTransGen (redEdgeA π (Finset.univ.erase e)) t u := by
  have hfullA : ∀ t u : C × Fin 2, Relation.ReflTransGen (redEdgeA π Finset.univ) t u := by
    intro t u
    refine rtg_mono (fun a b hab => ?_) (hfull t u)
    rcases (redEdge_iff_redEdgeA π (fun _ => true) (fun _ => true) a b).mp hab with ⟨f, _, hf⟩
    exact ⟨f, Finset.mem_univ f, hf⟩
  let u0 := (edgeEnds π e).1
  let v0 := (edgeEnds π e).2
  have huv_ne : u0 ≠ v0 := edgeEnds_ne π e
  have huv : Relation.ReflTransGen (redEdgeA π (Finset.univ.erase e)) u0 v0 := by
    by_contra hnot
    let K : Finset (C × Fin 2) := Finset.univ.filter (fun w => Relation.ReflTransGen (redEdgeA π (Finset.univ.erase e)) u0 w)
    have hu0K : u0 ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have hv0K : v0 ∉ K := fun h => hnot (Finset.mem_filter.mp h).2
    let inc (t : C × Fin 2) (f : Bool × C) : Prop := t = (edgeEnds π f).1 ∨ t = (edgeEnds π f).2
    have hsum_eq : ∑ t ∈ K, ((Finset.univ.erase e).filter (fun f => inc t f)).card =
        ∑ f ∈ Finset.univ.erase e, (K.filter (fun t => inc t f)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
    have hrhs_even : Even (∑ f ∈ Finset.univ.erase e, (K.filter (fun t => inc t f)).card) := by
      apply even_finset_sum
      intro f hf
      let a := (edgeEnds π f).1
      let b := (edgeEnds π f).2
      have hab_ne : a ≠ b := edgeEnds_ne π f
      have ha_iff_hb : a ∈ K ↔ b ∈ K := by
        simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ha; exact Relation.ReflTransGen.tail ha ⟨f, hf, Or.inl ⟨rfl, rfl⟩⟩
        · intro hb; exact Relation.ReflTransGen.tail hb ⟨f, hf, Or.inr ⟨rfl, rfl⟩⟩
      by_cases ha : a ∈ K
      · have hb : b ∈ K := ha_iff_hb.mp ha
        have hset : K.filter (fun t => inc t f) = {a, b} := by
          ext t; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, inc]
          constructor
          · rintro ⟨_, ht1 | ht2⟩
            · left; exact ht1
            · right; exact ht2
          · rintro (rfl | rfl)
            · exact ⟨ha, Or.inl rfl⟩
            · exact ⟨hb, Or.inr rfl⟩
        rw [hset, Finset.card_pair hab_ne]
        exact ⟨1, rfl⟩
      · have hb : b ∉ K := fun h => ha (ha_iff_hb.mpr h)
        have hset : K.filter (fun t => inc t f) = ∅ := by
          ext t; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, inc]
          intro ht hinc
          rcases hinc with rfl | rfl
          · exact ha ht
          · exact hb ht
        rw [hset, Finset.card_empty]
        exact ⟨0, rfl⟩
    have hinc_iff : ∀ (t : C × Fin 2) (f : Bool × C), inc t f ↔ f = (false, t.1) ∨ f = (true, (π t).1) := by
      intro t f
      rcases f with ⟨_ | _, c⟩
      · simp only [inc, edgeEnds, Prod.mk.injEq, Bool.false_eq_true, true_and, false_and, or_false]
        rcases t with ⟨ct, bt⟩
        constructor
        · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> rfl
        · rintro rfl
          rcases fin2_eq_or_add bt 0 with rfl | rfl
          · left; rfl
          · right; rfl
      · simp only [inc, edgeEnds, Prod.mk.injEq, Bool.true_eq_false, true_and, false_and, false_or]
        constructor
        · rintro (h | h)
          · have h1 := congrArg (fun x => (π x).1) h; rw [perm_apply_inv] at h1; exact h1.symm
          · have h1 := congrArg (fun x => (π x).1) h; rw [perm_apply_inv] at h1; exact h1.symm
        · intro hc
          generalize hpt : π t = p at hc ⊢
          have ht : t = π⁻¹ p := by rw [← hpt]; simp
          rcases p with ⟨cp, bp⟩
          dsimp only at hc; subst hc
          rcases fin2_eq_or_add bp 0 with rfl | rfl
          · left; exact ht
          · right; exact ht
    have hdeg_u0 : ((Finset.univ.erase e).filter (fun f => inc u0 f)).card = 1 := by
      have he_inc : inc u0 e := Or.inl rfl
      have hne_pair : (false, u0.1) ≠ (true, (π u0).1) := by simp
      have hset : Finset.univ.filter (fun f => inc u0 f) = {(false, u0.1), (true, (π u0).1)} := by
        ext f; simp [hinc_iff]
      have hfe : (Finset.univ.erase e).filter (fun f => inc u0 f) =
          (Finset.univ.filter (fun f => inc u0 f)).erase e := by
        ext f; simp [and_comm]
      rw [hfe, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_inc⟩),
          hset, Finset.card_pair hne_pair]
    have hdeg_other : ∀ t ∈ K.erase u0, ((Finset.univ.erase e).filter (fun f => inc t f)).card = 2 := by
      intro t ht
      rcases Finset.mem_erase.mp ht with ⟨htne, htK⟩
      have hnot_inc : ¬ inc t e := by
        rintro (h1 | h2)
        · exact htne h1
        · have h2' : t = v0 := h2; exact hv0K (h2' ▸ htK)
      have hne_pair : (false, t.1) ≠ (true, (π t).1) := by simp
      have hset : (Finset.univ.erase e).filter (fun f => inc t f) = {(false, t.1), (true, (π t).1)} := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_insert, Finset.mem_singleton, hinc_iff]
        constructor
        · exact fun h => h.2
        · intro hf
          refine ⟨fun hfe => hnot_inc ((hinc_iff t e).mpr (hfe ▸ hf)), hf⟩
      rw [hset, Finset.card_pair hne_pair]
    have hlhs_odd : ¬ Even (∑ t ∈ K, ((Finset.univ.erase e).filter (fun f => inc t f)).card) := by
      rw [← Finset.add_sum_erase _ _ hu0K, hdeg_u0]
      have hsum_even : ∑ t ∈ K.erase u0, ((Finset.univ.erase e).filter (fun f => inc t f)).card =
          2 * (K.erase u0).card := by
        rw [Finset.sum_congr rfl hdeg_other, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hsum_even]
      rintro ⟨m, hm⟩
      omega
    rw [hsum_eq] at hlhs_odd
    exact hlhs_odd hrhs_even
  have hsymm : ∀ a b, Relation.ReflTransGen (redEdgeA π (Finset.univ.erase e)) a b →
      Relation.ReflTransGen (redEdgeA π (Finset.univ.erase e)) b a := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih =>
      rcases hs with ⟨f, hf, h1 | h2⟩
      · exact Relation.ReflTransGen.head ⟨f, hf, Or.inr ⟨h1.2, h1.1⟩⟩ ih
      · exact Relation.ReflTransGen.head ⟨f, hf, Or.inl ⟨h2.2, h2.1⟩⟩ ih
  have hvu := hsymm u0 v0 huv
  intro t u
  have h1 := hfullA t u
  induction h1 with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨f, _, hfends⟩
    by_cases hfe : f = e
    · subst hfe
      rcases hfends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ih.trans huv
      · exact ih.trans hvu
    · exact Relation.ReflTransGen.tail ih ⟨f, Finset.mem_erase.mpr ⟨hfe, Finset.mem_univ f⟩, hfends⟩

private lemma count_conn_LR {C : Type*} [Fintype C]
    (π : Equiv.Perm (C × Fin 2)) :
    (Finset.univ.filter (fun p : (C → Bool) × (C → Bool) =>
      ∀ t u : C × Fin 2, Relation.ReflTransGen (redEdge π p.1 p.2) t u)).card =
    if fullConn π then 2 * Fintype.card C + 1 else 0 := by
  by_cases hfull : fullConn π
  · rw [if_pos hfull]
    let toSet : (C → Bool) × (C → Bool) → Finset (Bool × C) := fun p =>
      Finset.univ.filter (fun e : Bool × C => if e.1 then p.2 e.2 = true else p.1 e.2 = true)
    have htoSet_inj : Function.Injective toSet := by
      intro p1 p2 heq
      apply Prod.ext <;> ext c
      · have h := Finset.ext_iff.mp heq (false, c); simpa [toSet] using h
      · have h := Finset.ext_iff.mp heq (true, c); simpa [toSet] using h
    have htoSet_surj : Function.Surjective toSet := by
      intro A
      refine ⟨(fun c => decide ((false, c) ∈ A), fun c => decide ((true, c) ∈ A)), ?_⟩
      ext ⟨_ | _, c⟩ <;> simp [toSet]
    let eSet : ((C → Bool) × (C → Bool)) ≃ Finset (Bool × C) :=
      Equiv.ofBijective toSet ⟨htoSet_inj, htoSet_surj⟩
    have hiff : ∀ p : (C → Bool) × (C → Bool),
        (∀ t u : C × Fin 2, Relation.ReflTransGen (redEdge π p.1 p.2) t u) ↔
          toSet p = Finset.univ ∨ ∃ e : Bool × C, toSet p = Finset.univ.erase e := by
      intro p
      have hred : (∀ t u : C × Fin 2, Relation.ReflTransGen (redEdge π p.1 p.2) t u) ↔
          (∀ t u : C × Fin 2, Relation.ReflTransGen (redEdgeA π (toSet p)) t u) := by
        constructor
        · intro h t u; exact rtg_mono (fun a b => (redEdge_iff_redEdgeA π p.1 p.2 a b).mp) (h t u)
        · intro h t u; exact rtg_mono (fun a b => (redEdge_iff_redEdgeA π p.1 p.2 a b).mpr) (h t u)
      rw [hred]
      constructor
      · intro hconn
        have hcb := comp_card_bound π (toSet p)
        dsimp only at hcb
        have hcomp_one : (Finset.univ.image (fun t : C × Fin 2 =>
            Finset.univ.filter (fun u => Relation.ReflTransGen (redEdgeA π (toSet p)) t u))).card ≤ 1 := by
          have hsub : Finset.univ.image (fun t : C × Fin 2 =>
              Finset.univ.filter (fun u => Relation.ReflTransGen (redEdgeA π (toSet p)) t u)) ⊆ {Finset.univ} := by
            intro X hX
            rcases Finset.mem_image.mp hX with ⟨t, -, rfl⟩
            rw [Finset.mem_singleton]
            ext u; simp [hconn t u]
          exact (Finset.card_le_card hsub).trans (by simp)
        have hcard_S : Fintype.card (C × Fin 2) = 2 * Fintype.card C := by
          rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
        have hcard_univ : (Finset.univ : Finset (Bool × C)).card = 2 * Fintype.card C := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
        have hcompl : (Finset.univ \ toSet p).card ≤ 1 := by
          have := Finset.card_sdiff (s := toSet p) (t := Finset.univ)
          have hsub_u : toSet p ⊆ Finset.univ := Finset.subset_univ _
          have hadd := Finset.card_sdiff_add_card_eq_card hsub_u
          omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcompl with h0 | h1
        · left
          have hsub := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
          exact Finset.Subset.antisymm (Finset.subset_univ _) hsub
        · right
          obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
          refine ⟨e, ?_⟩
          ext f
          have hf : f ∈ Finset.univ \ toSet p ↔ f = e := by rw [he, Finset.mem_singleton]
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hf
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          tauto
      · rintro (hu | ⟨e, he⟩)
        · rw [hu]
          intro t u
          exact rtg_mono (fun a b hab => by
            rcases (redEdge_iff_redEdgeA π (fun _ => true) (fun _ => true) a b).mp hab with ⟨f, _, hf⟩
            exact ⟨f, Finset.mem_univ f, hf⟩) (hfull t u)
        · rw [he]
          exact erase_one_still_conn π hfull e
    have hcard_eq : (Finset.univ.filter (fun p : (C → Bool) × (C → Bool) =>
        ∀ t u : C × Fin 2, Relation.ReflTransGen (redEdge π p.1 p.2) t u)).card =
        (insert (Finset.univ : Finset (Bool × C))
          (Finset.univ.image (fun e : Bool × C => Finset.univ.erase e))).card := by
      have h1 : (Finset.univ.filter (fun p : (C → Bool) × (C → Bool) =>
          ∀ t u : C × Fin 2, Relation.ReflTransGen (redEdge π p.1 p.2) t u)).image eSet =
          insert (Finset.univ : Finset (Bool × C))
            (Finset.univ.image (fun e : Bool × C => Finset.univ.erase e)) := by
        ext A
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨p, hp, rfl⟩
          rcases (hiff p).mp hp with hu | ⟨e, he⟩
          · left; exact hu
          · right; exact ⟨e, he.symm⟩
        · rintro (rfl | ⟨e, rfl⟩)
          · exact ⟨eSet.symm Finset.univ, (hiff _).mpr (Or.inl (eSet.apply_symm_apply _)), eSet.apply_symm_apply _⟩
          · exact ⟨eSet.symm (Finset.univ.erase e), (hiff _).mpr (Or.inr ⟨e, eSet.apply_symm_apply _⟩), eSet.apply_symm_apply _⟩
      rw [← h1, Finset.card_image_of_injective _ eSet.injective]
    rw [hcard_eq, Finset.card_insert_of_notMem]
    · rw [Finset.card_image_of_injective]
      · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
      · intro e1 e2 heq
        dsimp only at heq
        by_contra hne
        have h1 : e1 ∈ Finset.univ.erase e2 := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        rw [← heq] at h1
        exact (Finset.mem_erase.mp h1).1 rfl
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨e, -, heq⟩
      have h1 : e ∈ Finset.univ.erase e := by rw [heq]; exact Finset.mem_univ e
      exact (Finset.mem_erase.mp h1).1 rfl
  · rw [if_neg hfull]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hconn
    apply hfull
    intro t u
    exact rtg_mono (fun a b hab => by
      rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩) (hconn t u)

private lemma count_conn_bits {C : Type*} [Fintype C]
    (π : Equiv.Perm (C × Fin 2)) :
    (Finset.univ.filter (fun bits : Fin 8 → C → Bool =>
      ∀ x y : Fin 8 × (C × Fin 2), Relation.ReflTransGen (liftSymm (mkW bits π)) x y)).card =
    if fullConn π then (2 * Fintype.card C + 1) * 2 ^ (6 * Fintype.card C) else 0 := by
  let fwd : (Fin 8 → C → Bool) → ((C → Bool) × (C → Bool)) × (Fin 6 → C → Bool) := fun bits =>
    ((monL bits, monR bits), fun i => match i.val with
      | 0 => bits 0 | 1 => bits 1 | 2 => bits 2
      | 3 => bits 4 | 4 => bits 5 | _ => bits 6)
  let bwd : ((C → Bool) × (C → Bool)) × (Fin 6 → C → Bool) → (Fin 8 → C → Bool) := fun ⟨⟨L, R⟩, f⟩ i c =>
    match i.val with
    | 0 => f 0 c | 1 => f 1 c | 2 => f 2 c
    | 3 => xor (xor (f 0 c) (f 1 c)) (xor (f 2 c) (L c))
    | 4 => f 3 c | 5 => f 4 c | 6 => f 5 c
    | _ => xor (xor (f 3 c) (f 4 c)) (xor (f 5 c) (R c))
  let eBits : (Fin 8 → C → Bool) ≃ ((C → Bool) × (C → Bool)) × (Fin 6 → C → Bool) :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun bits => by
        ext i c
        fin_cases i
        · rfl
        · rfl
        · rfl
        · change xor (xor (bits 0 c) (bits 1 c)) (xor (bits 2 c) (monL bits c)) = bits 3 c
          dsimp only [monL]
          cases bits 0 c <;> cases bits 1 c <;> cases bits 2 c <;> cases bits 3 c <;> rfl
        · rfl
        · rfl
        · rfl
        · change xor (xor (bits 4 c) (bits 5 c)) (xor (bits 6 c) (monR bits c)) = bits 7 c
          dsimp only [monR]
          cases bits 4 c <;> cases bits 5 c <;> cases bits 6 c <;> cases bits 7 c <;> rfl
      right_inv := fun ⟨⟨L, R⟩, f⟩ => by
        apply Prod.ext
        · apply Prod.ext <;> ext c <;> dsimp only [fwd, bwd, monL, monR]
          · cases f 0 c <;> cases f 1 c <;> cases f 2 c <;> cases L c <;> rfl
          · cases f 3 c <;> cases f 4 c <;> cases f 5 c <;> cases R c <;> rfl
        · ext i c; fin_cases i <;> rfl }
  have hiff : ∀ bits : Fin 8 → C → Bool,
      (∀ x y : Fin 8 × (C × Fin 2), Relation.ReflTransGen (liftSymm (mkW bits π)) x y) ↔
        (∀ t u : C × Fin 2, Relation.ReflTransGen (redEdge π (eBits bits).1.1 (eBits bits).1.2) t u) :=
    fun bits => lift_connected_iff_red bits π
  let S_LR : Finset ((C → Bool) × (C → Bool)) :=
    Finset.univ.filter (fun p => ∀ t u : C × Fin 2, Relation.ReflTransGen (redEdge π p.1 p.2) t u)
  have himg : (Finset.univ.filter (fun bits : Fin 8 → C → Bool =>
      ∀ x y : Fin 8 × (C × Fin 2), Relation.ReflTransGen (liftSymm (mkW bits π)) x y)).image eBits =
      S_LR ×ˢ (Finset.univ : Finset (Fin 6 → C → Bool)) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, S_LR]
    constructor
    · rintro ⟨bits, hbits, rfl⟩
      exact ⟨(hiff bits).mp hbits, trivial⟩
    · rintro ⟨hz, -⟩
      refine ⟨eBits.symm z, ?_, eBits.apply_symm_apply z⟩
      rw [hiff, eBits.apply_symm_apply]
      exact hz
  rw [← Finset.card_image_of_injective _ eBits.injective, himg, Finset.card_product]
  have hcard6 : (Finset.univ : Finset (Fin 6 → C → Bool)).card = 2 ^ (6 * Fintype.card C) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        ← pow_mul, mul_comm]
  rw [hcard6]
  have hLR := count_conn_LR π
  change S_LR.card = _ at hLR
  rw [hLR]
  split_ifs <;> simp

private lemma sum_over_lifts {C K : Type*} [Fintype C] [CommSemiring K]
    (allowed : C → C → Prop) (wt : Equiv.Perm (C × Fin 2) → K) :
    let lifts := Finset.univ.filter (fun w : Fin 9 → Equiv.Perm (C × Fin 2) =>
      (∀ e t, if e.val = 8 then allowed t.1 (w e t).1 else t.1 = (w e t).1) ∧
      ∀ x y, Relation.ReflTransGen (liftSymm w) x y)
    (∑ w ∈ lifts, wt (w 8)) =
      (((2 * Fintype.card C + 1) * 2 ^ (6 * Fintype.card C) : Nat) : K) *
      (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (C × Fin 2) =>
        (∀ t, allowed t.1 (π t).1) ∧ fullConn π), wt π) := by
  dsimp only
  let validW := Finset.univ.filter (fun w : Fin 9 → Equiv.Perm (C × Fin 2) =>
    (∀ e t, if e.val = 8 then allowed t.1 (w e t).1 else t.1 = (w e t).1) ∧
    ∀ x y, Relation.ReflTransGen (liftSymm w) x y)
  let validPairs := Finset.univ.filter (fun p : (Fin 8 → C → Bool) × Equiv.Perm (C × Fin 2) =>
    (∀ t, allowed t.1 (p.2 t).1) ∧
    ∀ x y, Relation.ReflTransGen (liftSymm (mkW p.1 p.2)) x y)
  have hmkW_inj : Function.Injective (fun p : (Fin 8 → C → Bool) × Equiv.Perm (C × Fin 2) => mkW p.1 p.2) := by
    intro ⟨b1, π1⟩ ⟨b2, π2⟩ heq
    apply Prod.ext
    · ext e c
      have h1 := congrFun heq ⟨e.val, by omega⟩
      have h2 := Equiv.ext_iff.mp h1 (c, 0)
      have h3 := congrArg Prod.snd h2
      simp only [mkW, e.2, ↓reduceDIte, fiberPerm, Equiv.coe_fn_mk, toggle, flip] at h3
      cases hb1 : b1 e c <;> cases hb2 : b2 e c <;> simp_all
    · have h1 := congrFun heq 8
      simpa [mkW] using h1
  have himg : validPairs.image (fun p => mkW p.1 p.2) = validW := by
    ext w
    simp only [Finset.mem_image, validPairs, validW, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨bits, π⟩, ⟨hall, hconn⟩, rfl⟩
      refine ⟨fun e t => ?_, hconn⟩
      by_cases h8 : e.val = 8
      · simp only [h8, ↓reduceIte, mkW, show ¬ (8 < 8) by decide, ↓reduceDIte]
        have he8 : e = 8 := Fin.ext h8
        subst he8; exact hall t
      · simp only [h8, ↓reduceIte, mkW, show e.val < 8 by omega, ↓reduceDIte, fiberPerm, Equiv.coe_fn_mk, toggle_fst]
    · rintro ⟨hall, hconn⟩
      let bits : Fin 8 → C → Bool := fun e c => decide ((w ⟨e.val, by omega⟩ (c, 0)).2 = 1)
      have hw_eq : mkW bits (w 8) = w := by
        funext e
        by_cases h8 : e.val < 8
        · simp only [mkW, h8, ↓reduceDIte]
          have hne : e.val ≠ 8 := by omega
          have hpres : ∀ s, s.1 = (w e s).1 := fun s => by
            have := hall e s; simp only [hne, ↓reduceIte] at this; exact this
          exact (fiberPerm_eq_iff (w e) hpres).symm
        · have he8 : e = 8 := Fin.ext (by omega)
          subst he8; simp [mkW]
      refine ⟨(bits, w 8), ⟨fun t => ?_, ?_⟩, hw_eq⟩
      · have := hall 8 t; simpa using this
      · rw [hw_eq]; exact hconn
  have hsum1 : ∑ w ∈ validW, wt (w 8) = ∑ p ∈ validPairs, wt p.2 := by
    rw [← himg, Finset.sum_image (fun a _ b _ h => hmkW_inj h)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [mkW]
  change ∑ w ∈ validW, wt (w 8) = _
  rw [hsum1]
  have hsum2 : ∑ p ∈ validPairs, wt p.2 =
      ∑ π : Equiv.Perm (C × Fin 2),
        if (∀ t, allowed t.1 (π t).1) then
          ((Finset.univ.filter (fun bits : Fin 8 → C → Bool =>
            ∀ x y, Relation.ReflTransGen (liftSymm (mkW bits π)) x y)).card : K) * wt π
        else 0 := by
    have hprod : ∑ p ∈ validPairs, wt p.2 =
        ∑ p : (Fin 8 → C → Bool) × Equiv.Perm (C × Fin 2),
          if (∀ t, allowed t.1 (p.2 t).1) ∧ ∀ x y, Relation.ReflTransGen (liftSymm (mkW p.1 p.2)) x y
          then wt p.2 else 0 := by
      rw [Finset.sum_filter]
    rw [hprod, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases hall : ∀ t, allowed t.1 (π t).1
    · rw [if_pos hall]
      have hsub : (∑ x : Fin 8 → C → Bool,
          if (∀ t, allowed t.1 (π t).1) ∧ ∀ a b, Relation.ReflTransGen (liftSymm (mkW x π)) a b
          then wt π else 0) =
          ∑ x : Fin 8 → C → Bool,
          if (∀ a b, Relation.ReflTransGen (liftSymm (mkW x π)) a b) then wt π else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hc : ∀ a b, Relation.ReflTransGen (liftSymm (mkW x π)) a b <;> simp [hall, hc]
      rw [hsub, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    · rw [if_neg hall]
      apply Finset.sum_eq_zero
      intro x _
      exact if_neg (fun h => hall h.1)
  rw [hsum2, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases hall : ∀ t, allowed t.1 (π t).1
  · rw [if_pos hall, count_conn_bits π]
    by_cases hf : fullConn π
    · rw [if_pos hf, if_pos ⟨hall, hf⟩]
    · rw [if_neg hf, if_neg (fun h => hf h.2)]; simp
  · rw [if_neg hall, if_neg (fun h => hall h.1)]

/-! ### Part 2: Single-Cycle Permutations Count = (k - 1)! -/

private def IsSingleCycle {k : Nat} (γ : Equiv.Perm (Fin k)) : Prop :=
  ∀ i j : Fin k, ∃ m : Nat, (γ^[m]) i = j

private lemma singleCycle_card {k : Nat} (hk : 1 ≤ k) :
    (Finset.univ.filter (fun γ : Equiv.Perm (Fin k) => IsSingleCycle γ)).card = Nat.factorial (k - 1) := by
  let z0 : Fin k := ⟨0, by omega⟩
  let nz := {x : Fin k // x ≠ z0}
  have hcard_nz : Fintype.card nz = k - 1 := by
    have h1 := Fintype.card_subtype_compl (fun x : Fin k => x = z0)
    have h2 : Fintype.card {x : Fin k // x = z0} = 1 := Fintype.card_unique
    rw [Fintype.card_fin, h2] at h1
    exact h1
  let eNZ : nz ≃ Fin (k - 1) := Fintype.equivFinOfCardEq hcard_nz
  let toEquiv (γ : Equiv.Perm (Fin k)) (hγ : IsSingleCycle γ) : Fin (k - 1) ≃ nz := by
    have hmin : ∀ m : Nat, 1 ≤ m → m < k → (γ^[m]) z0 ≠ z0 := by
      intro m hm1 hmk heq
      have hsurj : ∀ x : Fin k, ∃ r : Fin m, (γ^[r.val]) z0 = x := by
        intro x
        obtain ⟨l, rfl⟩ := hγ z0 x
        refine ⟨⟨l % m, Nat.mod_lt l (by omega)⟩, ?_⟩
        have hper : ∀ q r, (γ^[q * m + r]) z0 = (γ^[r]) z0 := by
          intro q r
          induction q with
          | zero => simp
          | succ q ih =>
            rw [show (q + 1) * m + r = q * m + r + m by ring, Function.iterate_add_apply, heq, ih]
        have := hper (l / m) (l % m)
        rw [Nat.div_add_mod' l m] at this
        exact this.symm
      have hle : Fintype.card (Fin k) ≤ Fintype.card (Fin m) :=
        Fintype.card_le_of_surjective (fun r : Fin m => (γ^[r.val]) z0) hsurj
      simp at hle; omega
    have hinj : Function.Injective (fun i : Fin (k - 1) =>
        (⟨(γ^[i.val + 1]) z0, hmin (i.val + 1) (by omega) (by omega)⟩ : nz)) := by
      intro i j hij
      have hval : (γ^[i.val + 1]) z0 = (γ^[j.val + 1]) z0 := congrArg Subtype.val hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have h1 : (γ^[i.val + 1]) ((γ^[j.val - i.val]) z0) = (γ^[i.val + 1]) z0 := by
          rw [← Function.iterate_add_apply, show i.val + 1 + (j.val - i.val) = j.val + 1 by omega, hval]
        exact hmin (j.val - i.val) (by omega) (by omega) (γ.injective.iterate (i.val + 1) h1)
      · have h1 : (γ^[j.val + 1]) ((γ^[i.val - j.val]) z0) = (γ^[j.val + 1]) z0 := by
          rw [← Function.iterate_add_apply, show j.val + 1 + (i.val - j.val) = i.val + 1 by omega, hval.symm]
        exact hmin (i.val - j.val) (by omega) (by omega) (γ.injective.iterate (j.val + 1) h1)
    exact Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [Fintype.card_fin, hcard_nz]⟩)
  let mkSeq (e : Fin (k - 1) ≃ nz) : Fin k ≃ Fin k :=
    { toFun := fun i => if h : i.val = 0 then z0 else (e ⟨i.val - 1, by omega⟩).val
      invFun := fun x => if h : x = z0 then z0 else ⟨(e.symm ⟨x, h⟩).val + 1, by omega⟩
      left_inv := fun i => by
        apply Fin.ext
        by_cases h0 : i.val = 0
        · simp [h0, z0]
        · have hne : (e ⟨i.val - 1, by omega⟩).val ≠ z0 := (e ⟨i.val - 1, by omega⟩).2
          simp only [h0, ↓reduceDIte, hne]
          have : (⟨(e ⟨i.val - 1, by omega⟩).val, hne⟩ : nz) = e ⟨i.val - 1, by omega⟩ := rfl
          rw [this, Equiv.symm_apply_apply]; dsimp only; omega
      right_inv := fun x => by
        by_cases hx : x = z0
        · subst hx; simp [z0]
        · simp [hx] }
  let shiftK : Equiv.Perm (Fin k) :=
    { toFun := fun i => ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
      invFun := fun i => ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i => by
        apply Fin.ext; change ((i.val + 1) % k + k - 1) % k = i.val
        by_cases h1 : i.val + 1 < k
        · rw [Nat.mod_eq_of_lt h1, show i.val + 1 + k - 1 = i.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        · have hi : i.val + 1 = k := by omega
          rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      right_inv := fun i => by
        apply Fin.ext; change ((i.val + k - 1) % k + 1) % k = i.val
        by_cases h0 : i.val = 0
        · have h1 : (i.val + k - 1) % k = k - 1 := by rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [h1, show k - 1 + 1 = k by omega, Nat.mod_self, h0]
        · have h1 : (i.val + k - 1) % k = i.val - 1 := by
            rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.2] }
  let fromEquiv (e : Fin (k - 1) ≃ nz) : Equiv.Perm (Fin k) :=
    (mkSeq e).symm.trans (shiftK.trans (mkSeq e))
  have hsh : ∀ (l : Nat) (i : Fin k), (shiftK^[l]) i = ⟨(i.val + l) % k, Nat.mod_lt _ (by omega)⟩ := by
    intro l; induction l with
    | zero => intro i; apply Fin.ext; simp [Nat.mod_eq_of_lt i.2]
    | succ l ih =>
      intro i; rw [Function.iterate_succ_apply', ih]; apply Fin.ext
      change ((i.val + l) % k + 1) % k = (i.val + (l + 1)) % k
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hiter : ∀ (e : Fin (k - 1) ≃ nz) (l : Nat) (x : Fin k),
      ((fromEquiv e)^[l]) x = mkSeq e ((shiftK^[l]) ((mkSeq e).symm x)) := by
    intro e l; induction l with
    | zero => intro x; simp
    | succ l ih => intro x; rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; simp [fromEquiv]
  have hfrom_cyc : ∀ e : Fin (k - 1) ≃ nz, IsSingleCycle (fromEquiv e) := by
    intro e i j
    let l := (k + ((mkSeq e).symm j).val - ((mkSeq e).symm i).val) % k
    refine ⟨l, ?_⟩
    rw [hiter, hsh]
    have hmod : (((mkSeq e).symm i).val + l) % k = ((mkSeq e).symm j).val := by
      dsimp only [l]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : ((mkSeq e).symm i).val + (k + ((mkSeq e).symm j).val - ((mkSeq e).symm i).val) =
          ((mkSeq e).symm j).val + k := by
        have := ((mkSeq e).symm i).2; omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ((mkSeq e).symm j).2]
    have hfin : (⟨(((mkSeq e).symm i).val + l) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = (mkSeq e).symm j := Fin.ext hmod
    rw [hfin, Equiv.apply_symm_apply]
  have hright : ∀ e : Fin (k - 1) ≃ nz, toEquiv (fromEquiv e) (hfrom_cyc e) = e := by
    intro e
    ext i
    dsimp only [toEquiv, Equiv.ofBijective_apply]
    rw [hiter]
    have hsz : (mkSeq e).symm z0 = z0 := by simp [mkSeq, z0]
    rw [hsz, hsh]
    have hmod : (z0.val + (i.val + 1)) % k = i.val + 1 := by
      simp only [z0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
    have hfin : (⟨(z0.val + (i.val + 1)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨i.val + 1, by omega⟩ := Fin.ext hmod
    rw [hfin]
    simp [mkSeq]
  have hleft : ∀ (γ : Equiv.Perm (Fin k)) (hγ : IsSingleCycle γ), fromEquiv (toEquiv γ hγ) = γ := by
    intro γ hγ
    have hseq_r : ∀ (r : Fin k), mkSeq (toEquiv γ hγ) r = (γ^[r.val]) z0 := by
      intro r
      simp only [mkSeq, Equiv.coe_fn_mk]
      by_cases h0 : r.val = 0
      · simp [h0]
      · simp only [h0, ↓reduceDIte, toEquiv, Equiv.ofBijective_apply]
        exact congrArg (fun m => (γ^[m]) z0) (by omega)
    have hγk : (γ^[k]) z0 = z0 := by
      by_contra hne
      let y : nz := ⟨(γ^[k]) z0, hne⟩
      let i := (toEquiv γ hγ).symm y
      have hi2 : i.val < k - 1 := i.2
      have hi : (γ^[i.val + 1]) z0 = (γ^[k]) z0 :=
        congrArg Subtype.val ((toEquiv γ hγ).apply_symm_apply y)
      have h1 : (γ^[i.val + 1]) z0 = (γ^[i.val + 1]) ((γ^[k - (i.val + 1)]) z0) := by
        rw [← Function.iterate_add_apply, show i.val + 1 + (k - (i.val + 1)) = k by omega, hi]
      have h2 := γ.injective.iterate (i.val + 1) h1
      have hne0 : (γ^[k - (i.val + 1)]) z0 ≠ z0 := by
        have hspec := (toEquiv γ hγ ⟨k - (i.val + 1) - 1, by omega⟩).2
        dsimp only [toEquiv, Equiv.ofBijective_apply] at hspec
        rwa [show k - (i.val + 1) - 1 + 1 = k - (i.val + 1) by omega] at hspec
      exact hne0 h2.symm
    have hfull_eq : ∀ r : Fin k, fromEquiv (toEquiv γ hγ) ((γ^[r.val]) z0) = γ ((γ^[r.val]) z0) := by
      intro r
      conv_lhs => rw [← hseq_r r]
      dsimp only [fromEquiv]
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      rw [hseq_r (shiftK r)]
      change (γ^[(r.val + 1) % k]) z0 = γ ((γ^[r.val]) z0)
      by_cases hlt : r.val + 1 < k
      · rw [Nat.mod_eq_of_lt hlt, Function.iterate_succ_apply']
      · have hr : r.val + 1 = k := by omega
        conv_lhs => rw [hr, Nat.mod_self, Function.iterate_zero_apply, ← hγk]
        rw [← Function.iterate_succ_apply' γ r.val z0]
        exact congrArg (fun m => (γ^[m]) z0) hr.symm
    apply Equiv.ext
    intro x
    by_cases hx : x = z0
    · subst hx; exact hfull_eq ⟨0, by omega⟩
    · let i := (toEquiv γ hγ).symm ⟨x, hx⟩
      have hi : (γ^[i.val + 1]) z0 = x := congrArg Subtype.val ((toEquiv γ hγ).apply_symm_apply ⟨x, hx⟩)
      rw [← hi]
      exact hfull_eq ⟨i.val + 1, by omega⟩
  have hbij : (Finset.univ.filter (fun γ : Equiv.Perm (Fin k) => IsSingleCycle γ)).card =
      Fintype.card (Fin (k - 1) ≃ nz) := by
    have h1 : (Finset.univ : Finset (Fin (k - 1) ≃ nz)).image fromEquiv =
        Finset.univ.filter (fun γ : Equiv.Perm (Fin k) => IsSingleCycle γ) := by
      ext γ
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨e, rfl⟩; exact hfrom_cyc e
      · intro hγ; exact ⟨toEquiv γ hγ, hleft γ hγ⟩
    rw [← h1, Finset.card_image_of_injective]
    · exact Finset.card_univ
    · intro e1 e2 heq
      have h1 := hright e1
      have h2 := hright e2
      have h3 : ∀ (g1 g2 : Equiv.Perm (Fin k)) (hg1 : IsSingleCycle g1) (hg2 : IsSingleCycle g2),
          g1 = g2 → toEquiv g1 hg1 = toEquiv g2 hg2 := by
        rintro g _ hg1 hg2 rfl; rfl
      exact h1.symm.trans ((h3 (fromEquiv e1) (fromEquiv e2) (hfrom_cyc e1) (hfrom_cyc e2) heq).trans h2)
  rw [hbij]
  have hcard_eq : Fintype.card (Fin (k - 1) ≃ nz) = Fintype.card (Equiv.Perm (Fin (k - 1))) :=
    Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) eNZ)
  rw [hcard_eq, Fintype.card_perm, Fintype.card_fin]

/-! ### Part 3: Characterizing Connected Allowed Bridge Permutations for L-lib-2409 -/

private def allowed9 (k : Nat) (u v : Fin 3 × Fin k) : Prop :=
  (u.1.val < 2 ∧ v.1.val = 2 ∧ u.2 = v.2) ∨
  (u.1.val = 2 ∧ v.1.val < 2 ∧ u.2 = v.2) ∨
  (u.1.val = 1 ∧ v.1.val = 1) ∨ (u.1.val = 0 ∧ v.1.val = 0)

private def mkPi {k : Nat} (sL sR : Fin 3 × Fin k → Fin 2)
    (σ τ : Equiv.Perm (Fin k)) : Equiv.Perm ((Fin 3 × Fin k) × Fin 2) where
  toFun t :=
    match t.1.1 with
    | ⟨0, _⟩ => if t.2 = sL (0, t.1.2) then ((0, σ t.1.2), sR (0, σ t.1.2))
                else ((2, t.1.2), sR (2, t.1.2))
    | ⟨1, _⟩ => if t.2 = sL (1, t.1.2) then ((1, τ t.1.2), sR (1, τ t.1.2))
                else ((2, t.1.2), sR (2, t.1.2) + 1)
    | ⟨2, _⟩ => if t.2 = sL (2, t.1.2) then ((0, t.1.2), sR (0, t.1.2) + 1)
                else ((1, t.1.2), sR (1, t.1.2) + 1)
  invFun t :=
    match t.1.1 with
    | ⟨0, _⟩ => if t.2 = sR (0, t.1.2) then ((0, σ⁻¹ t.1.2), sL (0, σ⁻¹ t.1.2))
                else ((2, t.1.2), sL (2, t.1.2))
    | ⟨1, _⟩ => if t.2 = sR (1, t.1.2) then ((1, τ⁻¹ t.1.2), sL (1, τ⁻¹ t.1.2))
                else ((2, t.1.2), sL (2, t.1.2) + 1)
    | ⟨2, _⟩ => if t.2 = sR (2, t.1.2) then ((0, t.1.2), sL (0, t.1.2) + 1)
                else ((1, t.1.2), sL (1, t.1.2) + 1)
  left_inv := fun ⟨⟨c, i⟩, b⟩ => by
    rcases c with ⟨_ | _ | _ | m, hm⟩
    · rcases fin2_eq_or_add b (sL (0, i)) with rfl | rfl
      · simp
      · simp [fin2_add_ne]
    · rcases fin2_eq_or_add b (sL (1, i)) with rfl | rfl
      · simp
      · simp [fin2_add_ne]
    · rcases fin2_eq_or_add b (sL (2, i)) with rfl | rfl
      · simp [fin2_add_ne]
      · simp [fin2_add_ne]
    · omega
  right_inv := fun ⟨⟨c, i⟩, b⟩ => by
    rcases c with ⟨_ | _ | _ | m, hm⟩
    · rcases fin2_eq_or_add b (sR (0, i)) with rfl | rfl
      · simp
      · simp [fin2_add_ne]
    · rcases fin2_eq_or_add b (sR (1, i)) with rfl | rfl
      · simp
      · simp [fin2_add_ne]
    · rcases fin2_eq_or_add b (sR (2, i)) with rfl | rfl
      · simp [fin2_add_ne]
      · simp [fin2_add_ne]
    · omega

private lemma mkPi_allowed {k : Nat} (sL sR : Fin 3 × Fin k → Fin 2)
    (σ τ : Equiv.Perm (Fin k)) (t : (Fin 3 × Fin k) × Fin 2) :
    allowed9 k t.1 (mkPi sL sR σ τ t).1 := by
  rcases t with ⟨⟨⟨_ | _ | _ | m, hm⟩, i⟩, b⟩
  · dsimp only [mkPi, Equiv.coe_fn_mk, allowed9]; split_ifs <;> simp
  · dsimp only [mkPi, Equiv.coe_fn_mk, allowed9]; split_ifs <;> simp
  · dsimp only [mkPi, Equiv.coe_fn_mk, allowed9]; split_ifs <;> simp
  · omega

private lemma mkPi_weight {k : Nat} {K : Type*} [CommSemiring K] (W : Fin k → Fin k → K)
    (sL sR : Fin 3 × Fin k → Fin 2) (σ τ : Equiv.Perm (Fin k)) :
    (∏ t : (Fin 3 × Fin k) × Fin 2,
      if t.1.1.val = 0 ∧ ((mkPi sL sR σ τ t).1.1.val = 0) then W t.1.2 (mkPi sL sR σ τ t).1.2 else 1) =
    ∏ i : Fin k, W i (σ i) := by
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type, Fin.prod_univ_three]
  have h1 : ∀ i : Fin k,
      (∏ b : Fin 2, if (0 : Fin 3).val = 0 ∧ ((mkPi sL sR σ τ ((0, i), b)).1.1.val = 0)
        then W i (mkPi sL sR σ τ ((0, i), b)).1.2 else 1) = W i (σ i) := by
    intro i
    rw [Fin.prod_univ_two]
    dsimp only [mkPi, Equiv.coe_fn_mk]
    rcases fin2_eq_or_add (sL (0, i)) 0 with hs | hs
    · simp [hs]
    · simp [hs]
  have h2 : (∏ i : Fin k, ∏ b : Fin 2,
      if (1 : Fin 3).val = 0 ∧ ((mkPi sL sR σ τ ((1, i), b)).1.1.val = 0)
      then W i (mkPi sL sR σ τ ((1, i), b)).1.2 else 1) = 1 := by simp
  have h3 : (∏ i : Fin k, ∏ b : Fin 2,
      if (2 : Fin 3).val = 0 ∧ ((mkPi sL sR σ τ ((2, i), b)).1.1.val = 0)
      then W i (mkPi sL sR σ τ ((2, i), b)).1.2 else 1) = 1 := by simp
  rw [h2, h3, mul_one, mul_one]
  exact Finset.prod_congr rfl fun i _ => h1 i

private lemma mkPi_fullConn_iff {k : Nat} (sL sR : Fin 3 × Fin k → Fin 2)
    (σ τ : Equiv.Perm (Fin k)) :
    fullConn (mkPi sL sR σ τ) ↔ IsSingleCycle (τ⁻¹ * σ) := by
  let π := mkPi sL sR σ τ
  let E := redEdge π (fun _ => true) (fun _ => true)
  have hL : ∀ t, E t (flip t) := fun t => Or.inl ⟨rfl, rfl⟩
  have hR : ∀ t, E t (π⁻¹ (flip (π t))) := fun t => Or.inr ⟨rfl, rfl⟩
  have h0_to_2 : ∀ i, E ((0, i), sL (0, i)) ((2, σ i), sL (2, σ i)) := by
    intro i
    have h1 := hR ((0, i), sL (0, i))
    have hcalc : π⁻¹ (flip (π ((0, i), sL (0, i)))) = ((2, σ i), sL (2, σ i)) := by
      simp [π, mkPi, flip, fin2_add_ne]
    rw [hcalc] at h1; exact h1
  have h2_to_2 : ∀ i, E ((2, i), sL (2, i)) ((2, i), sL (2, i) + 1) := fun i => hL _
  have h2_to_1 : ∀ i, E ((2, i), sL (2, i) + 1) ((1, τ⁻¹ i), sL (1, τ⁻¹ i)) := by
    intro i
    have h1 := hR ((2, i), sL (2, i) + 1)
    have hcalc : π⁻¹ (flip (π ((2, i), sL (2, i) + 1))) = ((1, τ⁻¹ i), sL (1, τ⁻¹ i)) := by
      simp [π, mkPi, flip, fin2_add_ne, fin2_add_self]
    rw [hcalc] at h1; exact h1
  have h1_to_1 : ∀ i, E ((1, i), sL (1, i)) ((1, i), sL (1, i) + 1) := fun i => hL _
  have h1_to_0' : ∀ i, E ((1, i), sL (1, i) + 1) ((0, i), sL (0, i) + 1) := by
    intro i
    have h1 := hR ((1, i), sL (1, i) + 1)
    have hcalc : π⁻¹ (flip (π ((1, i), sL (1, i) + 1))) = ((0, i), sL (0, i) + 1) := by
      simp [π, mkPi, flip, fin2_add_ne, fin2_add_self]
    rw [hcalc] at h1; exact h1
  have h0'_to_0 : ∀ i, E ((0, i), sL (0, i) + 1) ((0, i), sL (0, i)) := by
    intro i; simpa [flip, fin2_add_self] using hL ((0, i), sL (0, i) + 1)
  have h6step : ∀ i, Relation.ReflTransGen E ((0, i), sL (0, i)) ((0, (τ⁻¹ * σ) i), sL (0, (τ⁻¹ * σ) i)) := by
    intro i
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail
        (Relation.ReflTransGen.single (h0_to_2 i)) (h2_to_2 (σ i))) (h2_to_1 (σ i)))
      (h1_to_1 (τ⁻¹ (σ i)))) (h1_to_0' (τ⁻¹ (σ i)))) (h0'_to_0 (τ⁻¹ (σ i)))
  let blk : (Fin 3 × Fin k) × Fin 2 → Fin k := fun ⟨⟨c, i⟩, _⟩ =>
    match c with
    | ⟨0, _⟩ => i
    | ⟨1, _⟩ => i
    | ⟨2, _⟩ => σ⁻¹ i
  have hE_blk : ∀ t u, E t u → blk u = blk t ∨ blk u = (τ⁻¹ * σ) (blk t) ∨ blk t = (τ⁻¹ * σ) (blk u) := by
    intro t u htu
    rcases t with ⟨⟨⟨_ | _ | _ | m, hm⟩, i⟩, b⟩
    · rcases htu with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · left; rfl
      · rcases fin2_eq_or_add b (sL (0, i)) with rfl | rfl
        · left; simp [π, mkPi, flip, fin2_add_ne, blk]
        · left; simp [π, mkPi, flip, fin2_add_ne, fin2_add_self, blk]
    · rcases htu with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · left; rfl
      · rcases fin2_eq_or_add b (sL (1, i)) with rfl | rfl
        · right; right; simp [π, mkPi, flip, fin2_add_ne, blk]
        · left; simp [π, mkPi, flip, fin2_add_ne, fin2_add_self, blk]
    · rcases htu with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · left; rfl
      · rcases fin2_eq_or_add b (sL (2, i)) with rfl | rfl
        · left; simp [π, mkPi, flip, fin2_add_ne, fin2_add_self, blk]
        · right; left; simp [π, mkPi, flip, fin2_add_ne, fin2_add_self, blk]
    · omega
  constructor
  · intro hconn i j
    have hreach := hconn ((0, i), sL (0, i)) ((0, j), sL (0, j))
    have horb : ∀ t u, Relation.ReflTransGen E t u → ∃ m : Nat, ((τ⁻¹ * σ)^[m]) (blk t) = blk u := by
      intro t u htu
      induction htu with
      | refl => exact ⟨0, rfl⟩
      | tail _ hstep ih =>
        rcases ih with ⟨m, hm⟩
        rcases hE_blk _ _ hstep with heq | hfwd | hbwd
        · exact ⟨m, by rw [heq, hm]⟩
        · exact ⟨m + 1, by rw [Function.iterate_succ_apply', hm, ← hfwd]⟩
        · have hfin_pow : ∀ a : Fin k, ∃ d : Nat, ((τ⁻¹ * σ)^[d]) ((τ⁻¹ * σ) a) = a := by
            intro a
            have hex : ∃ p q : Nat, p < q ∧ ((τ⁻¹ * σ)^[p]) a = ((τ⁻¹ * σ)^[q]) a := by
              by_contra h
              push_neg at h
              have hinj : Function.Injective (fun n : Fin (k + 1) => ((τ⁻¹ * σ)^[n.val]) a) := by
                intro p q hpq
                by_contra hne_pq
                rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_pq) with hlt | hgt
                · exact h p.val q.val hlt hpq
                · exact h q.val p.val hgt hpq.symm
              have := Fintype.card_le_of_injective _ hinj
              simp at this
            rcases hex with ⟨p, q, hpq, hEq⟩
            refine ⟨q - p - 1, ?_⟩
            have h1 : ((τ⁻¹ * σ)^[p]) a = ((τ⁻¹ * σ)^[p]) (((τ⁻¹ * σ)^[q - p]) a) := by
              rw [← Function.iterate_add_apply, show p + (q - p) = q by omega, hEq]
            have h2 := (τ⁻¹ * σ).injective.iterate p h1
            rw [show q - p = (q - p - 1) + 1 by omega, Function.iterate_succ_apply] at h2
            exact h2.symm
          obtain ⟨d, hd⟩ := hfin_pow (blk _)
          refine ⟨d + m, ?_⟩
          rw [Function.iterate_add_apply, hm, hbwd, hd]
    simpa [blk] using horb _ _ hreach
  · intro hcyc t u
    have hsymm : ∀ a b, Relation.ReflTransGen E a b → Relation.ReflTransGen E b a := by
      intro a b hab; induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs ih => exact Relation.ReflTransGen.head (redEdge_symm π _ _ hs) ih
    have hto0 : ∀ x, Relation.ReflTransGen E ((0, blk x), sL (0, blk x)) x := by
      rintro ⟨⟨⟨_ | _ | _ | m, hm⟩, i⟩, b⟩
      · rcases fin2_eq_or_add b (sL (0, i)) with rfl | rfl
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single (hL _)
      · have h0_1 : Relation.ReflTransGen E ((0, i), sL (0, i)) ((1, i), sL (1, i)) := by
          have s1 := hsymm _ _ (Relation.ReflTransGen.single (h0'_to_0 i))
          have s2 := hsymm _ _ (Relation.ReflTransGen.single (h1_to_0' i))
          have s3 := hsymm _ _ (Relation.ReflTransGen.single (h1_to_1 i))
          exact s1.trans (s2.trans s3)
        rcases fin2_eq_or_add b (sL (1, i)) with rfl | rfl
        · exact h0_1
        · exact Relation.ReflTransGen.tail h0_1 (h1_to_1 i)
      · have h0_2 : Relation.ReflTransGen E ((0, σ⁻¹ i), sL (0, σ⁻¹ i)) ((2, i), sL (2, i)) := by
          have := Relation.ReflTransGen.single (h0_to_2 (σ⁻¹ i))
          simpa using this
        rcases fin2_eq_or_add b (sL (2, i)) with rfl | rfl
        · exact h0_2
        · exact Relation.ReflTransGen.tail h0_2 (h2_to_2 i)
      · omega
    obtain ⟨m, hm⟩ := hcyc (blk t) (blk u)
    have hwalk : ∀ l a, Relation.ReflTransGen E ((0, a), sL (0, a))
        ((0, ((τ⁻¹ * σ)^[l]) a), sL (0, ((τ⁻¹ * σ)^[l]) a)) := by
      intro l; induction l with
      | zero => intro a; exact Relation.ReflTransGen.refl
      | succ l ih => intro a; rw [Function.iterate_succ_apply']; exact (ih a).trans (h6step _)
    have htu0 := hwalk m (blk t)
    rw [hm] at htu0
    exact (hsymm _ _ (hto0 t)).trans (htu0.trans (hto0 u))

private lemma mkPi_inj {k : Nat} :
    Function.Injective (fun q : (Fin 3 × Fin k → Fin 2) × (Fin 3 × Fin k → Fin 2) ×
        Equiv.Perm (Fin k) × Equiv.Perm (Fin k) => mkPi q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  intro ⟨sL1, sR1, σ1, τ1⟩ ⟨sL2, sR2, σ2, τ2⟩ heq
  have h_app : ∀ t, mkPi sL1 sR1 σ1 τ1 t = mkPi sL2 sR2 σ2 τ2 t := fun t => Equiv.ext_iff.mp heq t
  have hsL : sL1 = sL2 := by
    ext ⟨⟨_ | _ | _ | m, hm⟩, i⟩
    · have h := h_app ((0, i), sL1 (0, i))
      simp only [mkPi, Equiv.coe_fn_mk, ↓reduceIte] at h
      split_ifs at h with hb
      · exact congrArg Fin.val hb
      · simp at h
    · have h := h_app ((1, i), sL1 (1, i))
      simp only [mkPi, Equiv.coe_fn_mk, ↓reduceIte] at h
      split_ifs at h with hb
      · exact congrArg Fin.val hb
      · simp at h
    · have h := h_app ((2, i), sL1 (2, i))
      simp only [mkPi, Equiv.coe_fn_mk, ↓reduceIte] at h
      split_ifs at h with hb
      · exact congrArg Fin.val hb
      · simp at h
    · omega
  subst hsL
  have hσ : σ1 = σ2 := by
    apply Equiv.ext; intro i
    have h := h_app ((0, i), sL1 (0, i))
    simp only [mkPi, Equiv.coe_fn_mk, ↓reduceIte, Prod.mk.injEq] at h
    exact h.1.2
  subst hσ
  have hτ : τ1 = τ2 := by
    apply Equiv.ext; intro i
    have h := h_app ((1, i), sL1 (1, i))
    simp only [mkPi, Equiv.coe_fn_mk, ↓reduceIte, Prod.mk.injEq] at h
    exact h.1.2
  subst hτ
  have hsR : sR1 = sR2 := by
    funext ⟨c, i⟩
    rcases c with ⟨_ | _ | _ | m, hm⟩
    · have h := h_app ((0, σ1⁻¹ i), sL1 (0, σ1⁻¹ i))
      simp only [mkPi, Equiv.coe_fn_mk, ↓reduceIte, perm_apply_inv, Prod.mk.injEq] at h
      exact h.2
    · have h := h_app ((1, τ1⁻¹ i), sL1 (1, τ1⁻¹ i))
      simp only [mkPi, Equiv.coe_fn_mk, ↓reduceIte, perm_apply_inv, Prod.mk.injEq] at h
      exact h.2
    · have h := h_app ((0, i), sL1 (0, i) + 1)
      simp only [mkPi, Equiv.coe_fn_mk, fin2_add_ne, ↓reduceIte, Prod.mk.injEq] at h
      exact h.2
    · omega
  subst hsR
  rfl

private lemma exists_mkPi_of_allowed_fullConn {k : Nat} (hk : 1 ≤ k)
    (π : Equiv.Perm ((Fin 3 × Fin k) × Fin 2))
    (hall : ∀ t, allowed9 k t.1 (π t).1) (hconn : fullConn π) :
    ∃ (sL sR : Fin 3 × Fin k → Fin 2) (σ τ : Equiv.Perm (Fin k)),
      π = mkPi sL sR σ τ ∧ IsSingleCycle (τ⁻¹ * σ) := by
  have hno_pair : ∀ (c d : Fin 3 × Fin k), ¬ ((π (c, 0)).1 = d ∧ (π (c, 1)).1 = d) := by
    intro c d ⟨h0, h1⟩
    have hclosed : ∀ t u, redEdge π (fun _ => true) (fun _ => true) t u → t.1 = c → u.1 = c := by
      intro t u htu htc
      rcases htu with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact htc
      · have hπt : (π t).1 = d := by
          rcases t with ⟨ct, bt⟩; dsimp only at htc; subst htc
          rcases fin2_eq_or_add bt 0 with rfl | rfl <;> assumption
        have hdisj : π (c, 0) ≠ π (c, 1) := fun h => by have := π.injective h; simp at this
        have hcover : ∀ x : (Fin 3 × Fin k) × Fin 2, x.1 = d → x = π (c, 0) ∨ x = π (c, 1) := by
          intro ⟨dx, bx⟩ hdx; dsimp only at hdx; subst hdx
          have hne01 : (π (c, 0)).2 ≠ (π (c, 1)).2 := fun h => hdisj (Prod.ext (h0.trans h1.symm) h)
          generalize hp0 : π (c, 0) = p0 at h0 hne01 ⊢
          generalize hp1 : π (c, 1) = p1 at h1 hne01 ⊢
          rcases p0 with ⟨d0, b0⟩; rcases p1 with ⟨d1, b1⟩
          dsimp only at h0 h1 hne01; subst h0; subst h1
          rcases fin2_eq_or_add b0 0 with rfl | rfl <;>
          rcases fin2_eq_or_add b1 0 with rfl | rfl <;>
          rcases fin2_eq_or_add bx 0 with rfl | rfl <;> simp_all
        rcases hcover (flip (π t)) (by simpa [flip] using hπt) with heq | heq
        · rw [heq]; simp
        · rw [heq]; simp
    have hrtg : ∀ u, Relation.ReflTransGen (redEdge π (fun _ => true) (fun _ => true)) (c, 0) u → u.1 = c := by
      intro u hu; induction hu with
      | refl => rfl
      | tail _ hstep ih => exact hclosed _ _ hstep ih
    let c' : Fin 3 × Fin k := (c.1 + 1, c.2)
    have hc' : c' ≠ c := by
      intro h; have h1 := congrArg Prod.fst h; dsimp only [c'] at h1
      have hval := congrArg Fin.val h1
      generalize hc1 : c.1 = x at hval
      fin_cases x <;> simp at hval
    exact hc' (hrtg (c', 0) (hconn (c, 0) (c', 0)))
  have hno_pair_inv : ∀ (c d : Fin 3 × Fin k), ¬ ((π⁻¹ (d, 0)).1 = c ∧ (π⁻¹ (d, 1)).1 = c) := by
    intro c d ⟨h0, h1⟩
    apply hno_pair c d
    have hne : (π⁻¹ (d, 0)).2 ≠ (π⁻¹ (d, 1)).2 := by
      intro heq; have := π⁻¹.injective (Prod.ext (h0.trans h1.symm) heq); simp at this
    have hcov : ∀ b : Fin 2, (c, b) = π⁻¹ (d, 0) ∨ (c, b) = π⁻¹ (d, 1) := by
      intro b
      generalize hq0 : π⁻¹ (d, 0) = q0 at h0 hne ⊢
      generalize hq1 : π⁻¹ (d, 1) = q1 at h1 hne ⊢
      rcases q0 with ⟨c0, b0⟩; rcases q1 with ⟨c1, b1⟩
      dsimp only at h0 h1 hne; subst h0; subst h1
      rcases fin2_eq_or_add b0 0 with rfl | rfl <;>
      rcases fin2_eq_or_add b1 0 with rfl | rfl <;>
      rcases fin2_eq_or_add b 0 with rfl | rfl <;> simp_all
    constructor
    · rcases hcov 0 with h | h <;> (rw [h]; simp)
    · rcases hcov 1 with h | h <;> (rw [h]; simp)
  have h2L : ∀ i : Fin k, ∃ b : Fin 2, (π ((2, i), b)).1 = (0, i) ∧ (π ((2, i), b + 1)).1 = (1, i) := by
    intro i
    have hopt : ∀ b, (π ((2, i), b)).1 = (0, i) ∨ (π ((2, i), b)).1 = (1, i) := by
      intro b
      have ha := hall ((2, i), b)
      simp only [allowed9] at ha
      rcases ha with ⟨h1, _⟩ | ⟨_, hlt, heq⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · simp at h1
      · generalize hp : (π ((2, i), b)).1 = p at hlt heq ⊢
        rcases p with ⟨⟨_ | _ | _ | m, hm⟩, j⟩; dsimp only at hlt heq
        · left; exact Prod.ext (Fin.ext rfl) heq.symm
        · right; exact Prod.ext (Fin.ext rfl) heq.symm
        · simp at hlt
        · omega
      · simp at h1
      · simp at h1
    rcases hopt 0 with h0 | h0 <;> rcases hopt 1 with h1 | h1
    · exact absurd ⟨h0, h1⟩ (hno_pair (2, i) (0, i))
    · exact ⟨0, h0, h1⟩
    · exact ⟨1, h1, h0⟩
    · exact absurd ⟨h0, h1⟩ (hno_pair (2, i) (1, i))
  have h2R : ∀ i : Fin k, ∃ b : Fin 2, (π⁻¹ ((2, i), b)).1 = (0, i) ∧ (π⁻¹ ((2, i), b + 1)).1 = (1, i) := by
    intro i
    have hopt : ∀ b, (π⁻¹ ((2, i), b)).1 = (0, i) ∨ (π⁻¹ ((2, i), b)).1 = (1, i) := by
      intro b
      have ha := hall (π⁻¹ ((2, i), b))
      simp only [perm_apply_inv, allowed9] at ha
      rcases ha with ⟨hlt, _, heq⟩ | ⟨_, h2, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      · generalize hp : (π⁻¹ ((2, i), b)).1 = p at hlt heq ⊢
        rcases p with ⟨⟨_ | _ | _ | m, hm⟩, j⟩; dsimp only at hlt heq
        · left; exact Prod.ext (Fin.ext rfl) heq
        · right; exact Prod.ext (Fin.ext rfl) heq
        · simp at hlt
        · omega
      · simp at h2
      · simp at h2
      · simp at h2
    rcases hopt 0 with h0 | h0 <;> rcases hopt 1 with h1 | h1
    · exact absurd ⟨h0, h1⟩ (hno_pair_inv (0, i) (2, i))
    · exact ⟨0, h0, h1⟩
    · exact ⟨1, h1, h0⟩
    · exact absurd ⟨h0, h1⟩ (hno_pair_inv (1, i) (2, i))
  choose b2L hb2L0 hb2L1 using h2L
  choose b2R hb2R0 hb2R1 using h2R
  let sL : Fin 3 × Fin k → Fin 2 := fun ⟨c, i⟩ =>
    match c with
    | ⟨0, _⟩ => (π⁻¹ ((2, i), b2R i)).2 + 1
    | ⟨1, _⟩ => (π⁻¹ ((2, i), b2R i + 1)).2 + 1
    | ⟨2, _⟩ => b2L i
  let sR : Fin 3 × Fin k → Fin 2 := fun ⟨c, i⟩ =>
    match c with
    | ⟨0, _⟩ => (π ((2, i), b2L i)).2 + 1
    | ⟨1, _⟩ => (π ((2, i), b2L i + 1)).2 + 1
    | ⟨2, _⟩ => b2R i
  have hf_0to2 : ∀ i, π ((0, i), sL (0, i) + 1) = ((2, i), sR (2, i)) := by
    intro i
    have h1 : ((0, i), sL (0, i) + 1) = π⁻¹ ((2, i), b2R i) :=
      Prod.ext (hb2R0 i).symm (by simp [sL, fin2_add_self])
    rw [h1, perm_apply_inv]
  have hf_1to2 : ∀ i, π ((1, i), sL (1, i) + 1) = ((2, i), sR (2, i) + 1) := by
    intro i
    have h1 : ((1, i), sL (1, i) + 1) = π⁻¹ ((2, i), b2R i + 1) :=
      Prod.ext (hb2R1 i).symm (by simp [sL, fin2_add_self])
    rw [h1, perm_apply_inv]
  have hf_2to0 : ∀ i, π ((2, i), sL (2, i)) = ((0, i), sR (0, i) + 1) := by
    intro i; exact Prod.ext (hb2L0 i) (by simp [sL, sR, fin2_add_self])
  have hf_2to1 : ∀ i, π ((2, i), sL (2, i) + 1) = ((1, i), sR (1, i) + 1) := by
    intro i; exact Prod.ext (hb2L1 i) (by simp [sL, sR, fin2_add_self])
  have h0_img : ∀ i, (π ((0, i), sL (0, i))).1.1 = 0 ∧
      (π ((0, i), sL (0, i))).2 = sR (0, (π ((0, i), sL (0, i))).1.2) := by
    intro i
    have ha := hall ((0, i), sL (0, i))
    simp only [allowed9] at ha
    have hc0 : (π ((0, i), sL (0, i))).1.1 = 0 := by
      rcases ha with ⟨_, h2, hi⟩ | ⟨h2, _⟩ | ⟨h1, _⟩ | ⟨_, h0⟩
      · exfalso
        have h1 : (π ((0, i), sL (0, i))).1 = (2, i) := Prod.ext (Fin.ext h2) hi.symm
        rcases fin2_eq_or_add (π ((0, i), sL (0, i))).2 (sR (2, i)) with hb | hb
        · have heq : π ((0, i), sL (0, i)) = π ((0, i), sL (0, i) + 1) := (Prod.ext h1 hb).trans (hf_0to2 i).symm
          exact fin2_add_ne (sL (0, i)) (congrArg Prod.snd (π.injective heq)).symm
        · have heq : π ((0, i), sL (0, i)) = π ((1, i), sL (1, i) + 1) := (Prod.ext h1 hb).trans (hf_1to2 i).symm
          have := congrArg (fun x => x.1.1) (π.injective heq); simp at this
      · simp at h2
      · simp at h1
      · exact Fin.ext h0
    refine ⟨hc0, ?_⟩
    set j := (π ((0, i), sL (0, i))).1.2 with hj_def
    rcases fin2_eq_or_add (π ((0, i), sL (0, i))).2 (sR (0, j)) with hb | hb
    · exact hb
    · exfalso
      have h1 : (π ((0, i), sL (0, i))).1 = (0, j) := Prod.ext hc0 hj_def.symm
      have heq : π ((0, i), sL (0, i)) = π ((2, j), sL (2, j)) := (Prod.ext h1 hb).trans (hf_2to0 j).symm
      have := congrArg (fun x => x.1.1) (π.injective heq); simp at this
  have h1_img : ∀ i, (π ((1, i), sL (1, i))).1.1 = 1 ∧
      (π ((1, i), sL (1, i))).2 = sR (1, (π ((1, i), sL (1, i))).1.2) := by
    intro i
    have ha := hall ((1, i), sL (1, i))
    simp only [allowed9] at ha
    have hc1 : (π ((1, i), sL (1, i))).1.1 = 1 := by
      rcases ha with ⟨_, h2, hi⟩ | ⟨h2, _⟩ | ⟨_, h1⟩ | ⟨h0, _⟩
      · exfalso
        have h1 : (π ((1, i), sL (1, i))).1 = (2, i) := Prod.ext (Fin.ext h2) hi.symm
        rcases fin2_eq_or_add (π ((1, i), sL (1, i))).2 (sR (2, i)) with hb | hb
        · have heq : π ((1, i), sL (1, i)) = π ((0, i), sL (0, i) + 1) := (Prod.ext h1 hb).trans (hf_0to2 i).symm
          have := congrArg (fun x => x.1.1) (π.injective heq); simp at this
        · have heq : π ((1, i), sL (1, i)) = π ((1, i), sL (1, i) + 1) := (Prod.ext h1 hb).trans (hf_1to2 i).symm
          exact fin2_add_ne (sL (1, i)) (congrArg Prod.snd (π.injective heq)).symm
      · simp at h2
      · exact Fin.ext h1
      · simp at h0
    refine ⟨hc1, ?_⟩
    set j := (π ((1, i), sL (1, i))).1.2 with hj_def
    rcases fin2_eq_or_add (π ((1, i), sL (1, i))).2 (sR (1, j)) with hb | hb
    · exact hb
    · exfalso
      have h1 : (π ((1, i), sL (1, i))).1 = (1, j) := Prod.ext hc1 hj_def.symm
      have heq : π ((1, i), sL (1, i)) = π ((2, j), sL (2, j) + 1) := (Prod.ext h1 hb).trans (hf_2to1 j).symm
      have := congrArg (fun x => x.1.1) (π.injective heq); simp at this
  let σf : Fin k → Fin k := fun i => (π ((0, i), sL (0, i))).1.2
  have hσ_inj : Function.Injective σf := by
    intro i1 i2 hEq
    have h1 := h0_img i1; have h2 := h0_img i2
    have hEq' : (π ((0, i1), sL (0, i1))).1.2 = (π ((0, i2), sL (0, i2))).1.2 := hEq
    have hπ : π ((0, i1), sL (0, i1)) = π ((0, i2), sL (0, i2)) :=
      Prod.ext (Prod.ext (h1.1.trans h2.1.symm) hEq') (h1.2.trans (by rw [hEq']; exact h2.2.symm))
    exact congrArg (fun x => x.1.2) (π.injective hπ)
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective σf (Finite.injective_iff_bijective.mp hσ_inj)
  let τf : Fin k → Fin k := fun i => (π ((1, i), sL (1, i))).1.2
  have hτ_inj : Function.Injective τf := by
    intro i1 i2 hEq
    have h1 := h1_img i1; have h2 := h1_img i2
    have hEq' : (π ((1, i1), sL (1, i1))).1.2 = (π ((1, i2), sL (1, i2))).1.2 := hEq
    have hπ : π ((1, i1), sL (1, i1)) = π ((1, i2), sL (1, i2)) :=
      Prod.ext (Prod.ext (h1.1.trans h2.1.symm) hEq') (h1.2.trans (by rw [hEq']; exact h2.2.symm))
    exact congrArg (fun x => x.1.2) (π.injective hπ)
  let τ : Equiv.Perm (Fin k) := Equiv.ofBijective τf (Finite.injective_iff_bijective.mp hτ_inj)
  have hπ_eq : π = mkPi sL sR σ τ := by
    apply Equiv.ext
    rintro ⟨⟨⟨_ | _ | _ | m, hm⟩, i⟩, b⟩
    · rcases fin2_eq_or_add b (sL (0, i)) with rfl | rfl
      · simp only [mkPi, Equiv.coe_fn_mk, ↓reduceIte]
        exact Prod.ext (Prod.ext (h0_img i).1 rfl) (h0_img i).2
      · simp only [mkPi, Equiv.coe_fn_mk, fin2_add_ne, ↓reduceIte]
        exact hf_0to2 i
    · rcases fin2_eq_or_add b (sL (1, i)) with rfl | rfl
      · simp only [mkPi, Equiv.coe_fn_mk, ↓reduceIte]
        exact Prod.ext (Prod.ext (h1_img i).1 rfl) (h1_img i).2
      · simp only [mkPi, Equiv.coe_fn_mk, fin2_add_ne, ↓reduceIte]
        exact hf_1to2 i
    · rcases fin2_eq_or_add b (sL (2, i)) with rfl | rfl
      · simp only [mkPi, Equiv.coe_fn_mk, ↓reduceIte]
        exact hf_2to0 i
      · simp only [mkPi, Equiv.coe_fn_mk, fin2_add_ne, ↓reduceIte]
        exact hf_2to1 i
    · omega
  refine ⟨sL, sR, σ, τ, hπ_eq, ?_⟩
  rw [hπ_eq] at hconn
  exact (mkPi_fullConn_iff sL sR σ τ).mp hconn

private lemma main_2409 {k : Nat} (hk : 1 ≤ k) {K : Type*} [CommSemiring K] (W : Fin k → Fin k → K) :
    let C := Fin 3 × Fin k
    let S := C × Fin 2
    let lifts := Finset.univ.filter (fun w : Fin 9 → Equiv.Perm S =>
      (∀ e t, if e.val = 8 then allowed9 k t.1 (w e t).1 else t.1 = (w e t).1) ∧
      ∀ x y, Relation.ReflTransGen (liftSymm w) x y)
    let weight := fun (w : Fin 9 → Equiv.Perm S) =>
      ∏ t : S, if t.1.1.val = 0 ∧ ((w 8 t).1.1.val = 0) then W t.1.2 (w 8 t).1.2 else 1
    (∑ w ∈ lifts, weight w) =
      (((2 * (3 * k) + 1) * 2 ^ (8 * (3 * k)) * Nat.factorial (k - 1) : Nat) : K) *
        (∑ σ : Equiv.Perm (Fin k), ∏ i, W i (σ i)) := by
  dsimp only
  let wt : Equiv.Perm ((Fin 3 × Fin k) × Fin 2) → K := fun π =>
    ∏ t : (Fin 3 × Fin k) × Fin 2, if t.1.1.val = 0 ∧ ((π t).1.1.val = 0) then W t.1.2 (π t).1.2 else 1
  have h1 := sum_over_lifts (allowed9 k) wt
  dsimp only at h1
  refine Eq.trans ?_ (Eq.trans h1 ?_)
  · apply Finset.sum_congr
    · ext w; simp
    · intro w _; rfl
  have hcardC : Fintype.card (Fin 3 × Fin k) = 3 * k := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [hcardC]
  let dom := Finset.univ.filter (fun q : (Fin 3 × Fin k → Fin 2) × (Fin 3 × Fin k → Fin 2) ×
      Equiv.Perm (Fin k) × Equiv.Perm (Fin k) => IsSingleCycle (q.2.2.2⁻¹ * q.2.2.1))
  have himg : dom.image (fun q => mkPi q.1 q.2.1 q.2.2.1 q.2.2.2) =
      Finset.univ.filter (fun π : Equiv.Perm ((Fin 3 × Fin k) × Fin 2) =>
        (∀ t, allowed9 k t.1 (π t).1) ∧ fullConn π) := by
    ext π
    simp only [Finset.mem_image, dom, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨sL, sR, σ, τ⟩, hcyc, rfl⟩
      exact ⟨mkPi_allowed sL sR σ τ, (mkPi_fullConn_iff sL sR σ τ).mpr hcyc⟩
    · rintro ⟨hall, hconn⟩
      obtain ⟨sL, sR, σ, τ, rfl, hcyc⟩ := exists_mkPi_of_allowed_fullConn hk π hall hconn
      exact ⟨(sL, sR, σ, τ), hcyc, rfl⟩
  trans (((2 * (3 * k) + 1) * 2 ^ (6 * (3 * k)) : Nat) : K) * ∑ q ∈ dom, wt (mkPi q.1 q.2.1 q.2.2.1 q.2.2.2)
  · congr 1
    rw [← Finset.sum_image (fun a _ b _ h => mkPi_inj h)]
    apply Finset.sum_congr
    · rw [himg]; ext π; simp
    · intro _ _; rfl
  have hwt_eq : ∑ q ∈ dom, wt (mkPi q.1 q.2.1 q.2.2.1 q.2.2.2) =
      ∑ q ∈ dom, ∏ i : Fin k, W i (q.2.2.1 i) :=
    Finset.sum_congr rfl fun q _ => mkPi_weight W q.1 q.2.1 q.2.2.1 q.2.2.2
  rw [hwt_eq]
  have hsum_dom : ∑ q ∈ dom, (∏ i : Fin k, W i (q.2.2.1 i)) =
      ((2 ^ (2 * (3 * k)) * Nat.factorial (k - 1) : Nat) : K) *
        (∑ σ : Equiv.Perm (Fin k), ∏ i : Fin k, W i (σ i)) := by
    rw [Finset.sum_filter]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ (σ : Equiv.Perm (Fin k)),
        (∑ τ : Equiv.Perm (Fin k), if IsSingleCycle (τ⁻¹ * σ) then ∏ i : Fin k, W i (σ i) else 0) =
        ((Nat.factorial (k - 1) : Nat) : K) * ∏ i : Fin k, W i (σ i) := by
      intro σ
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      let eτ : Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k) :=
        { toFun := fun τ => τ⁻¹ * σ
          invFun := fun γ => σ * γ⁻¹
          left_inv := fun τ => by simp [mul_assoc]
          right_inv := fun γ => by simp [mul_assoc] }
      have himg_τ : (Finset.univ.filter (fun τ : Equiv.Perm (Fin k) => IsSingleCycle (τ⁻¹ * σ))).image eτ =
          Finset.univ.filter (fun γ : Equiv.Perm (Fin k) => IsSingleCycle γ) := by
        ext γ
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨τ, hτ, rfl⟩; exact hτ
        · intro hγ; refine ⟨σ * γ⁻¹, ?_, by simp [eτ, mul_assoc]⟩; simpa [mul_assoc] using hγ
      rw [← Finset.card_image_of_injective _ eτ.injective, himg_τ, singleCycle_card hk]
    simp only [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, hcardC, Fintype.card_fin]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, hcardC, Fintype.card_fin]
    rw [nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    have hpow : (2 : K) ^ (3 * k) * (2 : K) ^ (3 * k) = (2 : K) ^ (2 * (3 * k)) := by
      rw [← pow_add, two_mul]
    generalize (∑ σ : Equiv.Perm (Fin k), ∏ i : Fin k, W i (σ i)) = S
    calc (2 : K) ^ (3 * k) * ((2 : K) ^ (3 * k) * ((Nat.factorial (k - 1) : K) * S))
        = ((2 : K) ^ (3 * k) * (2 : K) ^ (3 * k)) * (Nat.factorial (k - 1) : K) * S := by ring
      _ = (2 : K) ^ (2 * (3 * k)) * (Nat.factorial (k - 1) : K) * S := by rw [hpow]
  rw [hsum_dom, ← mul_assoc, ← Nat.cast_mul]
  congr 2
  have hpow8 : 2 ^ (6 * (3 * k)) * 2 ^ (2 * (3 * k)) = 2 ^ (8 * (3 * k)) := by
    rw [← pow_add, show 6 * (3 * k) + 2 * (3 * k) = 8 * (3 * k) by omega]
  calc (2 * (3 * k) + 1) * 2 ^ (6 * (3 * k)) * (2 ^ (2 * (3 * k)) * Nat.factorial (k - 1))
      = (2 * (3 * k) + 1) * (2 ^ (6 * (3 * k)) * 2 ^ (2 * (3 * k))) * Nat.factorial (k - 1) := by ring
    _ = (2 * (3 * k) + 1) * 2 ^ (8 * (3 * k)) * Nat.factorial (k - 1) := by rw [hpow8]

end PEqualNP.Outside.L_lib_2409_aux

theorem PEqualNP.Outside.L_lib_2409 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k : Nat), 1 ≤ k → ∀ (K : Type) [CommSemiring K] (W : Fin k → Fin k → K),
  let C := Fin 3 × Fin k
  let allowed : C → C → Prop := fun u v =>
    (u.1.val < 2 ∧ v.1.val = 2 ∧ u.2 = v.2) ∨
    (u.1.val = 2 ∧ v.1.val < 2 ∧ u.2 = v.2) ∨
    (u.1.val = 1 ∧ v.1.val = 1) ∨ (u.1.val = 0 ∧ v.1.val = 0)
  let S := C × Fin 2
  let src : Fin 9 → Fin 8 := ![0,1,2,3,4,5,6,7,0]
  let dst : Fin 9 → Fin 8 := ![1,2,3,0,5,6,7,4,4]
  let arc := fun (w : Fin 9 → Equiv.Perm S) (x y : Fin 8 × S) =>
    ∃ e, x.1 = src e ∧ y.1 = dst e ∧ w e x.2 = y.2
  let lifts := Finset.univ.filter (fun w : Fin 9 → Equiv.Perm S =>
    (∀ e t, if e.val = 8 then allowed t.1 (w e t).1 else t.1 = (w e t).1) ∧
    ∀ x y, Relation.ReflTransGen (fun u v => arc w u v ∨ arc w v u) x y)
  let weight := fun (w : Fin 9 → Equiv.Perm S) =>
    ∏ t : S, if t.1.1.val = 0 ∧ ((w 8 t).1.1.val = 0) then W t.1.2 (w 8 t).1.2 else 1
  (∑ w ∈ lifts, weight w) =
    (((2*(3*k)+1) * 2^(8*(3*k)) * Nat.factorial (k-1) : Nat) : K) *
      (∑ σ : Equiv.Perm (Fin k), ∏ i, W i (σ i)) := by
  intro k hk K _ W
  dsimp only
  have h := PEqualNP.Outside.L_lib_2409_aux.main_2409 hk W
  dsimp only at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  · apply Finset.sum_congr
    · ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr (forall_congr' fun e => forall_congr' fun t => ?_) Iff.rfl
      by_cases he : e.val = 8 <;> simp [he, PEqualNP.Outside.L_lib_2409_aux.allowed9]
    · intro w _
      apply Finset.prod_congr rfl
      intro t _
      by_cases ht : t.1.1.val = 0 ∧ ((w 8 t).1.1.val = 0) <;> simp [ht]
  · congr 1
    apply Finset.sum_congr
    · ext σ; simp
    · intro σ _; rfl
