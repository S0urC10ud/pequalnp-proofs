import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.L_lib_2407_aux

open Classical

private lemma perm_apply_inv {α : Type*} (π : Equiv.Perm α) (x : α) : π (π⁻¹ x) = x :=
  π.apply_symm_apply x

private lemma perm_inv_apply {α : Type*} (π : Equiv.Perm α) (x : α) : π⁻¹ (π x) = x :=
  π.symm_apply_apply x

private lemma rtg_mono {α : Type*} {r s : α → α → Prop}
    (h : ∀ a b, r a b → s a b) {a b : α} (hab : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen s a b := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (h _ _ hstep)

private lemma rtg_symm {α : Type*} {r : α → α → Prop}
    (hsym : ∀ a b, r a b → r b a) {a b : α} (hab : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen r b a := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hsym _ _ hbc) ih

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

private lemma flip_fst {C : Type*} (t : C × Fin 2) : (flip t).1 = t.1 := rfl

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


/-! ### Part 2: Exact Count of Connected Allowed Bridge Permutations for L-lib-2407 -/

private def allowed2407 {a b : Nat} (X Y : Fin a → Fin b → Prop) :
    (Fin a ⊕ Fin b) → (Fin a ⊕ Fin b) → Prop :=
  fun u v =>
    Sum.elim (fun i => Sum.elim (fun _ => True) (fun j => X i j ∧ Y i j) v)
      (fun j => Sum.elim (fun i => j.val = 0 ∧ i.val = 0) (fun _ => True) v) u

private lemma card_fixedPerm {n : Nat} (hn : 1 ≤ n) :
    Fintype.card {e : Equiv.Perm (Fin n) // e ⟨0, by omega⟩ = ⟨0, by omega⟩} = Nat.factorial (n - 1) := by
  let z0 : Fin n := ⟨0, by omega⟩
  let nz := {x : Fin n // x ≠ z0}
  have hcard_nz : Fintype.card nz = n - 1 := by
    have h1 := Fintype.card_subtype_compl (fun x : Fin n => x = z0)
    have h2 : Fintype.card {x : Fin n // x = z0} = 1 := Fintype.card_unique
    rw [Fintype.card_fin, h2] at h1
    exact h1
  let toPerm : {e : Equiv.Perm (Fin n) // e z0 = z0} ≃ Equiv.Perm nz :=
    { toFun := fun ⟨e, he⟩ =>
        { toFun := fun ⟨x, hx⟩ => ⟨e x, fun h => hx (e.injective (h.trans he.symm))⟩
          invFun := fun ⟨x, hx⟩ => ⟨e⁻¹ x, fun h => hx (by rw [← he, ← h, perm_apply_inv])⟩
          left_inv := fun ⟨x, hx⟩ => Subtype.ext (e.symm_apply_apply x)
          right_inv := fun ⟨x, hx⟩ => Subtype.ext (e.apply_symm_apply x) }
      invFun := fun f =>
        ⟨{ toFun := fun x => if hx : x = z0 then z0 else (f ⟨x, hx⟩).1
           invFun := fun x => if hx : x = z0 then z0 else (f⁻¹ ⟨x, hx⟩).1
           left_inv := fun x => by
             by_cases hx : x = z0
             · simp [hx]
             · simp only [hx, ↓reduceDIte]
               have hne : (f ⟨x, hx⟩).1 ≠ z0 := (f ⟨x, hx⟩).2
               simp only [hne, ↓reduceDIte]
               exact congrArg Subtype.val (f.symm_apply_apply ⟨x, hx⟩)
           right_inv := fun x => by
             by_cases hx : x = z0
             · simp [hx]
             · simp only [hx, ↓reduceDIte]
               have hne : (f⁻¹ ⟨x, hx⟩).1 ≠ z0 := (f⁻¹ ⟨x, hx⟩).2
               simp only [hne, ↓reduceDIte]
               exact congrArg Subtype.val (f.apply_symm_apply ⟨x, hx⟩) },
         by simp⟩
      left_inv := fun ⟨e, he⟩ => by
        apply Subtype.ext
        apply Equiv.ext
        intro x
        by_cases hx : x = z0
        · simp [hx, he]
        · simp [hx]
      right_inv := fun f => by
        apply Equiv.ext
        rintro ⟨x, hx⟩
        apply Subtype.ext
        simp [hx] }
  rw [Fintype.card_congr toPerm, Fintype.card_perm, hcard_nz]

private def stepPerm {C : Type*} (π : Equiv.Perm (C × Fin 2)) : Equiv.Perm (C × Fin 2) :=
  { toFun := fun t => π⁻¹ (flip (π (flip t)))
    invFun := fun t => flip (π⁻¹ (flip (π t)))
    left_inv := fun t => by simp [flip_flip, perm_apply_inv]
    right_inv := fun t => by simp [flip_flip, perm_apply_inv] }

private lemma flip_stepPerm {C : Type*} (π : Equiv.Perm (C × Fin 2)) (t : C × Fin 2) :
    flip (stepPerm π t) = (stepPerm π).symm (flip t) := by
  simp [stepPerm, flip_flip]

private lemma flip_stepPerm_iter {C : Type*} (π : Equiv.Perm (C × Fin 2)) (m : Nat) (t : C × Fin 2) :
    flip (((stepPerm π)^[m]) t) = (((stepPerm π).symm^[m]) (flip t)) := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, flip_stepPerm]

private lemma stepPerm_iter_cancel_left {C : Type*} (π : Equiv.Perm (C × Fin 2)) (m : Nat) (t : C × Fin 2) :
    (((stepPerm π).symm^[m]) (((stepPerm π)^[m]) t)) = t := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', (stepPerm π).symm_apply_apply, ih]

private lemma stepPerm_iter_cancel_right {C : Type*} (π : Equiv.Perm (C × Fin 2)) (m : Nat) (t : C × Fin 2) :
    (((stepPerm π)^[m]) (((stepPerm π).symm^[m]) t)) = t := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', (stepPerm π).apply_symm_apply, ih]

private lemma flip_ne_stepPerm_iter {C : Type*} (π : Equiv.Perm (C × Fin 2)) (x0 : C × Fin 2) (m : Nat) :
    ((stepPerm π)^[m]) x0 ≠ flip x0 := by
  intro h
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · let y := ((stepPerm π)^[r]) x0
    have h1 : flip y = y := by
      dsimp only [y]
      rw [flip_stepPerm_iter, ← h, Function.iterate_add_apply, stepPerm_iter_cancel_left]
    exact flip_ne y h1
  · let y := flip (((stepPerm π)^[r]) x0)
    have h1 : π⁻¹ (flip (π y)) = y := by
      have h2 : ((stepPerm π)^[r + 1]) x0 = π⁻¹ (flip (π y)) := by
        rw [Function.iterate_succ_apply']; rfl
      rw [← h2]
      dsimp only [y]
      rw [flip_stepPerm_iter, ← h]
      conv_rhs => rw [show 2 * r + 1 = r + (r + 1) by omega, Function.iterate_add_apply, stepPerm_iter_cancel_left]
    have h2 : flip (π y) = π y := by
      have := congrArg π h1; rwa [perm_apply_inv] at this
    exact flip_ne (π y) h2

private lemma redEdge_full_step {C : Type*} (π : Equiv.Perm (C × Fin 2)) (t : C × Fin 2) :
    Relation.ReflTransGen (redEdge π (fun _ => true) (fun _ => true)) t (stepPerm π t) := by
  have h1 : redEdge π (fun _ => true) (fun _ => true) t (flip t) := Or.inl ⟨rfl, rfl⟩
  have h2 : redEdge π (fun _ => true) (fun _ => true) (flip t) (stepPerm π t) := Or.inr ⟨rfl, rfl⟩
  exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single h1) (Relation.ReflTransGen.single h2)

private lemma redEdge_full_step_iter {C : Type*} (π : Equiv.Perm (C × Fin 2)) (m : Nat) (t : C × Fin 2) :
    Relation.ReflTransGen (redEdge π (fun _ => true) (fun _ => true)) t (((stepPerm π)^[m]) t) := by
  induction m with
  | zero => exact Relation.ReflTransGen.refl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact Relation.ReflTransGen.trans ih (redEdge_full_step π _)

private lemma orbit_decomposition {C : Type*} [Fintype C] (π : Equiv.Perm (C × Fin 2))
    (hconn : fullConn π) (x0 : C × Fin 2) :
    let N := Fintype.card C
    (∀ i j : Fin N, (((stepPerm π)^[i.val]) x0).1 = (((stepPerm π)^[j.val]) x0).1 → i = j) ∧
    (∀ i j : Fin N, (π (((stepPerm π)^[i.val]) x0)).1 = (π (((stepPerm π)^[j.val]) x0)).1 → i = j) ∧
    ((stepPerm π)^[N]) x0 = x0 := by
  let N := Fintype.card C
  let f := stepPerm π
  have hfin : ∃ d > 0, (f^[d]) x0 = x0 := by
    have hp : ∃ i j : Fin (Fintype.card (C × Fin 2) + 1), i ≠ j ∧ (f^[i.val]) x0 = (f^[j.val]) x0 := by
      by_contra h
      push_neg at h
      have hcard := Fintype.card_le_of_injective (fun i : Fin (Fintype.card (C × Fin 2) + 1) => (f^[i.val]) x0)
        (fun i j hij => by by_contra hne; exact h i j hne hij)
      rw [Fintype.card_fin] at hcard; omega
    obtain ⟨i, j, hne, hij⟩ := hp
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hne.symm hij.symm (by omega)
    refine ⟨j.val - i.val, by omega, ?_⟩
    have h1 : (f^[i.val]) ((f^[j.val - i.val]) x0) = (f^[i.val]) x0 := by
      rw [← Function.iterate_add_apply, show i.val + (j.val - i.val) = j.val by omega, ← hij]
    exact f.injective.iterate i.val h1
  let d := Nat.find hfin
  have hd_pos : 0 < d := (Nat.find_spec hfin).1
  have hd_eq : (f^[d]) x0 = x0 := (Nat.find_spec hfin).2
  have hd_min : ∀ m, 0 < m → m < d → (f^[m]) x0 ≠ x0 := fun m hm hlt heq =>
    Nat.find_min hfin hlt ⟨hm, heq⟩
  have hiter_mod : ∀ m, (f^[m]) x0 = (f^[m % d]) x0 := by
    intro m
    have hmul : ∀ q, (f^[q * d]) x0 = x0 := by
      intro q
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hd_eq]
    conv_lhs => rw [← Nat.div_add_mod m d, add_comm, Function.iterate_add_apply, Nat.mul_comm, hmul]
  have hprev_eq : ∀ m < d, π⁻¹ (flip (π ((f^[m]) x0))) = flip ((f^[(m + d - 1) % d]) x0) := by
    intro m hm
    have hstep1 : (f^[((m + d - 1) % d) + 1]) x0 = (f^[m]) x0 := by
      rw [hiter_mod (((m + d - 1) % d) + 1)]
      have hmod : (((m + d - 1) % d) + 1) % d = m := by
        rw [Nat.mod_add_mod]
        have h1 : m + d - 1 + 1 = m + d := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
      rw [hmod]
    rw [Function.iterate_succ_apply'] at hstep1
    change π⁻¹ (flip (π (flip ((f^[(m + d - 1) % d]) x0)))) = (f^[m]) x0 at hstep1
    rw [← hstep1, perm_apply_inv, flip_flip, perm_inv_apply]
  have hcover : ∀ y : C × Fin 2, ∃ m < d, y = (f^[m]) x0 ∨ y = flip ((f^[m]) x0) := by
    intro y
    have hr := hconn x0 y
    induction hr with
    | refl => exact ⟨0, hd_pos, Or.inl rfl⟩
    | tail _ hstep ih =>
      obtain ⟨m, hm, rfl | rfl⟩ := ih
      · rcases hstep with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact ⟨m, hm, Or.inr rfl⟩
        · exact ⟨(m + d - 1) % d, Nat.mod_lt _ hd_pos, Or.inr (hprev_eq m hm)⟩
      · rcases hstep with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · rw [flip_flip]; exact ⟨m, hm, Or.inl rfl⟩
        · have hnext : π⁻¹ (flip (π (flip ((f^[m]) x0)))) = (f^[(m + 1) % d]) x0 := by
            rw [← hiter_mod (m + 1), Function.iterate_succ_apply']; rfl
          exact ⟨(m + 1) % d, Nat.mod_lt _ hd_pos, Or.inl hnext⟩
  have hdisj : ∀ m n, (f^[m]) x0 ≠ flip ((f^[n]) x0) := by
    intro m n heq
    rw [flip_stepPerm_iter] at heq
    have h1 := congrArg (f^[n]) heq
    rw [← Function.iterate_add_apply, stepPerm_iter_cancel_right] at h1
    exact flip_ne_stepPerm_iter π x0 (n + m) h1
  have hinj_d : ∀ i j : Fin d, (f^[i.val]) x0 = (f^[j.val]) x0 → i = j := by
    intro i j hij
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hij.symm (Ne.symm hne) (by omega)
    have h1 : (f^[i.val]) ((f^[j.val - i.val]) x0) = (f^[i.val]) x0 := by
      rw [← Function.iterate_add_apply, show i.val + (j.val - i.val) = j.val by omega, ← hij]
    exact hd_min (j.val - i.val) (by omega) (by omega) (f.injective.iterate i.val h1)
  let φ : Fin d × Bool → C × Fin 2 := fun p =>
    if p.2 then flip ((f^[p.1.val]) x0) else (f^[p.1.val]) x0
  have hφ_bij : Function.Bijective φ := by
    constructor
    · rintro ⟨i, bi⟩ ⟨j, bj⟩ h
      cases bi <;> cases bj <;> simp only [φ, Bool.false_eq_true, ↓reduceIte] at h
      · exact Prod.ext (hinj_d i j h) rfl
      · exact absurd h (hdisj i.val j.val)
      · exact absurd h.symm (hdisj j.val i.val)
      · have h' := congrArg flip h; rw [flip_flip, flip_flip] at h'
        exact Prod.ext (hinj_d i j h') rfl
    · intro y
      obtain ⟨m, hm, hy | hy⟩ := hcover y
      · exact ⟨(⟨m, hm⟩, false), hy.symm⟩
      · exact ⟨(⟨m, hm⟩, true), hy.symm⟩
  have hd_eq_N : d = N := by
    have hc := Fintype.card_of_bijective hφ_bij
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin] at hc
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    have hi : i.val < d := by omega
    have hj : j.val < d := by omega
    rcases fin2_eq_or_add (((f^[i.val]) x0).2) (((f^[j.val]) x0).2) with h2 | h2
    · have heq : (f^[i.val]) x0 = (f^[j.val]) x0 := Prod.ext hij h2
      have hfin := hinj_d ⟨i.val, hi⟩ ⟨j.val, hj⟩ heq
      exact Fin.ext (Fin.mk.inj hfin)
    · have heq : (f^[i.val]) x0 = flip ((f^[j.val]) x0) := Prod.ext hij h2
      exact absurd heq (hdisj i.val j.val)
  · intro i j hij
    have hi : i.val < d := by omega
    have hj : j.val < d := by omega
    rcases fin2_eq_or_add ((π ((f^[i.val]) x0)).2) ((π ((f^[j.val]) x0)).2) with h2 | h2
    · have heq : (f^[i.val]) x0 = (f^[j.val]) x0 := π.injective (Prod.ext hij h2)
      have hfin := hinj_d ⟨i.val, hi⟩ ⟨j.val, hj⟩ heq
      exact Fin.ext (Fin.mk.inj hfin)
    · have heq : π ((f^[i.val]) x0) = flip (π ((f^[j.val]) x0)) := Prod.ext hij h2
      have h1 : (f^[i.val]) x0 = π⁻¹ (flip (π ((f^[j.val]) x0))) := by
        rw [← heq, perm_inv_apply]
      rw [hprev_eq j.val hj] at h1
      exact absurd h1 (hdisj i.val ((j.val + d - 1) % d))
  · change (f^[N]) x0 = x0; rw [← hd_eq_N]; exact hd_eq

private def mkMatchings {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (px py : Equiv.Perm (Fin a)) (pu pv : Equiv.Perm (Fin b)) :
    Equiv.Perm (Fin a ⊕ Fin b) × Equiv.Perm (Fin a ⊕ Fin b) :=
  let M0 : Equiv.Perm (Fin a ⊕ Fin b) := Equiv.sumCongr (py.symm.trans px) (pv.symm.trans pu)
  let eSeq : Fin (a + b) ≃ (Fin a ⊕ Fin b) :=
    { toFun := fun k =>
        if h : k.val < a then Sum.inl (py ⟨k.val, h⟩) else Sum.inr (pv ⟨k.val - a, by omega⟩)
      invFun := fun c => match c with
        | Sum.inl x => ⟨(py.symm x).val, by omega⟩
        | Sum.inr y => ⟨a + (pv.symm y).val, by omega⟩
      left_inv := fun k => by
        have hk := k.2
        by_cases h : k.val < a
        · simp only [h, ↓reduceDIte, Equiv.symm_apply_apply]
        · simp only [h, ↓reduceDIte, Equiv.symm_apply_apply]
          exact Fin.ext (by dsimp only; omega)
      right_inv := fun c => by
        rcases c with x | y
        · have hx : (py.symm x).val < a := (py.symm x).2
          simp only [hx, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
        · have hy : ¬ (a + (pv.symm y).val < a) := by omega
          simp only [hy, ↓reduceDIte]
          congr 1
          have hsub : a + (pv.symm y).val - a = (pv.symm y).val := by omega
          rw [show (⟨a + (pv.symm y).val - a, _⟩ : Fin b) = pv.symm y from Fin.ext hsub, Equiv.apply_symm_apply] }
  let shiftAB : Equiv.Perm (Fin (a + b)) :=
    { toFun := fun k => ⟨(k.val + 1) % (a + b), Nat.mod_lt _ (by omega)⟩
      invFun := fun k => ⟨(k.val + (a + b) - 1) % (a + b), Nat.mod_lt _ (by omega)⟩
      left_inv := fun k => Fin.ext (by
        dsimp only
        have hk := k.2
        by_cases h : k.val + 1 < a + b
        · rw [Nat.mod_eq_of_lt h, show k.val + 1 + (a + b) - 1 = k.val + (a + b) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        · have hk1 : k.val + 1 = a + b := by omega
          rw [hk1, Nat.mod_self, show 0 + (a + b) - 1 = k.val by omega, Nat.mod_eq_of_lt hk])
      right_inv := fun k => Fin.ext (by
        dsimp only
        have hk := k.2
        by_cases h0 : k.val = 0
        · rw [h0, show 0 + (a + b) - 1 = a + b - 1 by omega,
            show (a + b - 1) % (a + b) = a + b - 1 from Nat.mod_eq_of_lt (by omega),
            show a + b - 1 + 1 = a + b by omega, Nat.mod_self]
        · rw [show k.val + (a + b) - 1 = (k.val - 1) + (a + b) by omega, Nat.add_mod_right,
            show (k.val - 1) % (a + b) = k.val - 1 from Nat.mod_eq_of_lt (by omega),
            show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt hk]) }
  let stepC : Equiv.Perm (Fin a ⊕ Fin b) := eSeq.symm.trans (shiftAB.trans eSeq)
  (M0, stepC.trans M0)

private def mkPiFromMatchings {C : Type*} (M0 M1 : Equiv.Perm C) (sL sR : C → Fin 2) :
    Equiv.Perm (C × Fin 2) :=
  { toFun := fun t =>
      if t.2 = sL t.1 then (M0 t.1, sR (M0 t.1)) else (M1 t.1, sR (M1 t.1) + 1)
    invFun := fun t =>
      if t.2 = sR t.1 then (M0⁻¹ t.1, sL (M0⁻¹ t.1)) else (M1⁻¹ t.1, sL (M1⁻¹ t.1) + 1)
    left_inv := fun ⟨c, s⟩ => by
      by_cases h : s = sL c
      · subst h; simp
      · have hs : s = sL c + 1 := (fin2_eq_or_add s (sL c)).resolve_left h
        subst hs
        simp [fin2_add_ne]
    right_inv := fun ⟨d, s⟩ => by
      by_cases h : s = sR d
      · subst h; simp
      · have hs : s = sR d + 1 := (fin2_eq_or_add s (sR d)).resolve_left h
        subst hs
        simp [fin2_add_ne] }

private lemma stepPerm_mkPiFromMatchings {C : Type*} (M0 M1 : Equiv.Perm C) (sL sR : C → Fin 2) (c : C) :
    stepPerm (mkPiFromMatchings M0 M1 sL sR) (c, sL c) = (M0⁻¹ (M1 c), sL (M0⁻¹ (M1 c))) := by
  change (mkPiFromMatchings M0 M1 sL sR).symm
    (flip (mkPiFromMatchings M0 M1 sL sR (c, sL c + 1))) = _
  simp [mkPiFromMatchings, flip, fin2_add_ne, fin2_add_self]

private lemma mkPi2407_stepC_val {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (px py : Equiv.Perm (Fin a)) (pu pv : Equiv.Perm (Fin b)) :
    let M := mkMatchings ha hb px py pu pv
    let eSeq : Fin (a + b) → Fin a ⊕ Fin b := fun k =>
      if h : k.val < a then Sum.inl (py ⟨k.val, h⟩) else Sum.inr (pv ⟨k.val - a, by omega⟩)
    (∀ k : Fin (a + b), M.1⁻¹ (M.2 (eSeq k)) = eSeq ⟨(k.val + 1) % (a + b), Nat.mod_lt _ (by omega)⟩) ∧
    (∀ k : Fin (a + b), M.1 (eSeq k) =
      if h : k.val < a then Sum.inl (px ⟨k.val, h⟩) else Sum.inr (pu ⟨k.val - a, by omega⟩)) := by
  constructor
  · intro k
    dsimp only [mkMatchings]
    rw [Equiv.trans_apply, perm_inv_apply]
    simp only [Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    by_cases h : k.val < a
    · simp only [h, ↓reduceDIte, Equiv.symm_apply_apply]
    · simp only [h, ↓reduceDIte, Equiv.symm_apply_apply]
      have hklt := k.2
      have hsub : a + (k.val - a) = k.val := by omega
      simp only [hsub]
  · intro k
    dsimp only [mkMatchings]
    by_cases h : k.val < a
    · simp only [h, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inl, Equiv.trans_apply, Equiv.symm_apply_apply]
    · simp only [h, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inr, Equiv.trans_apply, Equiv.symm_apply_apply]

private lemma mkPi2407_props {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (X Y : Fin a → Fin b → Prop)
    (i0 : Fin a) (j0 : Fin b) (hxy : X i0 j0 ∧ Y i0 j0)
    (px py : Equiv.Perm (Fin a)) (pu pv : Equiv.Perm (Fin b))
    (hpx : px ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hpy : py ⟨a - 1, by omega⟩ = i0)
    (hpu : pu ⟨0, by omega⟩ = j0)
    (hpv : pv ⟨b - 1, by omega⟩ = ⟨0, by omega⟩)
    (sL sR : Fin a ⊕ Fin b → Fin 2) :
    let M := mkMatchings ha hb px py pu pv
    let π := mkPiFromMatchings M.1 M.2 sL sR
    (∀ t, allowed2407 X Y t.1 (π t).1) ∧ fullConn π := by
  dsimp only
  set M := mkMatchings ha hb px py pu pv
  set π := mkPiFromMatchings M.1 M.2 sL sR
  have hval := mkPi2407_stepC_val ha hb px py pu pv
  let eSeq : Fin (a + b) → Fin a ⊕ Fin b := fun k =>
    if h : k.val < a then Sum.inl (py ⟨k.val, h⟩) else Sum.inr (pv ⟨k.val - a, by omega⟩)
  have heSeq_surj : ∀ c : Fin a ⊕ Fin b, ∃ k : Fin (a + b), eSeq k = c := by
    rintro (x | y)
    · refine ⟨⟨(py.symm x).val, by omega⟩, ?_⟩
      simp only [eSeq, (py.symm x).2, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
    · have hyv := (pv.symm y).2
      refine ⟨⟨a + (pv.symm y).val, by omega⟩, ?_⟩
      have hnot : ¬ (a + (pv.symm y).val < a) := by omega
      simp only [eSeq, hnot, ↓reduceDIte]
      congr 1
      rw [show (⟨a + (pv.symm y).val - a, by omega⟩ : Fin b) = pv.symm y from Fin.ext (by dsimp only; omega), Equiv.apply_symm_apply]
  have hM2_eSeq : ∀ k : Fin (a + b), M.2 (eSeq k) =
      if h : (k.val + 1) % (a + b) < a then Sum.inl (px ⟨(k.val + 1) % (a + b), h⟩)
      else Sum.inr (pu ⟨(k.val + 1) % (a + b) - a, by have := Nat.mod_lt (k.val + 1) (show 0 < a + b by omega); omega⟩) := by
    intro k
    have h1 := hval.1 k
    have h2 := congrArg M.1 h1
    rw [perm_apply_inv] at h2
    rw [h2, hval.2]
  constructor
  · rintro ⟨c, s⟩
    obtain ⟨k, rfl⟩ := heSeq_surj c
    by_cases hs : s = sL (eSeq k)
    · simp only [π, mkPiFromMatchings, Equiv.coe_fn_mk, hs, ↓reduceIte]
      rw [hval.2 k]
      by_cases hk : k.val < a <;> simp [eSeq, hk, allowed2407]
    · simp only [π, mkPiFromMatchings, Equiv.coe_fn_mk, hs, ↓reduceIte]
      rw [hM2_eSeq k]
      by_cases hk : k.val < a
      · by_cases hk1 : k.val + 1 < a
        · have hmod : (k.val + 1) % (a + b) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hmod_lt : (k.val + 1) % (a + b) < a := by omega
          simp [eSeq, hk, hmod_lt, allowed2407]
        · have hka : k.val = a - 1 := by omega
          have hmod : (k.val + 1) % (a + b) = a := by rw [show k.val + 1 = a by omega]; exact Nat.mod_eq_of_lt (by omega)
          have hnot : ¬ ((k.val + 1) % (a + b) < a) := by omega
          simp only [eSeq, hk, hnot, ↓reduceDIte, allowed2407, Sum.elim_inl, Sum.elim_inr]
          rw [show (⟨k.val, hk⟩ : Fin a) = ⟨a - 1, by omega⟩ from Fin.ext hka, hpy]
          rw [show (⟨(k.val + 1) % (a + b) - a, by have := Nat.mod_lt (k.val + 1) (show 0 < a + b by omega); omega⟩ : Fin b) = ⟨0, by omega⟩ from Fin.ext (by dsimp only; omega), hpu]
          exact hxy
      · by_cases hk1 : k.val + 1 < a + b
        · have hmod : (k.val + 1) % (a + b) = k.val + 1 := Nat.mod_eq_of_lt hk1
          have hnot : ¬ ((k.val + 1) % (a + b) < a) := by omega
          simp [eSeq, hk, hnot, allowed2407]
        · have hklt := k.2
          have hkb : k.val + 1 = a + b := by omega
          have hmod : (k.val + 1) % (a + b) = 0 := by rw [hkb, Nat.mod_self]
          have hlt0 : (k.val + 1) % (a + b) < a := by omega
          simp only [eSeq, hk, hlt0, ↓reduceDIte, allowed2407, Sum.elim_inr, Sum.elim_inl]
          rw [show (⟨k.val - a, by omega⟩ : Fin b) = ⟨b - 1, by omega⟩ from Fin.ext (by dsimp only; omega), hpv]
          rw [show (⟨(k.val + 1) % (a + b), hlt0⟩ : Fin a) = ⟨0, by omega⟩ from Fin.ext hmod, hpx]
          exact ⟨rfl, rfl⟩
  · -- fullConn π: every (eSeq k, sL (eSeq k)) is reached from (eSeq 0, sL (eSeq 0))
    have hiter : ∀ m (hm : m < a + b),
        ((stepPerm π)^[m]) (eSeq ⟨0, by omega⟩, sL (eSeq ⟨0, by omega⟩)) =
        (eSeq ⟨m, hm⟩, sL (eSeq ⟨m, hm⟩)) := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        rw [Function.iterate_succ_apply', ih (by omega), stepPerm_mkPiFromMatchings, hval.1]
        have hfin : (⟨(m + 1) % (a + b), Nat.mod_lt _ (by omega)⟩ : Fin (a + b)) = ⟨m + 1, hm⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hm)
        rw [hfin]
    have hbase : ∀ t : (Fin a ⊕ Fin b) × Fin 2,
        Relation.ReflTransGen (redEdge π (fun _ => true) (fun _ => true))
          (eSeq ⟨0, by omega⟩, sL (eSeq ⟨0, by omega⟩)) t := by
      rintro ⟨c, s⟩
      obtain ⟨k, rfl⟩ := heSeq_surj c
      have h1 : Relation.ReflTransGen (redEdge π (fun _ => true) (fun _ => true))
          (eSeq ⟨0, by omega⟩, sL (eSeq ⟨0, by omega⟩)) (eSeq k, sL (eSeq k)) := by
        rw [← hiter k.val k.2]
        exact redEdge_full_step_iter π k.val _
      rcases fin2_eq_or_add s (sL (eSeq k)) with rfl | rfl
      · exact h1
      · exact Relation.ReflTransGen.tail h1 (Or.inl ⟨rfl, rfl⟩)
    intro t u
    exact Relation.ReflTransGen.trans (rtg_symm (fun _ _ h => redEdge_symm π _ _ h) (hbase t)) (hbase u)

private lemma mkPi2407_inj {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {i1 i2 : Fin a} {j1 j2 : Fin b}
    {px1 py1 px2 py2 : Equiv.Perm (Fin a)} {pu1 pv1 pu2 pv2 : Equiv.Perm (Fin b)}
    (hpx1 : px1 ⟨0, by omega⟩ = ⟨0, by omega⟩) (hpx2 : px2 ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hpy1 : py1 ⟨a - 1, by omega⟩ = i1) (hpy2 : py2 ⟨a - 1, by omega⟩ = i2)
    (hpu1 : pu1 ⟨0, by omega⟩ = j1) (hpu2 : pu2 ⟨0, by omega⟩ = j2)
    (hpv1 : pv1 ⟨b - 1, by omega⟩ = ⟨0, by omega⟩) (hpv2 : pv2 ⟨b - 1, by omega⟩ = ⟨0, by omega⟩)
    {sL1 sR1 sL2 sR2 : Fin a ⊕ Fin b → Fin 2}
    (heq : mkPiFromMatchings (mkMatchings ha hb px1 py1 pu1 pv1).1 (mkMatchings ha hb px1 py1 pu1 pv1).2 sL1 sR1 =
           mkPiFromMatchings (mkMatchings ha hb px2 py2 pu2 pv2).1 (mkMatchings ha hb px2 py2 pu2 pv2).2 sL2 sR2) :
    i1 = i2 ∧ j1 = j2 ∧ px1 = px2 ∧ py1 = py2 ∧ pu1 = pu2 ∧ pv1 = pv2 ∧ sL1 = sL2 ∧ sR1 = sR2 := by
  set M1 := mkMatchings ha hb px1 py1 pu1 pv1
  set M2 := mkMatchings ha hb px2 py2 pu2 pv2
  set π1 := mkPiFromMatchings M1.1 M1.2 sL1 sR1
  set π2 := mkPiFromMatchings M2.1 M2.2 sL2 sR2
  let eSeq1 : Fin (a + b) → Fin a ⊕ Fin b := fun k =>
    if h : k.val < a then Sum.inl (py1 ⟨k.val, h⟩) else Sum.inr (pv1 ⟨k.val - a, by omega⟩)
  let eSeq2 : Fin (a + b) → Fin a ⊕ Fin b := fun k =>
    if h : k.val < a then Sum.inl (py2 ⟨k.val, h⟩) else Sum.inr (pv2 ⟨k.val - a, by omega⟩)
  have hval1 := mkPi2407_stepC_val ha hb px1 py1 pu1 pv1
  have hval2 := mkPi2407_stepC_val ha hb px2 py2 pu2 pv2
  let zA0 : Fin a := ⟨0, by omega⟩
  let zB0 : Fin b := ⟨0, by omega⟩
  have hM2_last : ∀ (px py : Equiv.Perm (Fin a)) (pu pv : Equiv.Perm (Fin b)),
      px zA0 = zA0 → pv ⟨b - 1, by omega⟩ = zB0 →
      (mkMatchings ha hb px py pu pv).2 (Sum.inr zB0) = Sum.inl zA0 := by
    intro px py pu pv hpx hpv
    have h1 := (mkPi2407_stepC_val ha hb px py pu pv).1 ⟨a + b - 1, by omega⟩
    have h2 := (mkPi2407_stepC_val ha hb px py pu pv).2 ⟨0, by omega⟩
    have h3 := congrArg (mkMatchings ha hb px py pu pv).1 h1
    rw [perm_apply_inv] at h3
    have hnot : ¬ (a + b - 1 < a) := by omega
    simp only [hnot, ↓reduceDIte] at h3
    rw [show (⟨a + b - 1 - a, by omega⟩ : Fin b) = ⟨b - 1, by omega⟩ from Fin.ext (by dsimp only; omega), hpv] at h3
    have hmod0 : (a + b - 1 + 1) % (a + b) = 0 := by
      rw [show a + b - 1 + 1 = a + b by omega, Nat.mod_self]
    have harg : (if h : (a + b - 1 + 1) % (a + b) < a then Sum.inl (py ⟨(a + b - 1 + 1) % (a + b), h⟩)
        else Sum.inr (pv ⟨(a + b - 1 + 1) % (a + b) - a, by have := Nat.mod_lt (a + b - 1 + 1) (show 0 < a + b by omega); omega⟩)) = Sum.inl (py zA0) := by
      simp only [hmod0, show (0 : Nat) < a by omega, ↓reduceDIte]; rfl
    rw [harg] at h3
    rw [h3]
    have h0 : (0 : Nat) < a := by omega
    simp only [h0, ↓reduceDIte] at h2
    change (mkMatchings ha hb px py pu pv).1 (Sum.inl (py zA0)) = Sum.inl (px zA0) at h2
    rw [hpx] at h2
    exact h2
  have ht0_eq : ((Sum.inr zB0 : Fin a ⊕ Fin b), sL1 (Sum.inr zB0) + 1) =
      ((Sum.inr zB0 : Fin a ⊕ Fin b), sL2 (Sum.inr zB0) + 1) := by
    have hM0_inr : ∀ (px py : Equiv.Perm (Fin a)) (pu pv : Equiv.Perm (Fin b)) (y : Fin b),
        ((mkMatchings ha hb px py pu pv).1 (Sum.inr y)).isRight := by
      intro px py pu pv y; simp [mkMatchings]
    have hcross1 : (π1 (Sum.inr zB0, sL1 (Sum.inr zB0) + 1)).1 = Sum.inl zA0 := by
      simp only [π1, mkPiFromMatchings, Equiv.coe_fn_mk, fin2_add_ne, ↓reduceIte]
      exact hM2_last px1 py1 pu1 pv1 hpx1 hpv1
    have hcross2 : (π2 (Sum.inr zB0, sL1 (Sum.inr zB0) + 1)).1 = Sum.inl zA0 := by
      rw [← heq]; exact hcross1
    by_cases h : sL1 (Sum.inr zB0) + 1 = sL2 (Sum.inr zB0)
    · simp only [π2, mkPiFromMatchings, Equiv.coe_fn_mk, h, ↓reduceIte] at hcross2
      have hr := hM0_inr px2 py2 pu2 pv2 zB0
      rw [hcross2] at hr; simp at hr
    · have h2 := (fin2_eq_or_add (sL1 (Sum.inr zB0) + 1) (sL2 (Sum.inr zB0))).resolve_left h
      exact Prod.ext rfl h2
  have hx0_eq : (eSeq1 ⟨0, by omega⟩, sL1 (eSeq1 ⟨0, by omega⟩)) =
      (eSeq2 ⟨0, by omega⟩, sL2 (eSeq2 ⟨0, by omega⟩)) := by
    have hbase1 : ∀ (px py : Equiv.Perm (Fin a)) (pu pv : Equiv.Perm (Fin b)) (sL sR : Fin a ⊕ Fin b → Fin 2),
        px zA0 = zA0 → pv ⟨b - 1, by omega⟩ = zB0 →
        let M := mkMatchings ha hb px py pu pv
        let π := mkPiFromMatchings M.1 M.2 sL sR
        π⁻¹ (flip (π (Sum.inr zB0, sL (Sum.inr zB0) + 1))) =
          (Sum.inl (py zA0), sL (Sum.inl (py zA0))) := by
      intro px py pu pv sL sR hpx hpv
      dsimp only
      set M := mkMatchings ha hb px py pu pv
      have hM2_0 : M.2 (Sum.inr zB0) = Sum.inl zA0 := hM2_last px py pu pv hpx hpv
      have hM0_inv : M.1⁻¹ (Sum.inl zA0) = Sum.inl (py zA0) := by
        apply M.1.injective
        rw [perm_apply_inv]
        have h2 := (mkPi2407_stepC_val ha hb px py pu pv).2 ⟨0, by omega⟩
        have h0 : (0 : Nat) < a := by omega
        simp only [h0, ↓reduceDIte] at h2
        change M.1 (Sum.inl (py zA0)) = Sum.inl (px zA0) at h2
        rw [hpx] at h2
        exact h2.symm
      change (mkPiFromMatchings M.1 M.2 sL sR).symm
        (flip (mkPiFromMatchings M.1 M.2 sL sR (Sum.inr zB0, sL (Sum.inr zB0) + 1))) = _
      simp only [mkPiFromMatchings, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, fin2_add_ne, ↓reduceIte,
        hM2_0, flip, fin2_add_self, hM0_inv]
    have h0 : (0 : Nat) < a := by omega
    simp only [eSeq1, eSeq2, h0, ↓reduceDIte]
    rw [← hbase1 px1 py1 pu1 pv1 sL1 sR1 hpx1 hpv1, ← hbase1 px2 py2 pu2 pv2 sL2 sR2 hpx2 hpv2]
    change π1⁻¹ (flip (π1 (Sum.inr zB0, sL1 (Sum.inr zB0) + 1))) =
      π2⁻¹ (flip (π2 (Sum.inr zB0, sL2 (Sum.inr zB0) + 1)))
    rw [heq, ht0_eq]
  have hwalk_eq : ∀ m (hm : m < a + b),
      (eSeq1 ⟨m, hm⟩, sL1 (eSeq1 ⟨m, hm⟩)) = (eSeq2 ⟨m, hm⟩, sL2 (eSeq2 ⟨m, hm⟩)) := by
    intro m
    induction m with
    | zero => intro _; exact hx0_eq
    | succ m ih =>
      intro hm
      have hstep_eq : stepPerm π1 = stepPerm π2 := by rw [heq]
      have h1 := stepPerm_mkPiFromMatchings M1.1 M1.2 sL1 sR1 (eSeq1 ⟨m, by omega⟩)
      have h2 := stepPerm_mkPiFromMatchings M2.1 M2.2 sL2 sR2 (eSeq2 ⟨m, by omega⟩)
      rw [hval1.1] at h1
      rw [hval2.1] at h2
      have hmod : (m + 1) % (a + b) = m + 1 := Nat.mod_eq_of_lt hm
      have hfin : (⟨(m + 1) % (a + b), Nat.mod_lt _ (by omega)⟩ : Fin (a + b)) = ⟨m + 1, hm⟩ := Fin.ext hmod
      rw [hfin] at h1 h2
      rw [← h1, ← h2, hstep_eq, ih (by omega)]
  have hpy_eq : py1 = py2 := by
    apply Equiv.ext; intro r
    have h := congrArg Prod.fst (hwalk_eq r.val (by omega))
    simp only [eSeq1, eSeq2, r.2, ↓reduceDIte, Sum.inl.injEq] at h
    exact h
  have hpv_eq : pv1 = pv2 := by
    apply Equiv.ext; intro r
    have h := congrArg Prod.fst (hwalk_eq (a + r.val) (by omega))
    have hnot : ¬ (a + r.val < a) := by omega
    simp only [eSeq1, eSeq2, hnot, ↓reduceDIte, Sum.inr.injEq] at h
    have hsub : (⟨a + r.val - a, by have := r.2; omega⟩ : Fin b) = r := Fin.ext (by dsimp only; omega)
    rwa [hsub] at h
  have hsL_eq : sL1 = sL2 := by
    funext c
    rcases c with x | y
    · have h := hwalk_eq (py1.symm x).val (by have := (py1.symm x).2; omega)
      simp only [eSeq1, eSeq2, (py1.symm x).2, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply] at h
      rw [← hpy_eq, Equiv.apply_symm_apply] at h
      exact congrArg Prod.snd h
    · have hyv := (pv1.symm y).2
      have h := hwalk_eq (a + (pv1.symm y).val) (by omega)
      have hnot : ¬ (a + (pv1.symm y).val < a) := by omega
      simp only [eSeq1, eSeq2, hnot, ↓reduceDIte] at h
      have hsub : (⟨a + (pv1.symm y).val - a, by omega⟩ : Fin b) = pv1.symm y := Fin.ext (by dsimp only; omega)
      rw [hsub, Equiv.apply_symm_apply, ← hpv_eq, Equiv.apply_symm_apply] at h
      exact congrArg Prod.snd h
  have hpi_walk : ∀ m (hm : m < a + b),
      (M1.1 (eSeq1 ⟨m, hm⟩), sR1 (M1.1 (eSeq1 ⟨m, hm⟩))) =
      (M2.1 (eSeq2 ⟨m, hm⟩), sR2 (M2.1 (eSeq2 ⟨m, hm⟩))) := by
    intro m hm
    have h1 : π1 (eSeq1 ⟨m, hm⟩, sL1 (eSeq1 ⟨m, hm⟩)) = (M1.1 (eSeq1 ⟨m, hm⟩), sR1 (M1.1 (eSeq1 ⟨m, hm⟩))) := by
      simp [π1, mkPiFromMatchings]
    have h2 : π2 (eSeq2 ⟨m, hm⟩, sL2 (eSeq2 ⟨m, hm⟩)) = (M2.1 (eSeq2 ⟨m, hm⟩), sR2 (M2.1 (eSeq2 ⟨m, hm⟩))) := by
      simp [π2, mkPiFromMatchings]
    rw [← h1, ← h2, heq, hwalk_eq m hm]
  have hpx_eq : px1 = px2 := by
    apply Equiv.ext; intro r
    have h := congrArg Prod.fst (hpi_walk r.val (by omega))
    rw [hval1.2, hval2.2] at h
    simp only [r.2, ↓reduceDIte, Sum.inl.injEq] at h
    exact h
  have hpu_eq : pu1 = pu2 := by
    apply Equiv.ext; intro r
    have h := congrArg Prod.fst (hpi_walk (a + r.val) (by omega))
    rw [hval1.2, hval2.2] at h
    have hnot : ¬ (a + r.val < a) := by omega
    simp only [hnot, ↓reduceDIte, Sum.inr.injEq] at h
    have hsub : (⟨a + r.val - a, by have := r.2; omega⟩ : Fin b) = r := Fin.ext (by dsimp only; omega)
    rwa [hsub] at h
  have hsR_eq : sR1 = sR2 := by
    funext c
    rcases c with x | y
    · have h := hpi_walk (px1.symm x).val (by omega)
      rw [hval1.2, hval2.2] at h
      simp only [(px1.symm x).2, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply] at h
      rw [← hpx_eq, Equiv.apply_symm_apply] at h
      exact congrArg Prod.snd h
    · have hyv := (pu1.symm y).2
      have h := hpi_walk (a + (pu1.symm y).val) (by omega)
      rw [hval1.2, hval2.2] at h
      have hnot : ¬ (a + (pu1.symm y).val < a) := by omega
      simp only [hnot, ↓reduceDIte] at h
      have hsub : (⟨a + (pu1.symm y).val - a, by omega⟩ : Fin b) = pu1.symm y := Fin.ext (by dsimp only; omega)
      rw [hsub, Equiv.apply_symm_apply, ← hpu_eq, Equiv.apply_symm_apply] at h
      exact congrArg Prod.snd h
  have hi_eq : i1 = i2 := by rw [← hpy1, ← hpy2, hpy_eq]
  have hj_eq : j1 = j2 := by rw [← hpu1, ← hpu2, hpu_eq]
  exact ⟨hi_eq, hj_eq, hpx_eq, hpy_eq, hpu_eq, hpv_eq, hsL_eq, hsR_eq⟩

private lemma exists_mkPi2407 {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (X Y : Fin a → Fin b → Prop)
    (π : Equiv.Perm ((Fin a ⊕ Fin b) × Fin 2))
    (hall : ∀ t, allowed2407 X Y t.1 (π t).1) (hconn : fullConn π) :
    ∃ (i0 : Fin a) (j0 : Fin b) (_ : X i0 j0 ∧ Y i0 j0)
      (px py : Equiv.Perm (Fin a)) (pu pv : Equiv.Perm (Fin b))
      (_ : px ⟨0, by omega⟩ = ⟨0, by omega⟩)
      (_ : py ⟨a - 1, by omega⟩ = i0)
      (_ : pu ⟨0, by omega⟩ = j0)
      (_ : pv ⟨b - 1, by omega⟩ = ⟨0, by omega⟩)
      (sL sR : Fin a ⊕ Fin b → Fin 2),
      π = mkPiFromMatchings (mkMatchings ha hb px py pu pv).1 (mkMatchings ha hb px py pu pv).2 sL sR := by
  -- Step 1: find crossing edge t0 with t0.1 = inr _ and (π t0).1 = inl _
  have hcross_ex : ∃ t0 : (Fin a ⊕ Fin b) × Fin 2, t0.1.isRight ∧ (π t0).1.isLeft := by
    by_contra hno
    push_neg at hno
    have hpres : ∀ t : (Fin a ⊕ Fin b) × Fin 2, t.1.isRight → (π t).1.isRight := by
      intro t ht
      have hnl := hno t ht
      cases hpt : (π t).1 <;> simp_all
    let S_R := Finset.univ.filter (fun t : (Fin a ⊕ Fin b) × Fin 2 => t.1.isRight)
    have hsub : S_R.image π ⊆ S_R := by
      intro u hu
      simp only [Finset.mem_image, S_R, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      obtain ⟨t, ht, rfl⟩ := hu
      exact hpres t ht
    have heq_img : S_R.image π = S_R :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ π.injective])
    have hinv_R : ∀ u : (Fin a ⊕ Fin b) × Fin 2, u.1.isRight → (π⁻¹ u).1.isRight := by
      intro u hu
      have hmem : u ∈ S_R.image π := by rw [heq_img]; simp [S_R, hu]
      simp only [Finset.mem_image, S_R, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      obtain ⟨t, ht, rfl⟩ := hmem
      simpa using ht
    have hstep_R : ∀ u v : (Fin a ⊕ Fin b) × Fin 2,
        redEdge π (fun _ => true) (fun _ => true) u v → (u.1.isRight → v.1.isRight) := by
      intro u v huv hu
      rcases huv with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hu
      · exact hinv_R (flip (π u)) (hpres u hu)
    have hrtg_R : ∀ u v, Relation.ReflTransGen (redEdge π (fun _ => true) (fun _ => true)) u v →
        (u.1.isRight → v.1.isRight) := by
      intro u v h; induction h with
      | refl => exact id
      | tail _ hs ih => exact fun hu => hstep_R _ _ hs (ih hu)
    have hbad := hrtg_R (Sum.inr ⟨0, by omega⟩, 0) (Sum.inl ⟨0, by omega⟩, 0) (hconn _ _) rfl
    simp at hbad
  obtain ⟨t0, ht0R, ht0L⟩ := hcross_ex
  have ht0_vals : t0.1 = Sum.inr ⟨0, by omega⟩ ∧ (π t0).1 = Sum.inl ⟨0, by omega⟩ := by
    have ha0 := hall t0
    cases h1 : t0.1 with
    | inl _ => rw [h1] at ht0R; simp at ht0R
    | inr j =>
      cases h2 : (π t0).1 with
      | inr _ => rw [h2] at ht0L; simp at ht0L
      | inl i =>
        rw [h1, h2] at ha0
        simp only [allowed2407, Sum.elim_inr, Sum.elim_inl] at ha0
        exact ⟨by congr 1; exact Fin.ext ha0.1, by congr 1; exact Fin.ext ha0.2⟩
  -- Step 2: orbit decomposition starting at x0 = π⁻¹ (flip (π t0))
  let x0 : (Fin a ⊕ Fin b) × Fin 2 := π⁻¹ (flip (π t0))
  have hcardC : Fintype.card (Fin a ⊕ Fin b) = a + b := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have horb := orbit_decomposition π hconn x0
  dsimp only at horb
  let N := Fintype.card (Fin a ⊕ Fin b)
  let seqT : Fin (a + b) → (Fin a ⊕ Fin b) × Fin 2 := fun k => ((stepPerm π)^[k.val]) x0
  let fC : Fin (a + b) → Fin a ⊕ Fin b := fun k => (seqT k).1
  let gC : Fin (a + b) → Fin a ⊕ Fin b := fun k => (π (seqT k)).1
  have hfC_inj : Function.Injective fC := by
    intro i j hij
    have h := horb.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
    exact Fin.ext (Fin.mk.inj h)
  have hgC_inj : Function.Injective gC := by
    intro i j hij
    have h := horb.2.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
    exact Fin.ext (Fin.mk.inj h)
  have hfC_bij : Function.Bijective fC :=
    (Fintype.bijective_iff_injective_and_card fC).mpr ⟨hfC_inj, by rw [Fintype.card_fin, hcardC]⟩
  have hgC_bij : Function.Bijective gC :=
    (Fintype.bijective_iff_injective_and_card gC).mpr ⟨hgC_inj, by rw [Fintype.card_fin, hcardC]⟩
  have hperiod : ((stepPerm π)^[a + b]) x0 = x0 := by rw [← hcardC]; exact horb.2.2
  have hg0 : gC ⟨0, by omega⟩ = Sum.inl ⟨0, by omega⟩ := by
    dsimp only [gC, seqT, x0]
    rw [Function.iterate_zero_apply, perm_apply_inv, flip_fst]
    exact ht0_vals.2
  have hflip_last : flip (seqT ⟨a + b - 1, by omega⟩) = t0 := by
    have h1 : stepPerm π (seqT ⟨a + b - 1, by omega⟩) = x0 := by
      dsimp only [seqT]
      rw [← Function.iterate_succ_apply' (stepPerm π), Nat.succ_eq_add_one, show a + b - 1 + 1 = a + b by omega, hperiod]
    change π⁻¹ (flip (π (flip (seqT ⟨a + b - 1, by omega⟩)))) = π⁻¹ (flip (π t0)) at h1
    have h2 := congrArg π h1
    rw [perm_apply_inv, perm_apply_inv] at h2
    have h3 := congrArg flip h2
    rw [flip_flip, flip_flip] at h3
    exact π.injective h3
  have hf_last : fC ⟨a + b - 1, by omega⟩ = Sum.inr ⟨0, by omega⟩ := by
    dsimp only [fC]
    rw [← flip_fst (seqT ⟨a + b - 1, by omega⟩), hflip_last]
    exact ht0_vals.1
  have hpi_flip_seq : ∀ k : Fin (a + b),
      π (flip (seqT k)) = flip (π (seqT ⟨(k.val + 1) % (a + b), Nat.mod_lt _ (by omega)⟩)) := by
    intro k
    have hstep1 : stepPerm π (seqT k) = seqT ⟨(k.val + 1) % (a + b), Nat.mod_lt _ (by omega)⟩ := by
      dsimp only [seqT]
      rw [← Function.iterate_succ_apply' (stepPerm π)]
      by_cases h : k.val + 1 < a + b
      · rw [Nat.mod_eq_of_lt h]
      · have hk1 : k.val + 1 = a + b := by omega
        rw [Nat.succ_eq_add_one, hk1, Nat.mod_self, Function.iterate_zero_apply, hperiod]
    have h2 := congrArg π hstep1
    dsimp only [stepPerm, Equiv.coe_fn_mk] at h2
    rw [perm_apply_inv] at h2
    have h3 := congrArg flip h2
    rwa [flip_flip] at h3
  -- Step 3: A_g ⊆ A_f, |A_g| = |A_f| = a, downward closed => A_f = A_g = {k | k.val < a}
  let Af := Finset.univ.filter (fun k : Fin (a + b) => (fC k).isLeft)
  let Ag := Finset.univ.filter (fun k : Fin (a + b) => (gC k).isLeft)
  have hAg_sub_Af : Ag ⊆ Af := by
    intro k hk
    simp only [Ag, Af, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    by_contra hnot
    have ha_k := hall (seqT k)
    cases hf : fC k with
    | inl _ => rw [hf] at hnot; simp at hnot
    | inr j =>
      cases hg : gC k with
      | inr _ => rw [hg] at hk; simp at hk
      | inl i =>
        change allowed2407 X Y (fC k) (gC k) at ha_k
        rw [hf, hg] at ha_k
        simp only [allowed2407, Sum.elim_inr, Sum.elim_inl] at ha_k
        have hfk : fC k = Sum.inr ⟨0, by omega⟩ := by rw [hf]; congr 1; exact Fin.ext ha_k.1
        have hgk : gC k = Sum.inl ⟨0, by omega⟩ := by rw [hg]; congr 1; exact Fin.ext ha_k.2
        have hk_last : k = ⟨a + b - 1, by omega⟩ := hfC_inj (hfk.trans hf_last.symm)
        have hk_zero : k = ⟨0, by omega⟩ := hgC_inj (hgk.trans hg0.symm)
        have : a + b - 1 = 0 := congrArg Fin.val (hk_last.symm.trans hk_zero)
        omega
  have hcard_Af : Af.card = a := by
    let eF := Equiv.ofBijective fC hfC_bij
    have himg : Af.image eF = Finset.univ.image (Sum.inl : Fin a → Fin a ⊕ Fin b) := by
      ext c; simp only [Finset.mem_image, Af, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩
        cases h : eF k with
        | inl x => exact ⟨x, rfl⟩
        | inr y => change (fC k).isLeft at hk; change fC k = Sum.inr y at h; rw [h] at hk; simp at hk
      · rintro ⟨x, rfl⟩
        refine ⟨eF.symm (Sum.inl x), ?_, eF.apply_symm_apply _⟩
        change (eF (eF.symm (Sum.inl x))).isLeft
        rw [eF.apply_symm_apply]; rfl
    rw [← Finset.card_image_of_injective _ eF.injective, himg,
        Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hcard_Ag : Ag.card = a := by
    let eG := Equiv.ofBijective gC hgC_bij
    have himg : Ag.image eG = Finset.univ.image (Sum.inl : Fin a → Fin a ⊕ Fin b) := by
      ext c; simp only [Finset.mem_image, Ag, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩
        cases h : eG k with
        | inl x => exact ⟨x, rfl⟩
        | inr y => change (gC k).isLeft at hk; change gC k = Sum.inr y at h; rw [h] at hk; simp at hk
      · rintro ⟨x, rfl⟩
        refine ⟨eG.symm (Sum.inl x), ?_, eG.apply_symm_apply _⟩
        change (eG (eG.symm (Sum.inl x))).isLeft
        rw [eG.apply_symm_apply]; rfl
    rw [← Finset.card_image_of_injective _ eG.injective, himg,
        Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hAg_eq_Af : Ag = Af :=
    Finset.eq_of_subset_of_card_le hAg_sub_Af (by rw [hcard_Af, hcard_Ag])
  have hdown : ∀ (k : Fin (a + b)) (hk1 : k.val + 1 < a + b),
      (⟨k.val + 1, hk1⟩ : Fin (a + b)) ∈ Af → k ∈ Af := by
    intro k hk1 hmem
    rw [← hAg_eq_Af] at hmem
    simp only [Ag, Af, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
    by_contra hnot
    have ha_k := hall (flip (seqT k))
    rw [flip_fst, hpi_flip_seq k, flip_fst] at ha_k
    have hmod : (⟨(k.val + 1) % (a + b), Nat.mod_lt _ (by omega)⟩ : Fin (a + b)) = ⟨k.val + 1, hk1⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hk1)
    rw [hmod] at ha_k
    cases hf : fC k with
    | inl _ => rw [hf] at hnot; simp at hnot
    | inr j =>
      cases hg : gC ⟨k.val + 1, hk1⟩ with
      | inr _ => rw [hg] at hmem; simp at hmem
      | inl i =>
        change allowed2407 X Y (fC k) (gC ⟨k.val + 1, hk1⟩) at ha_k
        rw [hf, hg] at ha_k
        simp only [allowed2407, Sum.elim_inr, Sum.elim_inl] at ha_k
        have hfk : fC k = Sum.inr ⟨0, by omega⟩ := by rw [hf]; congr 1; exact Fin.ext ha_k.1
        have hk_last : k = ⟨a + b - 1, by omega⟩ := hfC_inj (hfk.trans hf_last.symm)
        have hv : k.val = a + b - 1 := congrArg Fin.val hk_last
        omega
  have hdown_le : ∀ (m r : Nat) (hm : m < a + b) (_ : r ≤ m), (⟨m, hm⟩ : Fin (a + b)) ∈ Af →
      (⟨r, by omega⟩ : Fin (a + b)) ∈ Af := by
    intro m r hm hle
    induction hdiff : m - r generalizing m r with
    | zero =>
      intro hmem
      have : r = m := by omega
      subst this; exact hmem
    | succ d ih =>
      intro hmem
      have hrm : r < m := by omega
      have hprev : (⟨m - 1, by omega⟩ : Fin (a + b)) ∈ Af := by
        apply hdown ⟨m - 1, by omega⟩ (by dsimp only; omega)
        have : (⟨m - 1 + 1, by omega⟩ : Fin (a + b)) = ⟨m, hm⟩ := Fin.ext (by dsimp only; omega)
        rwa [this]
      exact ih (m - 1) r (by omega) (by omega) (by omega) hprev
  have hAf_eq : Af = Finset.univ.filter (fun k : Fin (a + b) => k.val < a) := by
    have hsub : Af ⊆ Finset.univ.filter (fun k : Fin (a + b) => k.val < a) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hge
      have hsub_le : (Finset.univ.filter (fun r : Fin (a + b) => r.val ≤ k.val)) ⊆ Af := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact hdown_le k.val r.val k.2 hr hk
      have hcard_le := Finset.card_le_card hsub_le
      have hcard_init : (Finset.univ.filter (fun r : Fin (a + b) => r.val ≤ k.val)).card = k.val + 1 := by
        have hklt := k.2
        let g : Fin (k.val + 1) → Fin (a + b) := fun r => ⟨r.val, by have := r.2; omega⟩
        have hg_inj : Function.Injective g := fun x y h => Fin.ext (by have := congrArg Fin.val h; exact this)
        have hg_img : Finset.univ.image g = Finset.univ.filter (fun r : Fin (a + b) => r.val ≤ k.val) := by
          ext r; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨x, rfl⟩; dsimp only [g]; have := x.2; omega
          · intro hr; exact ⟨⟨r.val, by omega⟩, Fin.ext rfl⟩
        rw [← hg_img, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
      rw [hcard_init, hcard_Af] at hcard_le
      omega
    have hcard_rhs : (Finset.univ.filter (fun k : Fin (a + b) => k.val < a)).card = a := by
      let g : Fin a → Fin (a + b) := fun r => ⟨r.val, by have := r.2; omega⟩
      have hg_inj : Function.Injective g := fun x y h => Fin.ext (by have := congrArg Fin.val h; exact this)
      have hg_img : Finset.univ.image g = Finset.univ.filter (fun k : Fin (a + b) => k.val < a) := by
        ext r; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, rfl⟩; exact x.2
        · intro hr; exact ⟨⟨r.val, hr⟩, Fin.ext rfl⟩
      rw [← hg_img, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_Af, hcard_rhs])
  have hf_isL : ∀ k : Fin (a + b), (fC k).isLeft ↔ k.val < a := by
    intro k
    have h := Finset.ext_iff.mp hAf_eq k
    simpa [Af] using h
  have hg_isL : ∀ k : Fin (a + b), (gC k).isLeft ↔ k.val < a := by
    intro k
    have h := Finset.ext_iff.mp (hAg_eq_Af.trans hAf_eq) k
    simpa [Ag] using h
  -- Step 4: extract px, py, pu, pv, i0, j0, sL, sR
  have hpy_ex : ∀ r : Fin a, ∃ x : Fin a, fC ⟨r.val, by omega⟩ = Sum.inl x := by
    intro r
    have h := (hf_isL ⟨r.val, by omega⟩).mpr r.2
    cases hf : fC ⟨r.val, by omega⟩ with
    | inl x => exact ⟨x, rfl⟩
    | inr _ => rw [hf] at h; simp at h
  have hpx_ex : ∀ r : Fin a, ∃ x : Fin a, gC ⟨r.val, by omega⟩ = Sum.inl x := by
    intro r
    have h := (hg_isL ⟨r.val, by omega⟩).mpr r.2
    cases hg : gC ⟨r.val, by omega⟩ with
    | inl x => exact ⟨x, rfl⟩
    | inr _ => rw [hg] at h; simp at h
  have hpv_ex : ∀ r : Fin b, ∃ y : Fin b, fC ⟨a + r.val, by omega⟩ = Sum.inr y := by
    intro r
    have h : ¬ (fC ⟨a + r.val, by omega⟩).isLeft := by
      rw [hf_isL]; dsimp only; omega
    cases hf : fC ⟨a + r.val, by omega⟩ with
    | inr y => exact ⟨y, rfl⟩
    | inl _ => rw [hf] at h; simp at h
  have hpu_ex : ∀ r : Fin b, ∃ y : Fin b, gC ⟨a + r.val, by omega⟩ = Sum.inr y := by
    intro r
    have h : ¬ (gC ⟨a + r.val, by omega⟩).isLeft := by
      rw [hg_isL]; dsimp only; omega
    cases hg : gC ⟨a + r.val, by omega⟩ with
    | inr y => exact ⟨y, rfl⟩
    | inl _ => rw [hg] at h; simp at h
  choose pyF hpyF using hpy_ex
  choose pxF hpxF using hpx_ex
  choose pvF hpvF using hpv_ex
  choose puF hpuF using hpu_ex
  have hpy_inj : Function.Injective pyF := fun r1 r2 h => by
    have h1 := hfC_inj ((hpyF r1).trans ((congrArg Sum.inl h).trans (hpyF r2).symm))
    exact Fin.ext (Fin.mk.inj h1)
  have hpx_inj : Function.Injective pxF := fun r1 r2 h => by
    have h1 := hgC_inj ((hpxF r1).trans ((congrArg Sum.inl h).trans (hpxF r2).symm))
    exact Fin.ext (Fin.mk.inj h1)
  have hpv_inj : Function.Injective pvF := fun r1 r2 h => by
    have h1 := hfC_inj ((hpvF r1).trans ((congrArg Sum.inr h).trans (hpvF r2).symm))
    exact Fin.ext (by have := congrArg Fin.val h1; dsimp only at this; omega)
  have hpu_inj : Function.Injective puF := fun r1 r2 h => by
    have h1 := hgC_inj ((hpuF r1).trans ((congrArg Sum.inr h).trans (hpuF r2).symm))
    exact Fin.ext (by have := congrArg Fin.val h1; dsimp only at this; omega)
  let py : Equiv.Perm (Fin a) := Equiv.ofBijective pyF ((Fintype.bijective_iff_injective_and_card pyF).mpr ⟨hpy_inj, rfl⟩)
  let px : Equiv.Perm (Fin a) := Equiv.ofBijective pxF ((Fintype.bijective_iff_injective_and_card pxF).mpr ⟨hpx_inj, rfl⟩)
  let pv : Equiv.Perm (Fin b) := Equiv.ofBijective pvF ((Fintype.bijective_iff_injective_and_card pvF).mpr ⟨hpv_inj, rfl⟩)
  let pu : Equiv.Perm (Fin b) := Equiv.ofBijective puF ((Fintype.bijective_iff_injective_and_card puF).mpr ⟨hpu_inj, rfl⟩)
  let i0 : Fin a := py ⟨a - 1, by omega⟩
  let j0 : Fin b := pu ⟨0, by omega⟩
  have hpx0 : px ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    have h1 : Sum.inl (px ⟨0, by omega⟩) = Sum.inl ⟨0, by omega⟩ :=
      (hpxF ⟨0, by omega⟩).symm.trans hg0
    exact Sum.inl.inj h1
  have hpv_last : pv ⟨b - 1, by omega⟩ = ⟨0, by omega⟩ := by
    have h1 : (Sum.inr (pv ⟨b - 1, by omega⟩) : Fin a ⊕ Fin b) = Sum.inr ⟨0, by omega⟩ := by
      have hsub : (⟨a + (b - 1), by omega⟩ : Fin (a + b)) = ⟨a + b - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      exact (hpvF ⟨b - 1, by omega⟩).symm.trans (by rw [hsub]; exact hf_last)
    exact Sum.inr.inj h1
  have hxy : X i0 j0 ∧ Y i0 j0 := by
    have ha_cross := hall (flip (seqT ⟨a - 1, by omega⟩))
    rw [flip_fst, hpi_flip_seq ⟨a - 1, by omega⟩, flip_fst] at ha_cross
    have hmod : (⟨(a - 1 + 1) % (a + b), Nat.mod_lt _ (by omega)⟩ : Fin (a + b)) = ⟨a + 0, by omega⟩ :=
      Fin.ext (by dsimp only; rw [show a - 1 + 1 = a by omega, Nat.mod_eq_of_lt (by omega)]; omega)
    rw [hmod] at ha_cross
    change allowed2407 X Y (fC ⟨a - 1, by omega⟩) (gC ⟨a + 0, by omega⟩) at ha_cross
    rw [hpyF ⟨a - 1, by omega⟩, hpuF ⟨0, by omega⟩] at ha_cross
    exact ha_cross
  let eF := Equiv.ofBijective fC hfC_bij
  let eG := Equiv.ofBijective gC hgC_bij
  let sL : Fin a ⊕ Fin b → Fin 2 := fun c => (seqT (eF.symm c)).2
  let sR : Fin a ⊕ Fin b → Fin 2 := fun d => (π (seqT (eG.symm d))).2
  refine ⟨i0, j0, hxy, px, py, pu, pv, hpx0, rfl, rfl, hpv_last, sL, sR, ?_⟩
  set M := mkMatchings ha hb px py pu pv
  have hfC_eq : ∀ k : Fin (a + b), fC k =
      if h : k.val < a then Sum.inl (py ⟨k.val, h⟩) else Sum.inr (pv ⟨k.val - a, by omega⟩) := by
    intro k
    have hklt := k.2
    by_cases h : k.val < a
    · simp only [h, ↓reduceDIte]; exact hpyF ⟨k.val, h⟩
    · simp only [h, ↓reduceDIte]
      have hsub : (⟨a + (k.val - a), by omega⟩ : Fin (a + b)) = k := Fin.ext (by dsimp only; omega)
      have := hpvF ⟨k.val - a, by omega⟩
      rwa [hsub] at this
  have hgC_eq : ∀ k : Fin (a + b), gC k =
      if h : k.val < a then Sum.inl (px ⟨k.val, h⟩) else Sum.inr (pu ⟨k.val - a, by omega⟩) := by
    intro k
    have hklt := k.2
    by_cases h : k.val < a
    · simp only [h, ↓reduceDIte]; exact hpxF ⟨k.val, h⟩
    · simp only [h, ↓reduceDIte]
      have hsub : (⟨a + (k.val - a), by omega⟩ : Fin (a + b)) = k := Fin.ext (by dsimp only; omega)
      have := hpuF ⟨k.val - a, by omega⟩
      rwa [hsub] at this
  have hval := mkPi2407_stepC_val ha hb px py pu pv
  have hM0_fC : ∀ k : Fin (a + b), M.1 (fC k) = gC k := by
    intro k
    rw [hfC_eq k, hgC_eq k]
    exact hval.2 k
  have hM1_fC : ∀ k : Fin (a + b), M.2 (fC k) = gC ⟨(k.val + 1) % (a + b), Nat.mod_lt _ (by omega)⟩ := by
    intro k
    have h1 := congrArg M.1 (hval.1 k)
    rw [perm_apply_inv, hval.2] at h1
    rw [hfC_eq k, h1, hgC_eq]
  apply Equiv.ext
  rintro ⟨c, s⟩
  obtain ⟨k, rfl⟩ := hfC_bij.2 c
  have heFk : eF.symm (fC k) = k := eF.symm_apply_apply k
  have heGk : eG.symm (gC k) = k := eG.symm_apply_apply k
  have hsLk : sL (fC k) = (seqT k).2 := by dsimp only [sL]; rw [heFk]
  have hsRk : sR (gC k) = (π (seqT k)).2 := by dsimp only [sR]; rw [heGk]
  by_cases hs : s = sL (fC k)
  · simp only [mkPiFromMatchings, Equiv.coe_fn_mk, hs, ↓reduceIte, hM0_fC k, hsLk, hsRk]
    have hseq : (fC k, (seqT k).2) = seqT k := Prod.ext rfl rfl
    rw [hseq]
  · have hs1 : s = sL (fC k) + 1 := (fin2_eq_or_add s (sL (fC k))).resolve_left hs
    simp only [mkPiFromMatchings, Equiv.coe_fn_mk, hs, ↓reduceIte, hM1_fC k]
    have hseq : (fC k, s) = flip (seqT k) := Prod.ext rfl (by rw [hs1, hsLk]; rfl)
    rw [hseq, hpi_flip_seq k]
    let k1 : Fin (a + b) := ⟨(k.val + 1) % (a + b), Nat.mod_lt _ (by omega)⟩
    have hsRk1 : sR (gC k1) = (π (seqT k1)).2 := by
      change (π (seqT (eG.symm (eG k1)))).2 = (π (seqT k1)).2
      rw [eG.symm_apply_apply k1]
    rw [hsRk1]
    exact Prod.ext rfl rfl

private lemma main_2407 {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (X Y : Fin a → Fin b → Prop) :
    let C := Fin a ⊕ Fin b
    let S := C × Fin 2
    let lifts := Finset.univ.filter (fun w : Fin 9 → Equiv.Perm S =>
      (∀ e t, if e.val = 8 then allowed2407 X Y t.1 (w e t).1 else t.1 = (w e t).1) ∧
      ∀ x y, Relation.ReflTransGen (liftSymm w) x y)
    let hits := (Finset.univ.filter (fun p : Fin a × Fin b => X p.1 p.2 ∧ Y p.1 p.2)).card
    lifts.card = (2 * (a + b) + 1) * 2 ^ (8 * (a + b)) *
      (Nat.factorial (a - 1) * Nat.factorial (b - 1)) ^ 2 * hits := by
  dsimp only
  have h1 := sum_over_lifts (allowed2407 X Y) (fun _ : Equiv.Perm ((Fin a ⊕ Fin b) × Fin 2) => (1 : Nat))
  dsimp only at h1
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Nat.cast_id] at h1
  have hcardC : Fintype.card (Fin a ⊕ Fin b) = a + b := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  rw [hcardC] at h1
  refine Eq.trans ?_ (Eq.trans h1 ?_)
  · refine congrArg Finset.card ?_; ext w; simp
  let zA0 : Fin a := ⟨0, by omega⟩
  let zA1 : Fin a := ⟨a - 1, by omega⟩
  let zB0 : Fin b := ⟨0, by omega⟩
  let zB1 : Fin b := ⟨b - 1, by omega⟩
  let FP_a := {e : Equiv.Perm (Fin a) // e zA0 = zA0}
  let FP_b := {e : Equiv.Perm (Fin b) // e zB0 = zB0}
  let Hit := {p : Fin a × Fin b // X p.1 p.2 ∧ Y p.1 p.2}
  let Dom := (Fin a ⊕ Fin b → Fin 2) × (Fin a ⊕ Fin b → Fin 2) × FP_a × FP_a × FP_b × FP_b × Hit
  let toPi : Dom → Equiv.Perm ((Fin a ⊕ Fin b) × Fin 2) := fun q =>
    let sL := q.1
    let sR := q.2.1
    let px := q.2.2.1.1
    let i0 := q.2.2.2.2.2.2.1.1
    let j0 := q.2.2.2.2.2.2.1.2
    let py := Equiv.swap zA0 i0 * (q.2.2.2.1.1 * Equiv.swap zA0 zA1)
    let pu := Equiv.swap zB0 j0 * q.2.2.2.2.1.1
    let pv := q.2.2.2.2.2.1.1 * Equiv.swap zB0 zB1
    let M := mkMatchings ha hb px py pu pv
    mkPiFromMatchings M.1 M.2 sL sR
  have htoPi_inj : Function.Injective toPi := by
    rintro ⟨sL1, sR1, ⟨px1, hpx1⟩, ⟨py1, hpy1⟩, ⟨pu1, hpu1⟩, ⟨pv1, hpv1⟩, ⟨⟨i1, j1⟩, hxy1⟩⟩
           ⟨sL2, sR2, ⟨px2, hpx2⟩, ⟨py2, hpy2⟩, ⟨pu2, hpu2⟩, ⟨pv2, hpv2⟩, ⟨⟨i2, j2⟩, hxy2⟩⟩ h
    have hy1 : (Equiv.swap zA0 i1 * (py1 * Equiv.swap zA0 zA1)) zA1 = i1 := by
      simp [Equiv.Perm.mul_apply, hpy1]
    have hy2 : (Equiv.swap zA0 i2 * (py2 * Equiv.swap zA0 zA1)) zA1 = i2 := by
      simp [Equiv.Perm.mul_apply, hpy2]
    have hu1 : (Equiv.swap zB0 j1 * pu1) zB0 = j1 := by simp [Equiv.Perm.mul_apply, hpu1]
    have hu2 : (Equiv.swap zB0 j2 * pu2) zB0 = j2 := by simp [Equiv.Perm.mul_apply, hpu2]
    have hv1 : (pv1 * Equiv.swap zB0 zB1) zB1 = zB0 := by simp [Equiv.Perm.mul_apply, hpv1]
    have hv2 : (pv2 * Equiv.swap zB0 zB1) zB1 = zB0 := by simp [Equiv.Perm.mul_apply, hpv2]
    obtain ⟨rfl, rfl, rfl, hpy_eq, hpu_eq, hpv_eq, rfl, rfl⟩ :=
      mkPi2407_inj ha hb hpx1 hpx2 hy1 hy2 hu1 hu2 hv1 hv2 h
    have hpy_eq' : py1 = py2 := by
      have h1 := mul_left_cancel hpy_eq
      exact mul_right_cancel h1
    have hpu_eq' : pu1 = pu2 := mul_left_cancel hpu_eq
    have hpv_eq' : pv1 = pv2 := mul_right_cancel hpv_eq
    subst hpy_eq'; subst hpu_eq'; subst hpv_eq'
    rfl
  have himg : (Finset.univ : Finset Dom).image toPi =
      Finset.univ.filter (fun π : Equiv.Perm ((Fin a ⊕ Fin b) × Fin 2) =>
        (∀ t, allowed2407 X Y t.1 (π t).1) ∧ fullConn π) := by
    ext π
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨sL, sR, ⟨px, hpx⟩, ⟨py0, hpy0⟩, ⟨pu0, hpu0⟩, ⟨pv0, hpv0⟩, ⟨⟨i0, j0⟩, hxy⟩⟩, rfl⟩
      have hy : (Equiv.swap zA0 i0 * (py0 * Equiv.swap zA0 zA1)) zA1 = i0 := by
        simp [Equiv.Perm.mul_apply, hpy0]
      have hu : (Equiv.swap zB0 j0 * pu0) zB0 = j0 := by simp [Equiv.Perm.mul_apply, hpu0]
      have hv : (pv0 * Equiv.swap zB0 zB1) zB1 = zB0 := by simp [Equiv.Perm.mul_apply, hpv0]
      exact mkPi2407_props ha hb X Y i0 j0 hxy px _ _ _ hpx hy hu hv sL sR
    · rintro ⟨hall, hconn⟩
      obtain ⟨i0, j0, hxy, px, py, pu, pv, hpx, hpy, hpu, hpv, sL, sR, rfl⟩ :=
        exists_mkPi2407 ha hb X Y π hall hconn
      let py0 : FP_a := ⟨Equiv.swap zA0 i0 * py * Equiv.swap zA0 zA1, by
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        change Equiv.swap zA0 i0 (py ⟨a - 1, by omega⟩) = zA0
        rw [hpy, Equiv.swap_apply_right]⟩
      let pu0 : FP_b := ⟨Equiv.swap zB0 j0 * pu, by
        simp only [Equiv.Perm.mul_apply]
        change Equiv.swap zB0 j0 (pu ⟨0, by omega⟩) = zB0
        rw [hpu, Equiv.swap_apply_right]⟩
      let pv0 : FP_b := ⟨pv * Equiv.swap zB0 zB1, by
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        exact hpv⟩
      refine ⟨(sL, sR, ⟨px, hpx⟩, py0, pu0, pv0, ⟨(i0, j0), hxy⟩), ?_⟩
      dsimp only [toPi, py0, pu0, pv0]
      have h1 : Equiv.swap zA0 i0 * (Equiv.swap zA0 i0 * py * Equiv.swap zA0 zA1 * Equiv.swap zA0 zA1) = py := by
        simp [mul_assoc, Equiv.swap_mul_self]
      have h2 : Equiv.swap zB0 j0 * (Equiv.swap zB0 j0 * pu) = pu := by
        rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
      have h3 : pv * Equiv.swap zB0 zB1 * Equiv.swap zB0 zB1 = pv := by
        rw [mul_assoc, Equiv.swap_mul_self, mul_one]
      rw [h1, h2, h3]
  have hfilt_card : (Finset.univ.filter (fun π : Equiv.Perm ((Fin a ⊕ Fin b) × Fin 2) =>
      (∀ t, allowed2407 X Y t.1 (π t).1) ∧ fullConn π)).card = Fintype.card Dom := by
    rw [← himg, Finset.card_image_of_injective _ htoPi_inj, Finset.card_univ]
  have hfilt_eq : (Finset.univ.filter (fun π : Equiv.Perm ((Fin a ⊕ Fin b) × Fin 2) =>
      (∀ t, allowed2407 X Y t.1 (π t).1) ∧ fullConn π)).card =
      2 ^ (2 * (a + b)) * (Nat.factorial (a - 1) * Nat.factorial (b - 1)) ^ 2 *
        (Finset.univ.filter (fun p : Fin a × Fin b => X p.1 p.2 ∧ Y p.1 p.2)).card := by
    rw [hfilt_card]
    dsimp only [Dom]
    simp only [Fintype.card_prod, Fintype.card_fun, hcardC, Fintype.card_fin]
    have hca : Fintype.card FP_a = Nat.factorial (a - 1) := card_fixedPerm ha
    have hcb : Fintype.card FP_b = Nat.factorial (b - 1) := card_fixedPerm hb
    have hch : Fintype.card Hit = (Finset.univ.filter (fun p : Fin a × Fin b => X p.1 p.2 ∧ Y p.1 p.2)).card :=
      Fintype.card_subtype _
    rw [hca, hcb, hch]
    have hpow2 : 2 ^ (a + b) * 2 ^ (a + b) = 2 ^ (2 * (a + b)) := by rw [← pow_add, two_mul]
    calc 2 ^ (a + b) * (2 ^ (a + b) * (Nat.factorial (a - 1) * (Nat.factorial (a - 1) *
          (Nat.factorial (b - 1) * (Nat.factorial (b - 1) *
            (Finset.univ.filter (fun p : Fin a × Fin b => X p.1 p.2 ∧ Y p.1 p.2)).card)))))
        = (2 ^ (a + b) * 2 ^ (a + b)) * (Nat.factorial (a - 1) * Nat.factorial (b - 1)) ^ 2 *
          (Finset.univ.filter (fun p : Fin a × Fin b => X p.1 p.2 ∧ Y p.1 p.2)).card := by ring
      _ = 2 ^ (2 * (a + b)) * (Nat.factorial (a - 1) * Nat.factorial (b - 1)) ^ 2 *
          (Finset.univ.filter (fun p : Fin a × Fin b => X p.1 p.2 ∧ Y p.1 p.2)).card := by rw [hpow2]
  have hsum_congr : (Finset.univ.filter (fun π : Equiv.Perm ((Fin a ⊕ Fin b) × Fin 2) =>
      (∀ t, allowed2407 X Y t.1 (π t).1) ∧ fullConn π)).card =
      2 ^ (2 * (a + b)) * (Nat.factorial (a - 1) * Nat.factorial (b - 1)) ^ 2 *
        (Finset.univ.filter (fun p : Fin a × Fin b => X p.1 p.2 ∧ Y p.1 p.2)).card := hfilt_eq
  trans ((2 * (a + b) + 1) * 2 ^ (6 * (a + b))) *
      (2 ^ (2 * (a + b)) * (Nat.factorial (a - 1) * Nat.factorial (b - 1)) ^ 2 *
        (Finset.univ.filter (fun p : Fin a × Fin b => X p.1 p.2 ∧ Y p.1 p.2)).card)
  · refine congrArg (((2 * (a + b) + 1) * 2 ^ (6 * (a + b))) * ·) ?_
    refine Eq.trans ?_ hfilt_eq
    refine congrArg Finset.card ?_; ext π; simp
  · have hpow8 : 2 ^ (6 * (a + b)) * 2 ^ (2 * (a + b)) = 2 ^ (8 * (a + b)) := by
      rw [← pow_add, show 6 * (a + b) + 2 * (a + b) = 8 * (a + b) by omega]
    generalize (Finset.univ.filter (fun p : Fin a × Fin b => X p.1 p.2 ∧ Y p.1 p.2)).card = H
    calc (2 * (a + b) + 1) * 2 ^ (6 * (a + b)) *
          (2 ^ (2 * (a + b)) * (Nat.factorial (a - 1) * Nat.factorial (b - 1)) ^ 2 * H)
        = (2 * (a + b) + 1) * (2 ^ (6 * (a + b)) * 2 ^ (2 * (a + b))) *
          (Nat.factorial (a - 1) * Nat.factorial (b - 1)) ^ 2 * H := by ring
      _ = (2 * (a + b) + 1) * 2 ^ (8 * (a + b)) *
          (Nat.factorial (a - 1) * Nat.factorial (b - 1)) ^ 2 * H := by rw [hpow8]

end PEqualNP.Outside.L_lib_2407_aux

theorem PEqualNP.Outside.L_lib_2407 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (a b : Nat), 1 ≤ a → 1 ≤ b → ∀ X Y : Fin a → Fin b → Prop,
  let C := Fin a ⊕ Fin b
  let allowed : C → C → Prop := fun u v =>
    Sum.elim (fun i => Sum.elim (fun _ => True) (fun j => X i j ∧ Y i j) v)
      (fun j => Sum.elim (fun i => j.val = 0 ∧ i.val = 0) (fun _ => True) v) u
  let S := C × Fin 2
  let src : Fin 9 → Fin 8 := ![0,1,2,3,4,5,6,7,0]
  let dst : Fin 9 → Fin 8 := ![1,2,3,0,5,6,7,4,4]
  let arc := fun (w : Fin 9 → Equiv.Perm S) (x y : Fin 8 × S) =>
    ∃ e, x.1 = src e ∧ y.1 = dst e ∧ w e x.2 = y.2
  let lifts := Finset.univ.filter (fun w : Fin 9 → Equiv.Perm S =>
    (∀ e t, if e.val = 8 then allowed t.1 (w e t).1 else t.1 = (w e t).1) ∧
    ∀ x y, Relation.ReflTransGen (fun u v => arc w u v ∨ arc w v u) x y)
  let hits := (Finset.univ.filter (fun p : Fin a × Fin b => X p.1 p.2 ∧ Y p.1 p.2)).card
  lifts.card = (2*(a+b)+1) * 2^(8*(a+b)) *
    (Nat.factorial (a-1) * Nat.factorial (b-1))^2 * hits := by
  intro a b ha hb X Y
  dsimp only
  have h := PEqualNP.Outside.L_lib_2407_aux.main_2407 ha hb X Y
  dsimp only at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  · refine congrArg Finset.card ?_
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr (forall_congr' fun e => forall_congr' fun t => ?_) Iff.rfl
    by_cases he : e.val = 8 <;> simp [he, PEqualNP.Outside.L_lib_2407_aux.allowed2407]
  · congr 1
    refine congrArg Finset.card ?_
    ext p
    simp
