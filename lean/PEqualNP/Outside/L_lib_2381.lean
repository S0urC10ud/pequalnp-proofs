import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Linarith

namespace PEqualNP.Outside.L_lib_2381_aux

open Classical

private def src8 : Fin 9 → Fin 8 := ![0, 1, 2, 3, 4, 5, 6, 7, 0]
private def dst8 : Fin 9 → Fin 8 := ![1, 2, 3, 0, 5, 6, 7, 4, 4]

private def joined {q : Nat} (π : Fin 9 → Equiv.Perm (Fin (2 * q)))
    (x y : Fin 8 × Fin (2 * q)) : Prop :=
  ∃ e,
    (x.1 = src8 e ∧ y.1 = dst8 e ∧ π e x.2 = y.2) ∨
    (y.1 = src8 e ∧ x.1 = dst8 e ∧ π e y.2 = x.2)

private def physical {q : Nat} (R : Fin q → Fin q → Prop) : Prop :=
  ∃ (π : Fin 9 → Equiv.Perm (Fin (2 * q))) (f : Fin 8 → Fin (2 * q) → Fin q),
    (∀ x y, Relation.ReflTransGen (joined π) x y) ∧
    (∀ e t, if e.val = 8 then R (f (src8 e) t) (f (dst8 e) (π e t))
      else f (src8 e) t = f (dst8 e) (π e t)) ∧
    ∀ v c, (Finset.univ.filter (fun t => f v t = c)).card = 2

private def probe {q : Nat} (lft rgt : Equiv.Perm (Fin q)) (i j : Fin q) : Prop :=
  ∃ t : Fin q, rgt t = j ∧ (lft t = i ∨
    ∃ u : Fin q, u.val = (t.val + 1) % q ∧ lft u = i)

private lemma rtg_symm {α : Type*} {r : α → α → Prop}
    (hsym : ∀ a b, r a b → r b a) {a b : α} (hab : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen r b a := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hsym _ _ hbc) ih

private lemma joined_symm {q : Nat} (π : Fin 9 → Equiv.Perm (Fin (2 * q)))
    (x y : Fin 8 × Fin (2 * q)) (h : joined π x y) : joined π y x := by
  obtain ⟨e, h1 | h2⟩ := h
  · exact ⟨e, Or.inr h1⟩
  · exact ⟨e, Or.inl h2⟩

private def enc2q (q : Nat) : Fin q × Fin 2 ≃ Fin (2 * q) where
  toFun p := ⟨p.1.val + p.2.val * q, by
    have h1 := p.1.2; have h2 := p.2.2
    have hle : p.2.val ≤ 1 := by omega
    rcases Nat.eq_zero_or_pos p.2.val with hb0 | hb1
    · rw [hb0]; omega
    · have hb : p.2.val = 1 := by omega
      rw [hb]; omega⟩
  invFun n := (⟨n.val % q, Nat.mod_lt _ (by have := n.2; omega)⟩,
               ⟨n.val / q, by have := n.2; exact Nat.div_lt_of_lt_mul (by omega)⟩)
  left_inv p := by
    rcases p with ⟨⟨c, hc⟩, ⟨b, hb⟩⟩
    apply Prod.ext <;> apply Fin.ext <;> dsimp only
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
    · rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hc, zero_add]
  right_inv n := by
    apply Fin.ext; dsimp only
    have h1 : n.val % q + n.val / q * q = n.val := by
      have := Nat.mod_add_div n.val q
      linarith [mul_comm q (n.val / q)]
    exact h1

private lemma physical_of_probe {q : Nat} (hq : 4 ≤ q) (lft rgt : Equiv.Perm (Fin q)) :
    physical (probe lft rgt) := by
  let e := enc2q q
  let shiftQ : Equiv.Perm (Fin q) :=
    { toFun := fun t => ⟨(t.val + 1) % q, Nat.mod_lt _ (by omega)⟩
      invFun := fun t => ⟨(t.val + q - 1) % q, Nat.mod_lt _ (by omega)⟩
      left_inv := fun t => Fin.ext (by
        dsimp only; have ht := t.2
        by_cases h : t.val + 1 < q
        · rw [Nat.mod_eq_of_lt h, show t.val + 1 + q - 1 = t.val + q by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt ht]
        · have ht1 : t.val + 1 = q := by omega
          rw [ht1, Nat.mod_self, show 0 + q - 1 = t.val by omega, Nat.mod_eq_of_lt ht])
      right_inv := fun t => Fin.ext (by
        dsimp only; have ht := t.2
        by_cases h0 : t.val = 0
        · rw [h0, show 0 + q - 1 = q - 1 by omega,
            show (q - 1) % q = q - 1 from Nat.mod_eq_of_lt (by omega),
            show q - 1 + 1 = q by omega, Nat.mod_self]
        · rw [show t.val + q - 1 = (t.val - 1) + q by omega, Nat.add_mod_right,
            show (t.val - 1) % q = t.val - 1 from Nat.mod_eq_of_lt (by omega),
            show t.val - 1 + 1 = t.val by omega, Nat.mod_eq_of_lt ht]) }
  let flipP : Equiv.Perm (Fin q × Fin 2) :=
    { toFun := fun p => (p.1, p.2 + 1)
      invFun := fun p => (p.1, p.2 + 1)
      left_inv := fun ⟨c, b⟩ => Prod.ext rfl (by fin_cases b <;> rfl)
      right_inv := fun ⟨c, b⟩ => Prod.ext rfl (by fin_cases b <;> rfl) }
  let bridgeP : Equiv.Perm (Fin q × Fin 2) :=
    { toFun := fun p =>
        if p.2 = 0 then (rgt (lft.symm p.1), 0)
        else (rgt (shiftQ.symm (lft.symm p.1)), 1)
      invFun := fun p =>
        if p.2 = 0 then (lft (rgt.symm p.1), 0)
        else (lft (shiftQ (rgt.symm p.1)), 1)
      left_inv := fun ⟨c, b⟩ => by fin_cases b <;> simp
      right_inv := fun ⟨c, b⟩ => by fin_cases b <;> simp }
  let flipQ : Equiv.Perm (Fin (2 * q)) := e.symm.trans (flipP.trans e)
  let bridgeQ : Equiv.Perm (Fin (2 * q)) := e.symm.trans (bridgeP.trans e)
  let π : Fin 9 → Equiv.Perm (Fin (2 * q)) := fun i =>
    if i.val = 3 ∨ i.val = 7 then flipQ
    else if i.val = 8 then bridgeQ
    else Equiv.refl _
  let f : Fin 8 → Fin (2 * q) → Fin q := fun _ t => (e.symm t).1
  refine ⟨π, f, ?_, ?_, ?_⟩
  · -- Connectivity
    have hedge : ∀ (i : Fin 9) (t : Fin (2 * q)),
        Relation.ReflTransGen (joined π) (src8 i, t) (dst8 i, π i t) :=
      fun i t => Relation.ReflTransGen.single ⟨i, Or.inl ⟨rfl, rfl, rfl⟩⟩
    have hloopL : ∀ p : Fin q × Fin 2,
        Relation.ReflTransGen (joined π) (0, e p) (0, e (p.1, p.2 + 1)) := by
      intro p
      have h01 : Relation.ReflTransGen (joined π) (0, e p) (1, e p) := by
        simpa [π, src8, dst8] using hedge 0 (e p)
      have h12 : Relation.ReflTransGen (joined π) (1, e p) (2, e p) := by
        simpa [π, src8, dst8] using hedge 1 (e p)
      have h23 : Relation.ReflTransGen (joined π) (2, e p) (3, e p) := by
        simpa [π, src8, dst8] using hedge 2 (e p)
      have h30 : Relation.ReflTransGen (joined π) (3, e p) (0, e (p.1, p.2 + 1)) := by
        simpa [π, src8, dst8, flipQ, flipP] using hedge 3 (e p)
      exact h01.trans (h12.trans (h23.trans h30))
    have hloopR : ∀ p : Fin q × Fin 2,
        Relation.ReflTransGen (joined π) (4, e p) (4, e (p.1, p.2 + 1)) := by
      intro p
      have h45 : Relation.ReflTransGen (joined π) (4, e p) (5, e p) := by
        simpa [π, src8, dst8] using hedge 4 (e p)
      have h56 : Relation.ReflTransGen (joined π) (5, e p) (6, e p) := by
        simpa [π, src8, dst8] using hedge 5 (e p)
      have h67 : Relation.ReflTransGen (joined π) (6, e p) (7, e p) := by
        simpa [π, src8, dst8] using hedge 6 (e p)
      have h74 : Relation.ReflTransGen (joined π) (7, e p) (4, e (p.1, p.2 + 1)) := by
        simpa [π, src8, dst8, flipQ, flipP] using hedge 7 (e p)
      exact h45.trans (h56.trans (h67.trans h74))
    have hstepT : ∀ t : Fin q,
        Relation.ReflTransGen (joined π) (0, e (lft t, 0)) (0, e (lft (shiftQ t), 0)) := by
      intro t
      have h1 : Relation.ReflTransGen (joined π) (0, e (lft t, 0)) (4, e (rgt t, 0)) := by
        simpa [π, src8, dst8, bridgeQ, bridgeP] using hedge 8 (e (lft t, 0))
      have h2 : Relation.ReflTransGen (joined π) (4, e (rgt t, 0)) (4, e (rgt t, 1)) :=
        hloopR (rgt t, 0)
      have h3 : Relation.ReflTransGen (joined π) (4, e (rgt t, 1)) (0, e (lft (shiftQ t), 1)) := by
        have hb : joined π (0, e (lft (shiftQ t), 1)) (4, e (rgt t, 1)) := by
          refine ⟨8, Or.inl ⟨rfl, rfl, ?_⟩⟩
          simp [π, bridgeQ, bridgeP]
        exact Relation.ReflTransGen.single (joined_symm π _ _ hb)
      have h4 : Relation.ReflTransGen (joined π) (0, e (lft (shiftQ t), 1)) (0, e (lft (shiftQ t), 0)) :=
        hloopL (lft (shiftQ t), 1)
      exact h1.trans (h2.trans (h3.trans h4))
    have hreach_m : ∀ (m : Nat) (hm : m < q),
        Relation.ReflTransGen (joined π) (0, e (lft ⟨0, by omega⟩, 0)) (0, e (lft ⟨m, hm⟩, 0)) := by
      intro m
      induction m with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ m ih =>
        intro hm
        have hstep := hstepT ⟨m, by omega⟩
        have hsh : shiftQ ⟨m, by omega⟩ = ⟨m + 1, hm⟩ := Fin.ext (Nat.mod_eq_of_lt hm)
        rw [hsh] at hstep
        exact (ih (by omega)).trans hstep
    have hreach0 : ∀ t : Fin (2 * q),
        Relation.ReflTransGen (joined π) (0, e (lft ⟨0, by omega⟩, 0)) (0, t) := by
      intro t
      have hpair : e (e.symm t) = t := e.apply_symm_apply t
      rw [← hpair]
      rcases e.symm t with ⟨c, b⟩
      let idx := lft.symm c
      have hc : lft idx = c := lft.apply_symm_apply c
      rw [← hc]
      have h0 := hreach_m idx.val idx.2
      fin_cases b
      · exact h0
      · exact h0.trans (hloopL (lft idx, 0))
    have hreach_all : ∀ x : Fin 8 × Fin (2 * q),
        Relation.ReflTransGen (joined π) (0, e (lft ⟨0, by omega⟩, 0)) x := by
      rintro ⟨v, t⟩
      fin_cases v
      · exact hreach0 t
      · have h01 : Relation.ReflTransGen (joined π) (0, t) (1, t) := by simpa [π, src8, dst8] using hedge 0 t
        exact (hreach0 t).trans h01
      · have h01 : Relation.ReflTransGen (joined π) (0, t) (1, t) := by simpa [π, src8, dst8] using hedge 0 t
        have h12 : Relation.ReflTransGen (joined π) (1, t) (2, t) := by simpa [π, src8, dst8] using hedge 1 t
        exact (hreach0 t).trans (h01.trans h12)
      · have h01 : Relation.ReflTransGen (joined π) (0, t) (1, t) := by simpa [π, src8, dst8] using hedge 0 t
        have h12 : Relation.ReflTransGen (joined π) (1, t) (2, t) := by simpa [π, src8, dst8] using hedge 1 t
        have h23 : Relation.ReflTransGen (joined π) (2, t) (3, t) := by simpa [π, src8, dst8] using hedge 2 t
        exact (hreach0 t).trans (h01.trans (h12.trans h23))
      · have h8 : Relation.ReflTransGen (joined π) (0, (π 8)⁻¹ t) (4, t) := by
          have := hedge 8 ((π 8)⁻¹ t); simpa [src8, dst8] using this
        exact (hreach0 ((π 8)⁻¹ t)).trans h8
      · have h8 : Relation.ReflTransGen (joined π) (0, (π 8)⁻¹ t) (4, t) := by
          have := hedge 8 ((π 8)⁻¹ t); simpa [src8, dst8] using this
        have h45 : Relation.ReflTransGen (joined π) (4, t) (5, t) := by simpa [π, src8, dst8] using hedge 4 t
        exact (hreach0 ((π 8)⁻¹ t)).trans (h8.trans h45)
      · have h8 : Relation.ReflTransGen (joined π) (0, (π 8)⁻¹ t) (4, t) := by
          have := hedge 8 ((π 8)⁻¹ t); simpa [src8, dst8] using this
        have h45 : Relation.ReflTransGen (joined π) (4, t) (5, t) := by simpa [π, src8, dst8] using hedge 4 t
        have h56 : Relation.ReflTransGen (joined π) (5, t) (6, t) := by simpa [π, src8, dst8] using hedge 5 t
        exact (hreach0 ((π 8)⁻¹ t)).trans (h8.trans (h45.trans h56))
      · have h8 : Relation.ReflTransGen (joined π) (0, (π 8)⁻¹ t) (4, t) := by
          have := hedge 8 ((π 8)⁻¹ t); simpa [src8, dst8] using this
        have h45 : Relation.ReflTransGen (joined π) (4, t) (5, t) := by simpa [π, src8, dst8] using hedge 4 t
        have h56 : Relation.ReflTransGen (joined π) (5, t) (6, t) := by simpa [π, src8, dst8] using hedge 5 t
        have h67 : Relation.ReflTransGen (joined π) (6, t) (7, t) := by simpa [π, src8, dst8] using hedge 6 t
        exact (hreach0 ((π 8)⁻¹ t)).trans (h8.trans (h45.trans (h56.trans h67)))
    intro x y
    exact (rtg_symm (joined_symm π) (hreach_all x)).trans (hreach_all y)
  · -- Edge preservation / probe
    intro i t
    fin_cases i
    all_goals first
      | (simp [π, f, flipQ, flipP]; done)
      | (change probe lft rgt (f (src8 8) t) (f (dst8 8) (π 8 t))
         have hπ8 : π 8 = bridgeQ := by dsimp only [π]; rw [if_neg (by decide), if_pos (by decide)]
         rw [hπ8]
         simp only [f, bridgeQ, bridgeP, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.coe_fn_mk])
    rcases e.symm t with ⟨c, b⟩
    fin_cases b
    · simp only [Fin.zero_eta, ↓reduceIte]
      exact ⟨lft.symm c, rfl, Or.inl (lft.apply_symm_apply c)⟩
    · simp only [Fin.mk_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
      refine ⟨shiftQ.symm (lft.symm c), rfl, Or.inr ⟨lft.symm c, ?_, lft.apply_symm_apply c⟩⟩
      have hsh := congrArg Fin.val (shiftQ.apply_symm_apply (lft.symm c))
      exact hsh.symm
  · -- Fiber size = 2
    intro v c
    have himg : (Finset.univ : Finset (Fin 2)).image (fun b => e (c, b)) =
        Finset.univ.filter (fun t => f v t = c) := by
      ext t
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, f]
      constructor
      · rintro ⟨b, rfl⟩; simp
      · intro h; refine ⟨(e.symm t).2, ?_⟩
        have : (c, (e.symm t).2) = e.symm t := Prod.ext h.symm rfl
        rw [this, e.apply_symm_apply]
    rw [← himg, Finset.card_image_of_injective _ (fun b1 b2 h => by
      have := e.injective h; exact congrArg Prod.snd this), Finset.card_univ, Fintype.card_fin]

private lemma not_physical_of_missing_edge {q : Nat} (hq : 4 ≤ q)
    (lft rgt : Equiv.Perm (Fin q)) (R : Fin q → Fin q → Prop)
    (hsub : ∀ i j, R i j → probe lft rgt i j)
    (t0 : Fin q) (hmiss : ¬ R (lft t0) (rgt t0)) :
    ¬ physical R := by
  rintro ⟨π, f, hconn, hedge, hfib⟩
  let prev : Fin q := ⟨(t0.val + q - 1) % q, Nat.mod_lt _ (by omega)⟩
  have hprev_succ : (prev.val + 1) % q = t0.val := by
    dsimp only [prev]; have ht := t0.2
    by_cases h0 : t0.val = 0
    · rw [h0, show 0 + q - 1 = q - 1 by omega,
        show (q - 1) % q = q - 1 from Nat.mod_eq_of_lt (by omega),
        show q - 1 + 1 = q by omega, Nat.mod_self]
    · rw [show t0.val + q - 1 = (t0.val - 1) + q by omega, Nat.add_mod_right,
        show (t0.val - 1) % q = t0.val - 1 from Nat.mod_eq_of_lt (by omega),
        show t0.val - 1 + 1 = t0.val by omega, Nat.mod_eq_of_lt ht]
  let SL := Finset.univ.filter (fun t : Fin (2 * q) => f 0 t = lft t0)
  let SR := Finset.univ.filter (fun u : Fin (2 * q) => f 4 u = rgt prev)
  have hmap : SL.image (π 8) ⊆ SR := by
    intro u hu
    simp only [Finset.mem_image, SL, SR, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨t, ht, rfl⟩ := hu
    have hR : R (f 0 t) (f 4 (π 8 t)) := by
      have := hedge 8 t; simpa [src8, dst8] using this
    rw [ht] at hR
    obtain ⟨s, hs, h1 | ⟨w, hw, hlw⟩⟩ := hsub _ _ hR
    · have hst : s = t0 := lft.injective h1
      subst hst
      rw [← hs] at hR
      exact absurd hR hmiss
    · have hwt : w = t0 := lft.injective hlw
      subst hwt
      have hsp : s = prev := by
        apply Fin.ext
        have hs2 := s.2
        have hp2 := prev.2
        have h1 : (s.val + 1) % q = (prev.val + 1) % q := by rw [← hw, hprev_succ]
        by_cases hsq : s.val + 1 < q <;> by_cases hpq : prev.val + 1 < q
        · rw [Nat.mod_eq_of_lt hsq, Nat.mod_eq_of_lt hpq] at h1; omega
        · rw [Nat.mod_eq_of_lt hsq, show prev.val + 1 = q by omega, Nat.mod_self] at h1; omega
        · rw [show s.val + 1 = q by omega, Nat.mod_self, Nat.mod_eq_of_lt hpq] at h1; omega
        · omega
      rw [← hs, hsp]
  have himg_eq : SL.image (π 8) = SR :=
    Finset.eq_of_subset_of_card_le hmap
      (by rw [Finset.card_image_of_injective _ (π 8).injective, hfib 0 (lft t0), hfib 4 (rgt prev)])
  have hbridge_iff : ∀ t : Fin (2 * q), f 0 t = lft t0 ↔ f 4 (π 8 t) = rgt prev := by
    intro t
    constructor
    · intro ht
      have hmem : π 8 t ∈ SR := hmap (Finset.mem_image_of_mem _ (by simp [SL, ht]))
      simpa [SR] using hmem
    · intro hu
      have hmem : π 8 t ∈ SL.image (π 8) := by rw [himg_eq]; simp [SR, hu]
      simp only [Finset.mem_image, SL, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      obtain ⟨t', ht', heq⟩ := hmem
      have : t' = t := (π 8).injective heq
      rwa [← this]
  let inComp : Fin 8 × Fin (2 * q) → Prop := fun x =>
    if x.1.val < 4 then f x.1 x.2 = lft t0 else f x.1 x.2 = rgt prev
  have hstep_pres : ∀ x y : Fin 8 × Fin (2 * q), joined π x y → (inComp x ↔ inComp y) := by
    intro x y hxy
    have hdir : ∀ a b : Fin 8 × Fin (2 * q),
        (∃ e : Fin 9, a.1 = src8 e ∧ b.1 = dst8 e ∧ π e a.2 = b.2) → (inComp a ↔ inComp b) := by
      rintro ⟨va, ta⟩ ⟨vb, tb⟩ ⟨e, hva, hvb, hπ⟩
      dsimp only at hva hvb hπ
      subst hva; subst hvb; subst hπ
      fin_cases e
      · have h := hedge 0 ta; simp only [inComp, src8, dst8, Fin.val_zero] at h ⊢; simp_all
      · have h := hedge 1 ta; simp only [inComp, src8, dst8] at h ⊢; simp_all
      · have h := hedge 2 ta; simp only [inComp, src8, dst8] at h ⊢; simp_all
      · have h := hedge 3 ta; simp only [inComp, src8, dst8] at h ⊢; simp_all
      · have h := hedge 4 ta; simp only [inComp, src8, dst8] at h ⊢; simp_all
      · have h := hedge 5 ta; simp only [inComp, src8, dst8] at h ⊢; simp_all
      · have h := hedge 6 ta; simp only [inComp, src8, dst8] at h ⊢; simp_all
      · have h := hedge 7 ta; simp only [inComp, src8, dst8] at h ⊢; simp_all
      · simp only [inComp, src8, dst8]; exact hbridge_iff ta
    obtain ⟨e, h1 | h2⟩ := hxy
    · exact hdir x y ⟨e, h1⟩
    · exact (hdir y x ⟨e, h2⟩).symm
  have hrtg_pres : ∀ x y, Relation.ReflTransGen (joined π) x y → (inComp x ↔ inComp y) := by
    intro x y h
    induction h with
    | refl => exact Iff.rfl
    | tail _ hstep ih => exact ih.trans (hstep_pres _ _ hstep)
  have hex1 : ∃ t : Fin (2 * q), f 0 t = lft t0 := by
    have hc : 0 < (Finset.univ.filter (fun t => f 0 t = lft t0)).card := by rw [hfib 0 (lft t0)]; omega
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hc
    exact ⟨t, by simpa using ht⟩
  let t1 : Fin q := ⟨(t0.val + 1) % q, Nat.mod_lt _ (by omega)⟩
  have ht1_ne : t1 ≠ t0 := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [t1] at hv
    have := t0.2
    by_cases hlt : t0.val + 1 < q
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [show t0.val + 1 = q by omega, Nat.mod_self] at hv; omega
  have hex2 : ∃ t : Fin (2 * q), f 0 t = lft t1 := by
    have hc : 0 < (Finset.univ.filter (fun t => f 0 t = lft t1)).card := by rw [hfib 0 (lft t1)]; omega
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hc
    exact ⟨t, by simpa using ht⟩
  obtain ⟨u1, hu1⟩ := hex1
  obtain ⟨u2, hu2⟩ := hex2
  have hiff := hrtg_pres (0, u1) (0, u2) (hconn _ _)
  simp only [inComp, Fin.val_zero, show (0 : Nat) < 4 by omega, ↓reduceIte] at hiff
  have heq : lft t1 = lft t0 := by rw [← hu2]; exact hiff.mp hu1
  exact ht1_ne (lft.injective heq)

/-! ### Explicit Base Graph and Single-Cycle Queries for L-lib-2381 -/

private def baseRel (q : Nat) (i j : Fin q) : Prop :=
  i.val = 0 ∨ j.val = i.val ∨ j.val = (i.val + 1) % q ∨ i.val = (j.val + 1) % q

private lemma card_nonBase {q : Nat} (hq : 4 ≤ q) :
    Fintype.card {p : Fin q × Fin q // ¬ baseRel q p.1 p.2} = (q - 1) * (q - 3) := by
  rw [Fintype.card_subtype]
  have hsum : (Finset.univ.filter (fun p : Fin q × Fin q => ¬ baseRel q p.1 p.2)).card =
      ∑ i : Fin q, (Finset.univ.filter (fun j : Fin q => ¬ baseRel q i j)).card := by
    rw [← Finset.card_sigma]
    let e : (Fin q × Fin q) ≃ (Σ _ : Fin q, Fin q) :=
      { toFun := fun p => ⟨p.1, p.2⟩
        invFun := fun s => (s.1, s.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have himg : (Finset.univ.filter (fun p : Fin q × Fin q => ¬ baseRel q p.1 p.2)).image e =
        Finset.univ.sigma (fun i : Fin q => Finset.univ.filter (fun j : Fin q => ¬ baseRel q i j)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.coe_fn_mk]
      constructor
      · rintro ⟨⟨i', j'⟩, h, heq⟩; cases heq; exact h
      · intro h; exact ⟨(i, j), h, rfl⟩
    rw [← Finset.card_image_of_injective _ e.injective, himg]
  rw [hsum]
  have hrow : ∀ i : Fin q, (Finset.univ.filter (fun j : Fin q => ¬ baseRel q i j)).card =
      if i.val = 0 then 0 else q - 3 := by
    intro i
    by_cases h0 : i.val = 0
    · rw [if_pos h0]
      apply Finset.card_eq_zero.mpr
      ext j; simp [baseRel, h0]
    · rw [if_neg h0]
      let j1 : Fin q := i
      let j2 : Fin q := ⟨(i.val + 1) % q, Nat.mod_lt _ (by omega)⟩
      let j3 : Fin q := ⟨(i.val + q - 1) % q, Nat.mod_lt _ (by omega)⟩
      have hi := i.2
      have h12 : j1 ≠ j2 := by
        intro h; have hv := congrArg Fin.val h; dsimp only [j1, j2] at hv
        by_cases hlt : i.val + 1 < q
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [show i.val + 1 = q by omega, Nat.mod_self] at hv; omega
      have h13 : j1 ≠ j3 := by
        intro h; have hv := congrArg Fin.val h; dsimp only [j1, j3] at hv
        rw [show i.val + q - 1 = (i.val - 1) + q by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at hv; omega
      have h23 : j2 ≠ j3 := by
        intro h; have hv := congrArg Fin.val h; dsimp only [j2, j3] at hv
        rw [show i.val + q - 1 = (i.val - 1) + q by omega, Nat.add_mod_right,
            show (i.val - 1) % q = i.val - 1 from Nat.mod_eq_of_lt (by omega)] at hv
        by_cases hlt : i.val + 1 < q
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [show i.val + 1 = q by omega, Nat.mod_self] at hv; omega
      have hfilt_eq : Finset.univ.filter (fun j : Fin q => ¬ baseRel q i j) =
          Finset.univ \ ({j1, j2, j3} : Finset (Fin q)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton, baseRel, h0, false_or]
        have hj := j.2
        have hj3_iff : i.val = (j.val + 1) % q ↔ j = j3 := by
          constructor
          · intro heq
            apply Fin.ext; dsimp only [j3]
            rw [show i.val + q - 1 = (i.val - 1) + q by omega, Nat.add_mod_right,
                show (i.val - 1) % q = i.val - 1 from Nat.mod_eq_of_lt (by omega)]
            by_cases hlt : j.val + 1 < q
            · rw [Nat.mod_eq_of_lt hlt] at heq; omega
            · rw [show j.val + 1 = q by omega, Nat.mod_self] at heq; omega
          · intro heq; subst heq; dsimp only [j3]
            rw [show i.val + q - 1 = (i.val - 1) + q by omega, Nat.add_mod_right,
                show (i.val - 1) % q = i.val - 1 from Nat.mod_eq_of_lt (by omega),
                show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]
        constructor
        · intro hn
          rintro (rfl | rfl | rfl)
          · exact hn (Or.inl rfl)
          · exact hn (Or.inr (Or.inl rfl))
          · exact hn (Or.inr (Or.inr (hj3_iff.mpr rfl)))
        · intro hn
          rintro (h | h | h)
          · exact hn (Or.inl (Fin.ext h))
          · exact hn (Or.inr (Or.inl (Fin.ext h)))
          · exact hn (Or.inr (Or.inr (hj3_iff.mp h)))
      rw [hfilt_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have hcard3 : ({j1, j2, j3} : Finset (Fin q)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h23]
        · simp [h12, h13]
      rw [hcard3]
  simp only [hrow]
  have hflip_if : (∑ x : Fin q, if x.val = 0 then 0 else q - 3) =
      ∑ x : Fin q, if ¬ x.val = 0 then q - 3 else 0 :=
    Finset.sum_congr rfl fun x _ => by by_cases hx : x.val = 0 <;> simp [hx]
  rw [hflip_if, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard_nz : (Finset.univ.filter (fun i : Fin q => ¬ i.val = 0)).card = q - 1 := by
    have hfilt : Finset.univ.filter (fun i : Fin q => ¬ i.val = 0) = Finset.univ \ ({⟨0, by omega⟩} : Finset (Fin q)) := by
      ext i; simp [Fin.ext_iff]
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
  refine congrArg (· * (q - 3)) ?_
  refine Eq.trans ?_ hcard_nz
  refine congrArg Finset.card ?_; ext i; simp

private noncomputable def mkCycleCase1 {q : Nat} (hq : 4 ≤ q) (ii jj : Fin q)
    (hi0 : 1 ≤ ii.val) (hij : ii.val + 2 ≤ jj.val) :
    Equiv.Perm (Fin q) × Equiv.Perm (Fin q) :=
  let fL : Fin q → Fin q := fun t =>
    if h0 : t.val = 0 then ii
    else if h1 : t.val ≤ q - jj.val then ⟨jj.val + t.val - 1, by have := jj.2; omega⟩
    else if h2 : t.val ≤ q - jj.val + ii.val - 1 then ⟨t.val - (q - jj.val), by have := ii.2; have := jj.2; omega⟩
    else if h3 : t.val = q - jj.val + ii.val then ⟨0, by omega⟩
    else ⟨q + ii.val - t.val, by have := t.2; have := ii.2; have := jj.2; omega⟩
  let fR : Fin q → Fin q := fun t =>
    if h1 : t.val ≤ q - jj.val - 1 then ⟨jj.val + t.val, by have := jj.2; omega⟩
    else if h2 : t.val ≤ q - jj.val + ii.val - 1 then ⟨t.val - (q - jj.val), by have := ii.2; have := jj.2; omega⟩
    else ⟨q + ii.val - 1 - t.val, by have := t.2; have := ii.2; have := jj.2; omega⟩
  have hfL_inj : Function.Injective fL := by
    intro t1 t2 h
    have h1 := t1.2; have h2 := t2.2; have hi := ii.2; have hj := jj.2
    have hv := congrArg Fin.val h
    dsimp only [fL] at hv
    split_ifs at hv <;> (try dsimp only at hv) <;> apply Fin.ext <;> omega
  have hfR_inj : Function.Injective fR := by
    intro t1 t2 h
    have h1 := t1.2; have h2 := t2.2; have hi := ii.2; have hj := jj.2
    have hv := congrArg Fin.val h
    dsimp only [fR] at hv
    split_ifs at hv <;> (try dsimp only at hv) <;> apply Fin.ext <;> omega
  (Equiv.ofBijective fL ((Fintype.bijective_iff_injective_and_card fL).mpr ⟨hfL_inj, rfl⟩),
   Equiv.ofBijective fR ((Fintype.bijective_iff_injective_and_card fR).mpr ⟨hfR_inj, rfl⟩))

private noncomputable def mkCycleCase2 {q : Nat} (hq : 4 ≤ q) (ii jj : Fin q)
    (hij : jj.val + 2 ≤ ii.val) :
    Equiv.Perm (Fin q) × Equiv.Perm (Fin q) :=
  let fL : Fin q → Fin q := fun t =>
    if h0 : t.val = 0 then ii
    else if h1 : t.val ≤ jj.val then ⟨jj.val + 1 - t.val, by have := jj.2; omega⟩
    else if h2 : t.val ≤ jj.val + q - 1 - ii.val then ⟨q + jj.val - t.val, by have := ii.2; have := jj.2; omega⟩
    else if h3 : t.val = jj.val + q - ii.val then ⟨0, by omega⟩
    else ⟨t.val - (q - ii.val), by have := t.2; have := ii.2; have := jj.2; omega⟩
  let fR : Fin q → Fin q := fun t =>
    if h1 : t.val ≤ jj.val then ⟨jj.val - t.val, by have := jj.2; omega⟩
    else if h2 : t.val ≤ jj.val + q - 1 - ii.val then ⟨q + jj.val - t.val, by have := ii.2; have := jj.2; omega⟩
    else ⟨t.val + 1 - (q - ii.val), by have := t.2; have := ii.2; have := jj.2; omega⟩
  have hfL_inj : Function.Injective fL := by
    intro t1 t2 h
    have h1 := t1.2; have h2 := t2.2; have hi := ii.2; have hj := jj.2
    have hv := congrArg Fin.val h
    dsimp only [fL] at hv
    split_ifs at hv <;> (try dsimp only at hv) <;> apply Fin.ext <;> omega
  have hfR_inj : Function.Injective fR := by
    intro t1 t2 h
    have h1 := t1.2; have h2 := t2.2; have hi := ii.2; have hj := jj.2
    have hv := congrArg Fin.val h
    dsimp only [fR] at hv
    split_ifs at hv <;> (try dsimp only at hv) <;> apply Fin.ext <;> omega
  (Equiv.ofBijective fL ((Fintype.bijective_iff_injective_and_card fL).mpr ⟨hfL_inj, rfl⟩),
   Equiv.ofBijective fR ((Fintype.bijective_iff_injective_and_card fR).mpr ⟨hfR_inj, rfl⟩))

private lemma exists_cycle_for_nonBase {q : Nat} (hq : 4 ≤ q) (ii jj : Fin q)
    (hnb : ¬ baseRel q ii jj) :
    ∃ lft rgt : Equiv.Perm (Fin q),
      lft ⟨0, by omega⟩ = ii ∧ rgt ⟨0, by omega⟩ = jj ∧
      ∀ a b : Fin q, probe lft rgt a b → (a = ii ∧ b = jj) ∨ baseRel q a b := by
  have hi := ii.2; have hj := jj.2
  have h1 : ii.val ≠ 0 := fun h => hnb (Or.inl h)
  have h2 : jj.val ≠ ii.val := fun h => hnb (Or.inr (Or.inl h))
  have h3 : jj.val ≠ (ii.val + 1) % q := fun h => hnb (Or.inr (Or.inr (Or.inl h)))
  have h4 : ii.val ≠ (jj.val + 1) % q := fun h => hnb (Or.inr (Or.inr (Or.inr h)))
  by_cases hlt : ii.val < jj.val
  · have hij : ii.val + 2 ≤ jj.val := by
      have hmod : (ii.val + 1) % q = ii.val + 1 := Nat.mod_eq_of_lt (by omega)
      omega
    let pr := mkCycleCase1 hq ii jj (by omega) hij
    refine ⟨pr.1, pr.2, ?_, ?_, ?_⟩
    · simp [pr, mkCycleCase1]
    · apply Fin.ext; simp [pr, mkCycleCase1]
    · rintro a b ⟨t, hrt, hlt_eq | ⟨u, hu, hlu⟩⟩
      · by_cases ht0 : t.val = 0
        · left
          have ht : t = ⟨0, by omega⟩ := Fin.ext ht0
          rw [ht] at hlt_eq hrt
          constructor
          · rw [← hlt_eq]; simp [pr, mkCycleCase1]
          · rw [← hrt]; apply Fin.ext; simp [pr, mkCycleCase1]
        · right
          subst hlt_eq; subst hrt
          have ht := t.2
          dsimp only [baseRel, pr, mkCycleCase1, Equiv.ofBijective_apply]
          split_ifs <;> dsimp only
          all_goals first
            | left; omega
            | right; left; omega
            | right; right; left; rw [Nat.mod_eq_of_lt (by omega)]; omega
            | right; right; left; rw [show _ + 1 = q by omega, Nat.mod_self]; omega
            | right; right; right; rw [Nat.mod_eq_of_lt (by omega)]; omega
            | omega
      · right
        subst hlu; subst hrt
        have ht := t.2; have hu2 := u.2
        have hu_val : u.val = if t.val + 1 < q then t.val + 1 else 0 := by
          split_ifs with hq1
          · rw [hu, Nat.mod_eq_of_lt hq1]
          · rw [hu, show t.val + 1 = q by omega, Nat.mod_self]
        dsimp only [baseRel, pr, mkCycleCase1, Equiv.ofBijective_apply]
        split_ifs at hu_val ⊢ <;> dsimp only
        all_goals first
          | left; omega
          | right; left; omega
          | right; right; left; rw [Nat.mod_eq_of_lt (by omega)]; omega
          | right; right; right; rw [Nat.mod_eq_of_lt (by omega)]; omega
          | omega
  · have hij : jj.val + 2 ≤ ii.val := by
      have hmod : (jj.val + 1) % q = jj.val + 1 := Nat.mod_eq_of_lt (by omega)
      omega
    let pr := mkCycleCase2 hq ii jj hij
    refine ⟨pr.1, pr.2, ?_, ?_, ?_⟩
    · simp [pr, mkCycleCase2]
    · apply Fin.ext; dsimp only [pr, mkCycleCase2]; simp only [Equiv.ofBijective_apply]
      split_ifs <;> dsimp only <;> omega
    · rintro a b ⟨t, hrt, hlt_eq | ⟨u, hu, hlu⟩⟩
      · by_cases ht0 : t.val = 0
        · left
          have ht : t = ⟨0, by omega⟩ := Fin.ext ht0
          rw [ht] at hlt_eq hrt
          constructor
          · rw [← hlt_eq]; simp [pr, mkCycleCase2]
          · rw [← hrt]; apply Fin.ext; dsimp only [pr, mkCycleCase2]; simp only [Equiv.ofBijective_apply]
            split_ifs <;> dsimp only <;> omega
        · right
          subst hlt_eq; subst hrt
          have ht := t.2
          dsimp only [baseRel, pr, mkCycleCase2, Equiv.ofBijective_apply]
          split_ifs <;> dsimp only
          all_goals first
            | left; omega
            | right; left; omega
            | right; right; left; rw [Nat.mod_eq_of_lt (by omega)]; omega
            | right; right; right; rw [Nat.mod_eq_of_lt (by omega)]; omega
            | omega
      · right
        subst hlu; subst hrt
        have ht := t.2; have hu2 := u.2
        have hu_val : u.val = if t.val + 1 < q then t.val + 1 else 0 := by
          split_ifs with hq1
          · rw [hu, Nat.mod_eq_of_lt hq1]
          · rw [hu, show t.val + 1 = q by omega, Nat.mod_self]
        dsimp only [baseRel, pr, mkCycleCase2, Equiv.ofBijective_apply]
        split_ifs at hu_val ⊢ <;> dsimp only
        all_goals first
          | left; omega
          | right; left; omega
          | right; right; left; rw [Nat.mod_eq_of_lt (by omega)]; omega
          | right; right; left; rw [show _ + 1 = q by omega, Nat.mod_self]; omega
          | right; right; right; rw [Nat.mod_eq_of_lt (by omega)]; omega
          | omega

private lemma main_2381 {q : Nat} (hq : 4 ≤ q) :
    let k := (q - 1) * (q - 3)
    ∃ (base : Fin q → Fin q → Prop) (cell : Fin k → Fin q × Fin q)
      (lft rgt : Fin k → Equiv.Perm (Fin q)),
      Function.Injective cell ∧ (∀ h, ¬ base (cell h).1 (cell h).2) ∧
      ∀ (bits : Fin k → Bool) (h : Fin k),
        physical (fun i j => probe (lft h) (rgt h) i j ∧
          (base i j ∨ ∃ t : Fin k, cell t = (i, j) ∧ bits t = true)) ↔ bits h = true := by
  dsimp only
  let k := (q - 1) * (q - 3)
  let eCell : Fin k ≃ {p : Fin q × Fin q // ¬ baseRel q p.1 p.2} :=
    (Fintype.equivFinOfCardEq (card_nonBase hq)).symm
  let cell : Fin k → Fin q × Fin q := fun h => (eCell h).1
  have hcell_inj : Function.Injective cell := fun h1 h2 heq =>
    eCell.injective (Subtype.ext heq)
  have hcell_nb : ∀ h : Fin k, ¬ baseRel q (cell h).1 (cell h).2 := fun h => (eCell h).2
  have hex : ∀ h : Fin k, ∃ p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q),
      p.1 ⟨0, by omega⟩ = (cell h).1 ∧ p.2 ⟨0, by omega⟩ = (cell h).2 ∧
      ∀ a b : Fin q, probe p.1 p.2 a b → (a = (cell h).1 ∧ b = (cell h).2) ∨ baseRel q a b := by
    intro h
    obtain ⟨l, r, hl, hr, hpr⟩ := exists_cycle_for_nonBase hq (cell h).1 (cell h).2 (hcell_nb h)
    exact ⟨(l, r), hl, hr, hpr⟩
  choose pr hprL hprR hprSub using hex
  refine ⟨baseRel q, cell, fun h => (pr h).1, fun h => (pr h).2, hcell_inj, hcell_nb, ?_⟩
  intro bits h
  constructor
  · intro hphys
    by_contra hfalse
    have hmiss : ¬ (probe (pr h).1 (pr h).2 ((pr h).1 ⟨0, by omega⟩) ((pr h).2 ⟨0, by omega⟩) ∧
        (baseRel q ((pr h).1 ⟨0, by omega⟩) ((pr h).2 ⟨0, by omega⟩) ∨
          ∃ t : Fin k, cell t = ((pr h).1 ⟨0, by omega⟩, (pr h).2 ⟨0, by omega⟩) ∧ bits t = true)) := by
      rw [hprL h, hprR h]
      rintro ⟨_, hb | ⟨t, ht, hbt⟩⟩
      · exact hcell_nb h hb
      · have hth : t = h := hcell_inj ht
        subst hth; exact hfalse hbt
    exact not_physical_of_missing_edge hq (pr h).1 (pr h).2 _ (fun _ _ hp => hp.1) ⟨0, by omega⟩ hmiss hphys
  · intro htrue
    have hR_eq : (fun i j => probe (pr h).1 (pr h).2 i j ∧
        (baseRel q i j ∨ ∃ t : Fin k, cell t = (i, j) ∧ bits t = true)) =
        probe (pr h).1 (pr h).2 := by
      funext i j; apply propext
      constructor
      · exact And.left
      · intro hp
        refine ⟨hp, ?_⟩
        rcases hprSub h i j hp with ⟨rfl, rfl⟩ | hb
        · exact Or.inr ⟨h, rfl, htrue⟩
        · exact Or.inl hb
    rw [hR_eq]
    exact physical_of_probe hq (pr h).1 (pr h).2

end PEqualNP.Outside.L_lib_2381_aux

theorem PEqualNP.Outside.L_lib_2381 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ q : Nat, 4 ≤ q →
  let src : Fin 9 → Fin 8 := ![0, 1, 2, 3, 4, 5, 6, 7, 0]
  let dst : Fin 9 → Fin 8 := ![1, 2, 3, 0, 5, 6, 7, 4, 4]
  let joined := fun (π : Fin 9 → Equiv.Perm (Fin (2*q)))
      (x y : Fin 8 × Fin (2*q)) => ∃ e,
    (x.1 = src e ∧ y.1 = dst e ∧ π e x.2 = y.2) ∨
    (y.1 = src e ∧ x.1 = dst e ∧ π e y.2 = x.2)
  let physical := fun (R : Fin q → Fin q → Prop) =>
    ∃ (π : Fin 9 → Equiv.Perm (Fin (2*q))) (f : Fin 8 → Fin (2*q) → Fin q),
      (∀ x y, Relation.ReflTransGen (joined π) x y) ∧
      (∀ e t, if e.val = 8 then R (f (src e) t) (f (dst e) (π e t))
        else f (src e) t = f (dst e) (π e t)) ∧
      ∀ v c, (Finset.univ.filter (fun t => f v t = c)).card = 2
  let probe := fun (lft rgt : Equiv.Perm (Fin q)) (i j : Fin q) =>
    ∃ t : Fin q, rgt t = j ∧ (lft t = i ∨
      ∃ u : Fin q, u.val = (t.val+1) % q ∧ lft u = i)
  let k := (q-1)*(q-3)
  ∃ (base : Fin q → Fin q → Prop) (cell : Fin k → Fin q × Fin q)
    (lft rgt : Fin k → Equiv.Perm (Fin q)),
    Function.Injective cell ∧ (∀ h, ¬ base (cell h).1 (cell h).2) ∧
    ∀ (bits : Fin k → Bool) (h : Fin k),
      physical (fun i j => probe (lft h) (rgt h) i j ∧
        (base i j ∨ ∃ t : Fin k, cell t = (i,j) ∧ bits t = true)) ↔ bits h = true := by
  intro q hq
  dsimp only
  obtain ⟨base, cell, lft, rgt, hinj, hnb, hiff⟩ := PEqualNP.Outside.L_lib_2381_aux.main_2381 hq
  refine ⟨base, cell, lft, rgt, hinj, hnb, fun bits h => ?_⟩
  rw [← hiff bits h]
  constructor
  · rintro ⟨π, f, hc, he, hf⟩
    refine ⟨π, f, hc, fun e t => ?_, fun v c => ?_⟩
    · have := he e t
      by_cases h8 : e.val = 8 <;> simp only [h8, ↓reduceIte] at this ⊢ <;> exact this
    · refine Eq.trans ?_ (hf v c)
      refine congrArg Finset.card ?_; ext t; simp
  · rintro ⟨π, f, hc, he, hf⟩
    refine ⟨π, f, hc, fun e t => ?_, fun v c => ?_⟩
    · have := he e t
      by_cases h8 : e.val = 8 <;> simp only [h8, ↓reduceIte] at this ⊢ <;> exact this
    · refine Eq.trans ?_ (hf v c)
      refine congrArg Finset.card ?_; ext t; simp
