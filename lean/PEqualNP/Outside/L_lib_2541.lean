import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

namespace PEqualNP.Outside.L_lib_2541_aux

open Classical

private abbrev Inp (w : Nat) := Bool × Fin w
private abbrev Lit (w h : Nat) := (Inp w ⊕ Fin h) × Bool
private abbrev Clause (w h : Nat) := Lit w h × Lit w h

private def negLit {w h : Nat} (l : Lit w h) : Lit w h := (l.1, !l.2)

private lemma negLit_negLit {w h : Nat} (l : Lit w h) : negLit (negLit l) = l := by
  rcases l with ⟨v, b⟩; cases b <;> rfl

private def satF {w h : Nat} (F : Finset (Clause w h)) (x : Inp w → Bool) (a : Fin h → Bool) : Prop :=
  let read := Sum.elim x a
  ∀ c ∈ F, read c.1.1 ≠ c.1.2 ∨ read c.2.1 ≠ c.2.2

private noncomputable def sols {w h : Nat} (F : Finset (Clause w h)) (x : Inp w → Bool) : Finset (Fin h → Bool) :=
  Finset.univ.filter (satF F x)

private def evalLit {w h : Nat} (x : Inp w → Bool) (a : Fin h → Bool) (l : Lit w h) : Bool :=
  decide (Sum.elim x a l.1 = l.2)

private lemma evalLit_neg {w h : Nat} (x : Inp w → Bool) (a : Fin h → Bool) (l : Lit w h) :
    evalLit x a (negLit l) = !evalLit x a l := by
  rcases l with ⟨v, b⟩
  simp only [evalLit, negLit]
  cases b <;> by_cases hv : Sum.elim x a v = true <;> simp [hv]

private lemma evalLit_true_iff {w h : Nat} (x : Inp w → Bool) (a : Fin h → Bool) (l : Lit w h) :
    evalLit x a l = true ↔ Sum.elim x a l.1 = l.2 := by
  simp [evalLit]

private lemma satF_iff_eval {w h : Nat} (F : Finset (Clause w h)) (x : Inp w → Bool) (a : Fin h → Bool) :
    satF F x a ↔ ∀ c ∈ F, ¬ (evalLit x a c.1 = true ∧ evalLit x a c.2 = true) := by
  simp only [satF, evalLit_true_iff]
  constructor
  · intro h c hc ⟨h1, h2⟩
    rcases h c hc with hne | hne
    · exact hne h1
    · exact hne h2
  · intro h c hc
    by_cases h1 : Sum.elim x a c.1.1 = c.1.2
    · right; intro h2; exact h c hc ⟨h1, h2⟩
    · exact Or.inl h1

/-! ### Part 1: Explicit 2-CNF Upper Bound for h = 2*(w + t) -/

private lemma upper_bound {w t : Nat} (hw : 0 < w) (ht : 0 < t) :
    ∃ F : Finset (Clause w (2 * (w + t))), ∀ x : Inp w → Bool,
      (sols F x).card =
        if ∃ side : Bool, ∀ i : Fin w, x (side, i) = true then 2 ^ t + 1 else 1 := by
  let h := 2 * (w + t)
  let idxU (i : Fin w) : Fin h := ⟨i.val, by have := i.2; omega⟩
  let idxP (k : Fin t) : Fin h := ⟨w + k.val, by have := k.2; omega⟩
  let idxV (i : Fin w) : Fin h := ⟨w + t + i.val, by have := i.2; omega⟩
  let idxQ (k : Fin t) : Fin h := ⟨2 * w + t + k.val, by have := k.2; omega⟩
  -- Define F as the set of clauses we need via Finset.univ.filter on a clean predicate
  let isClause : Clause w h → Prop := fun c =>
    (∃ (j : Fin w) (i : Fin w),
      c = ((Sum.inl (false, j), false), (Sum.inr (idxU i), true)) ∨
      c = ((Sum.inl (true, j), false), (Sum.inr (idxV i), true))) ∨
    (∃ (j : Fin w) (k : Fin t),
      c = ((Sum.inl (false, j), false), (Sum.inr (idxP k), true)) ∨
      c = ((Sum.inl (true, j), false), (Sum.inr (idxQ k), true))) ∨
    (∃ (i : Fin w),
      c = ((Sum.inl (true, i), true), (Sum.inr (idxU i), true)) ∨
      c = ((Sum.inl (false, i), true), (Sum.inr (idxV i), true))) ∨
    (∃ (i j : Fin w), j.val < i.val ∧
      (c = ((Sum.inl (true, j), false), (Sum.inr (idxU i), true)) ∨
       c = ((Sum.inl (false, j), false), (Sum.inr (idxV i), true)))) ∨
    (∃ (k : Fin t), 0 < k.val ∧
      (c = ((Sum.inr (idxP ⟨0, ht⟩), true), (Sum.inr (idxP k), true)) ∨
       c = ((Sum.inr (idxQ ⟨0, ht⟩), true), (Sum.inr (idxQ k), true)))) ∨
    (∃ (i : Fin w),
      c = ((Sum.inr (idxP ⟨0, ht⟩), true), (Sum.inr (idxU i), true)) ∨
      c = ((Sum.inr (idxQ ⟨0, ht⟩), true), (Sum.inr (idxV i), true))) ∨
    (∃ (l r : Fin h), l.val < w + t ∧ w + t ≤ r.val ∧
      c = ((Sum.inr l, true), (Sum.inr r, true)))
  let F : Finset (Clause w h) := Finset.univ.filter isClause
  refine ⟨F, fun x => ?_⟩
  let allL : Prop := ∀ j : Fin w, x (false, j) = true
  let allR : Prop := ∀ j : Fin w, x (true, j) = true
  -- Characterize satF F x a cleanly!
  have hsat_iff : ∀ a : Fin h → Bool, satF F x a ↔
      (∀ i : Fin w, a (idxU i) = true → allL ∧ x (true, i) = false ∧ ∀ j : Fin w, j.val < i.val → x (true, j) = true) ∧
      (∀ k : Fin t, a (idxP k) = true → allL) ∧
      (∀ i : Fin w, a (idxV i) = true → allR ∧ x (false, i) = false ∧ ∀ j : Fin w, j.val < i.val → x (false, j) = true) ∧
      (∀ k : Fin t, a (idxQ k) = true → allR) ∧
      (a (idxP ⟨0, ht⟩) = true → (∀ k : Fin t, 0 < k.val → a (idxP k) = false) ∧ ∀ i : Fin w, a (idxU i) = false) ∧
      (a (idxQ ⟨0, ht⟩) = true → (∀ k : Fin t, 0 < k.val → a (idxQ k) = false) ∧ ∀ i : Fin w, a (idxV i) = false) ∧
      (∀ l r : Fin h, l.val < w + t → w + t ≤ r.val → a l = true → a r = false) := by
    intro a
    constructor
    · intro hs
      have hcl : ∀ c, isClause c → Sum.elim x a c.1.1 ≠ c.1.2 ∨ Sum.elim x a c.2.1 ≠ c.2.2 :=
        fun c hc => hs c (by simp [F, hc])
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hui
        refine ⟨fun j => ?_, ?_, fun j hji => ?_⟩
        · rcases hcl _ (Or.inl ⟨j, i, Or.inl rfl⟩) with h1 | h2
          · cases hx : x (false, j) with | false => exact absurd hx h1 | true => rfl
          · exact absurd hui h2
        · rcases hcl _ (Or.inr (Or.inr (Or.inl ⟨i, Or.inl rfl⟩))) with h1 | h2
          · cases hx : x (true, i) with | false => rfl | true => exact absurd hx h1
          · exact absurd hui h2
        · rcases hcl _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hji, Or.inl rfl⟩)))) with h1 | h2
          · cases hx : x (true, j) with | false => exact absurd hx h1 | true => rfl
          · exact absurd hui h2
      · intro k hpk j
        rcases hcl _ (Or.inr (Or.inl ⟨j, k, Or.inl rfl⟩)) with h1 | h2
        · cases hx : x (false, j) with | false => exact absurd hx h1 | true => rfl
        · exact absurd hpk h2
      · intro i hvi
        refine ⟨fun j => ?_, ?_, fun j hji => ?_⟩
        · rcases hcl _ (Or.inl ⟨j, i, Or.inr rfl⟩) with h1 | h2
          · cases hx : x (true, j) with | false => exact absurd hx h1 | true => rfl
          · exact absurd hvi h2
        · rcases hcl _ (Or.inr (Or.inr (Or.inl ⟨i, Or.inr rfl⟩))) with h1 | h2
          · cases hx : x (false, i) with | false => rfl | true => exact absurd hx h1
          · exact absurd hvi h2
        · rcases hcl _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hji, Or.inr rfl⟩)))) with h1 | h2
          · cases hx : x (false, j) with | false => exact absurd hx h1 | true => rfl
          · exact absurd hvi h2
      · intro k hqk j
        rcases hcl _ (Or.inr (Or.inl ⟨j, k, Or.inr rfl⟩)) with h1 | h2
        · cases hx : x (true, j) with | false => exact absurd hx h1 | true => rfl
        · exact absurd hqk h2
      · intro hp0
        refine ⟨fun k hk => ?_, fun i => ?_⟩
        · rcases hcl _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, Or.inl rfl⟩))))) with h1 | h2
          · exact absurd hp0 h1
          · cases ha : a (idxP k) with | false => rfl | true => exact absurd ha h2
        · rcases hcl _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, Or.inl rfl⟩)))))) with h1 | h2
          · exact absurd hp0 h1
          · cases ha : a (idxU i) with | false => rfl | true => exact absurd ha h2
      · intro hq0
        refine ⟨fun k hk => ?_, fun i => ?_⟩
        · rcases hcl _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, Or.inr rfl⟩))))) with h1 | h2
          · exact absurd hq0 h1
          · cases ha : a (idxQ k) with | false => rfl | true => exact absurd ha h2
        · rcases hcl _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, Or.inr rfl⟩)))))) with h1 | h2
          · exact absurd hq0 h1
          · cases ha : a (idxV i) with | false => rfl | true => exact absurd ha h2
      · intro l r hl hr hal
        rcases hcl _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨l, r, hl, hr, rfl⟩)))))) with h1 | h2
        · exact absurd hal h1
        · cases har : a r with | false => rfl | true => exact absurd har h2
    · rintro ⟨hU, hP, hV, hQ, hp0, hq0, hLR⟩ c hc
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rcases hc with ⟨j, i, rfl | rfl⟩ | ⟨j, k, rfl | rfl⟩ | ⟨i, rfl | rfl⟩ |
        ⟨i, j, hji, rfl | rfl⟩ | ⟨k, hk, rfl | rfl⟩ | ⟨i, rfl | rfl⟩ | ⟨l, r, hl, hr, rfl⟩
      · by_cases ha : a (idxU i) = true
        · left; simp [(hU i ha).1 j]
        · right; exact ha
      · by_cases ha : a (idxV i) = true
        · left; simp [(hV i ha).1 j]
        · right; exact ha
      · by_cases ha : a (idxP k) = true
        · left; simp [hP k ha j]
        · right; exact ha
      · by_cases ha : a (idxQ k) = true
        · left; simp [hQ k ha j]
        · right; exact ha
      · by_cases ha : a (idxU i) = true
        · left; simp [(hU i ha).2.1]
        · right; exact ha
      · by_cases ha : a (idxV i) = true
        · left; simp [(hV i ha).2.1]
        · right; exact ha
      · by_cases ha : a (idxU i) = true
        · left; simp [(hU i ha).2.2 j hji]
        · right; exact ha
      · by_cases ha : a (idxV i) = true
        · left; simp [(hV i ha).2.2 j hji]
        · right; exact ha
      · by_cases ha : a (idxP ⟨0, ht⟩) = true
        · right; simp [(hp0 ha).1 k hk]
        · left; exact ha
      · by_cases ha : a (idxQ ⟨0, ht⟩) = true
        · right; simp [(hq0 ha).1 k hk]
        · left; exact ha
      · by_cases ha : a (idxP ⟨0, ht⟩) = true
        · right; simp [(hp0 ha).2 i]
        · left; exact ha
      · by_cases ha : a (idxQ ⟨0, ht⟩) = true
        · right; simp [(hq0 ha).2 i]
        · left; exact ha
      · by_cases hal : a l = true
        · right; simp [hLR l r hl hr hal]
        · left; exact hal
  -- Helper: any a : Fin h -> Bool is uniquely determined on its 4 blocks
  have hall_zero_iff : ∀ a : Fin h → Bool,
      ((∀ i, a (idxU i) = false) ∧ (∀ k, a (idxP k) = false) ∧
       (∀ i, a (idxV i) = false) ∧ (∀ k, a (idxQ k) = false)) ↔ a = fun _ => false := by
    intro a
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; funext m
      have hm := m.2
      by_cases c1 : m.val < w
      · exact h1 ⟨m.val, c1⟩
      · by_cases c2 : m.val < w + t
        · have := h2 ⟨m.val - w, by omega⟩
          rwa [show idxP ⟨m.val - w, by omega⟩ = m from Fin.ext (by dsimp only [idxP]; omega)] at this
        · by_cases c3 : m.val < 2 * w + t
          · have := h3 ⟨m.val - (w + t), by omega⟩
            rwa [show idxV ⟨m.val - (w + t), by omega⟩ = m from Fin.ext (by dsimp only [idxV]; omega)] at this
          · have := h4 ⟨m.val - (2 * w + t), by omega⟩
            rwa [show idxQ ⟨m.val - (2 * w + t), by omega⟩ = m from Fin.ext (by dsimp only [idxQ]; omega)] at this
    · rintro rfl; exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  -- Helper: given a unique active bit i0 in U (or V) and p_1..p_{t-1}, count is 2^t + 1
  have hfirst_false : ∀ (side : Bool), ¬ (∀ j : Fin w, x (side, j) = true) →
      ∃! i0 : Fin w, x (side, i0) = false ∧ ∀ j : Fin w, j.val < i0.val → x (side, j) = true := by
    intro side hnot
    have hex : ∃ n, ∃ hn : n < w, x (side, ⟨n, hn⟩) = false := by
      by_contra hno
      apply hnot; intro j
      cases hx : x (side, j)
      · exact absurd ⟨j.val, j.2, hx⟩ hno
      · rfl
    let n0 := Nat.find hex
    obtain ⟨hn0, hx0⟩ := Nat.find_spec hex
    refine ⟨⟨n0, hn0⟩, ⟨hx0, fun j hj => ?_⟩, fun i ⟨hxi, hprev⟩ => ?_⟩
    · cases hx : x (side, j)
      · exact absurd ⟨j.2, hx⟩ (Nat.find_min hex hj)
      · rfl
    · apply Fin.ext
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd ⟨i.2, hxi⟩ (Nat.find_min hex hlt)
      · have := hprev ⟨n0, hn0⟩ hgt
        rw [hx0] at this; simp at this
  -- Helper: counting Fin (t - 1) -> Bool plus extra bit gives 2^t + 1
  have hcount_one_side : ∀ (sideL : Bool) (i0 : Fin w),
      let isGood : (Fin h → Bool) → Prop := fun a =>
        if sideL then
          (∀ i, i ≠ i0 → a (idxU i) = false) ∧ (∀ i, a (idxV i) = false) ∧ (∀ k, a (idxQ k) = false) ∧
          (a (idxP ⟨0, ht⟩) = true → (∀ k : Fin t, 0 < k.val → a (idxP k) = false) ∧ a (idxU i0) = false)
        else
          (∀ i, i ≠ i0 → a (idxV i) = false) ∧ (∀ i, a (idxU i) = false) ∧ (∀ k, a (idxP k) = false) ∧
          (a (idxQ ⟨0, ht⟩) = true → (∀ k : Fin t, 0 < k.val → a (idxQ k) = false) ∧ a (idxV i0) = false)
      (Finset.univ.filter isGood).card = 2 ^ t + 1 := by
    intro sideL i0
    dsimp only
    let enc : Option (Bool × (Fin (t - 1) → Bool)) → (Fin h → Bool) := fun o m =>
      match o with
      | none =>
        if sideL then decide (m = idxP ⟨0, ht⟩) else decide (m = idxQ ⟨0, ht⟩)
      | some (b, f) =>
        if sideL then
          if m = idxU i0 then b
          else if hm : w + 1 ≤ m.val ∧ m.val < w + t then f ⟨m.val - (w + 1), by omega⟩
          else false
        else
          if m = idxV i0 then b
          else if hm : 2 * w + t + 1 ≤ m.val ∧ m.val < 2 * w + 2 * t then f ⟨m.val - (2 * w + t + 1), by omega⟩
          else false
    have henc_inj : Function.Injective enc := by
      intro o1 o2 heq
      rcases o1 with _ | ⟨b1, f1⟩ <;> rcases o2 with _ | ⟨b2, f2⟩
      · rfl
      · exfalso
        cases sideL
        · have := congrFun heq (idxQ ⟨0, ht⟩)
          have hne : idxQ ⟨0, ht⟩ ≠ idxV i0 := by
            intro hc; have hv := congrArg Fin.val hc; dsimp only [idxQ, idxV] at hv; have := i0.2; omega
          have hnot : ¬ (2 * w + t + 1 ≤ (idxQ ⟨0, ht⟩).val ∧ (idxQ ⟨0, ht⟩).val < 2 * w + 2 * t) := by
            dsimp only [idxQ]; omega
          simp only [enc, Bool.false_eq_true, ↓reduceIte, decide_true, hne, hnot, and_self, ↓reduceDIte] at this
          cases this
        · have := congrFun heq (idxP ⟨0, ht⟩)
          have hne : idxP ⟨0, ht⟩ ≠ idxU i0 := by
            intro hc; have hv := congrArg Fin.val hc; dsimp only [idxP, idxU] at hv; have := i0.2; omega
          have hnot : ¬ (w + 1 ≤ (idxP ⟨0, ht⟩).val ∧ (idxP ⟨0, ht⟩).val < w + t) := by
            dsimp only [idxP]; omega
          simp only [enc, ↓reduceIte, decide_true, hne, hnot, and_self, ↓reduceDIte] at this
          cases this
      · exfalso
        cases sideL
        · have := congrFun heq (idxQ ⟨0, ht⟩)
          have hne : idxQ ⟨0, ht⟩ ≠ idxV i0 := by
            intro hc; have hv := congrArg Fin.val hc; dsimp only [idxQ, idxV] at hv; have := i0.2; omega
          have hnot : ¬ (2 * w + t + 1 ≤ (idxQ ⟨0, ht⟩).val ∧ (idxQ ⟨0, ht⟩).val < 2 * w + 2 * t) := by
            dsimp only [idxQ]; omega
          simp only [enc, Bool.false_eq_true, ↓reduceIte, decide_true, hne, hnot, and_self, ↓reduceDIte] at this
        · have := congrFun heq (idxP ⟨0, ht⟩)
          have hne : idxP ⟨0, ht⟩ ≠ idxU i0 := by
            intro hc; have hv := congrArg Fin.val hc; dsimp only [idxP, idxU] at hv; have := i0.2; omega
          have hnot : ¬ (w + 1 ≤ (idxP ⟨0, ht⟩).val ∧ (idxP ⟨0, ht⟩).val < w + t) := by
            dsimp only [idxP]; omega
          simp only [enc, ↓reduceIte, decide_true, hne, hnot, and_self, ↓reduceDIte] at this
          cases this
      · congr 1
        apply Prod.ext
        · cases sideL
          · have := congrFun heq (idxV i0); simpa [enc] using this
          · have := congrFun heq (idxU i0); simpa [enc] using this
        · funext r
          have hr := r.2
          cases sideL
          · have := congrFun heq (idxQ ⟨r.val + 1, by omega⟩)
            have hne : idxQ ⟨r.val + 1, by omega⟩ ≠ idxV i0 := by
              intro hc; have hv := congrArg Fin.val hc; dsimp only [idxQ, idxV] at hv; have := i0.2; omega
            have hin : 2 * w + t + 1 ≤ (idxQ ⟨r.val + 1, by omega⟩).val ∧ (idxQ ⟨r.val + 1, by omega⟩).val < 2 * w + 2 * t := by
              dsimp only [idxQ]; omega
            simp only [enc, Bool.false_eq_true, ↓reduceIte, hne, hin, and_self, ↓reduceDIte] at this
            have hsub : ∀ (p : (idxQ ⟨r.val + 1, by omega⟩).val - (2 * w + t + 1) < t - 1), (⟨(idxQ ⟨r.val + 1, by omega⟩).val - (2 * w + t + 1), p⟩ : Fin (t - 1)) = r := fun _ => Fin.ext (by dsimp only [idxQ]; omega)
            rwa [hsub] at this
          · have := congrFun heq (idxP ⟨r.val + 1, by omega⟩)
            have hne : idxP ⟨r.val + 1, by omega⟩ ≠ idxU i0 := by
              intro hc; have hv := congrArg Fin.val hc; dsimp only [idxP, idxU] at hv; have := i0.2; omega
            have hin : w + 1 ≤ (idxP ⟨r.val + 1, by omega⟩).val ∧ (idxP ⟨r.val + 1, by omega⟩).val < w + t := by
              dsimp only [idxP]; omega
            simp only [enc, ↓reduceIte, hne, hin, and_self, ↓reduceDIte] at this
            have hsub : ∀ (p : (idxP ⟨r.val + 1, by omega⟩).val - (w + 1) < t - 1), (⟨(idxP ⟨r.val + 1, by omega⟩).val - (w + 1), p⟩ : Fin (t - 1)) = r := fun _ => Fin.ext (by dsimp only [idxP]; omega)
            rwa [hsub] at this
    have himg : Finset.univ.image enc = Finset.univ.filter (fun a =>
        if sideL then
          (∀ i, i ≠ i0 → a (idxU i) = false) ∧ (∀ i, a (idxV i) = false) ∧ (∀ k, a (idxQ k) = false) ∧
          (a (idxP ⟨0, ht⟩) = true → (∀ k : Fin t, 0 < k.val → a (idxP k) = false) ∧ a (idxU i0) = false)
        else
          (∀ i, i ≠ i0 → a (idxV i) = false) ∧ (∀ i, a (idxU i) = false) ∧ (∀ k, a (idxP k) = false) ∧
          (a (idxQ ⟨0, ht⟩) = true → (∀ k : Fin t, 0 < k.val → a (idxQ k) = false) ∧ a (idxV i0) = false)) := by
      ext a
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      cases sideL
      · simp only [Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro ⟨o, rfl⟩
          rcases o with _ | ⟨b, f⟩
          · refine ⟨fun i _ => ?_, fun i => ?_, fun k => ?_, fun _ => ⟨fun k hk => ?_, ?_⟩⟩
            · simp only [enc, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
              intro hc; have hv := congrArg Fin.val hc; dsimp only [idxV, idxQ] at hv; have := i.2; omega
            · simp only [enc, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
              intro hc; have hv := congrArg Fin.val hc; dsimp only [idxU, idxQ] at hv; have := i.2; omega
            · simp only [enc, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
              intro hc; have hv := congrArg Fin.val hc; dsimp only [idxP, idxQ] at hv; have := k.2; omega
            · simp only [enc, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
              intro hc; have hv := congrArg Fin.val hc; dsimp only [idxQ] at hv; omega
            · simp only [enc, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
              intro hc; have hv := congrArg Fin.val hc; dsimp only [idxV, idxQ] at hv; have := i0.2; omega
          · refine ⟨fun i hne => ?_, fun i => ?_, fun k => ?_, fun hq0 => ?_⟩
            · simp only [enc, Bool.false_eq_true, ↓reduceIte]
              split_ifs with h1 h2
              · exact absurd (Fin.ext (by have hv := congrArg Fin.val h1; dsimp only [idxV] at hv; omega)) hne
              · dsimp only [idxV] at h2; have := i.2; omega
              · rfl
            · simp only [enc, Bool.false_eq_true, ↓reduceIte]
              split_ifs with h1 h2
              · have hv := congrArg Fin.val h1; dsimp only [idxU, idxV] at hv; have := i.2; omega
              · dsimp only [idxU] at h2; have := i.2; omega
              · rfl
            · simp only [enc, Bool.false_eq_true, ↓reduceIte]
              split_ifs with h1 h2
              · have hv := congrArg Fin.val h1; dsimp only [idxP, idxV] at hv; have := k.2; omega
              · dsimp only [idxP] at h2; have := k.2; omega
              · rfl
            · exfalso
              simp only [enc, Bool.false_eq_true, ↓reduceIte] at hq0
              split_ifs at hq0 with h1 h2
              · have hv := congrArg Fin.val h1; dsimp only [idxQ, idxV] at hv; have := i0.2; omega
              · dsimp only [idxQ] at h2; omega
        · rintro ⟨hV, hU, hP, hq0⟩
          by_cases haq : a (idxQ ⟨0, ht⟩) = true
          · refine ⟨none, ?_⟩
            funext m; have hm := m.2
            simp only [enc, Bool.false_eq_true, ↓reduceIte]
            by_cases hm0 : m = idxQ ⟨0, ht⟩
            · subst hm0; simp [haq]
            · simp only [hm0, decide_false]
              by_cases c1 : m.val < w
              · exact (hU ⟨m.val, c1⟩).symm
              · by_cases c2 : m.val < w + t
                · have := hP ⟨m.val - w, by omega⟩
                  rw [show idxP ⟨m.val - w, by omega⟩ = m from Fin.ext (by dsimp only [idxP]; omega)] at this
                  exact this.symm
                · by_cases c3 : m.val < 2 * w + t
                  · let ii : Fin w := ⟨m.val - (w + t), by omega⟩
                    have hmi : idxV ii = m := Fin.ext (by dsimp only [idxV, ii]; omega)
                    rw [← hmi]
                    by_cases hii : ii = i0
                    · subst hii; exact ((hq0 haq).2).symm
                    · exact (hV ii hii).symm
                  · let kk : Fin t := ⟨m.val - (2 * w + t), by omega⟩
                    have hmk : idxQ kk = m := Fin.ext (by dsimp only [idxQ, kk]; omega)
                    have hkpos : 0 < kk.val := by
                      by_contra hk0
                      apply hm0; rw [← hmk]; congr 1; exact Fin.ext (by dsimp only [kk] at hk0 ⊢; omega)
                    rw [← hmk]; exact ((hq0 haq).1 kk hkpos).symm
          · refine ⟨some (a (idxV i0), fun r => a (idxQ ⟨r.val + 1, by have := r.2; omega⟩)), ?_⟩
            funext m; have hm := m.2
            simp only [enc, Bool.false_eq_true, ↓reduceIte]
            by_cases hmv : m = idxV i0
            · subst hmv; simp
            · simp only [hmv, ↓reduceIte]
              by_cases hin : 2 * w + t + 1 ≤ m.val ∧ m.val < 2 * w + 2 * t
              · simp only [hin, ↓reduceDIte]
                exact congrArg a (Fin.ext (by dsimp only [idxQ]; omega))
              · simp only [hin, ↓reduceDIte]
                by_cases c1 : m.val < w
                · exact (hU ⟨m.val, c1⟩).symm
                · by_cases c2 : m.val < w + t
                  · have := hP ⟨m.val - w, by omega⟩
                    rw [show idxP ⟨m.val - w, by omega⟩ = m from Fin.ext (by dsimp only [idxP]; omega)] at this
                    exact this.symm
                  · by_cases c3 : m.val < 2 * w + t
                    · let ii : Fin w := ⟨m.val - (w + t), by omega⟩
                      have hmi : idxV ii = m := Fin.ext (by dsimp only [idxV, ii]; omega)
                      have hne : ii ≠ i0 := fun hc => hmv (by rw [← hmi, hc])
                      rw [← hmi]; exact (hV ii hne).symm
                    · have hm0 : m = idxQ ⟨0, ht⟩ := Fin.ext (by dsimp only [idxQ]; omega)
                      rw [hm0]; cases hval : a (idxQ ⟨0, ht⟩)
                      · rfl
                      · exact absurd hval haq
      · simp only [↓reduceIte]
        constructor
        · rintro ⟨o, rfl⟩
          rcases o with _ | ⟨b, f⟩
          · refine ⟨fun i _ => ?_, fun i => ?_, fun k => ?_, fun _ => ⟨fun k hk => ?_, ?_⟩⟩
            · simp only [enc, ↓reduceIte, decide_eq_false_iff_not]
              intro hc; have hv := congrArg Fin.val hc; dsimp only [idxU, idxP] at hv; have := i.2; omega
            · simp only [enc, ↓reduceIte, decide_eq_false_iff_not]
              intro hc; have hv := congrArg Fin.val hc; dsimp only [idxV, idxP] at hv; have := i.2; omega
            · simp only [enc, ↓reduceIte, decide_eq_false_iff_not]
              intro hc; have hv := congrArg Fin.val hc; dsimp only [idxQ, idxP] at hv; have := k.2; omega
            · simp only [enc, ↓reduceIte, decide_eq_false_iff_not]
              intro hc; have hv := congrArg Fin.val hc; dsimp only [idxP] at hv; omega
            · simp only [enc, ↓reduceIte, decide_eq_false_iff_not]
              intro hc; have hv := congrArg Fin.val hc; dsimp only [idxU, idxP] at hv; have := i0.2; omega
          · refine ⟨fun i hne => ?_, fun i => ?_, fun k => ?_, fun hp0 => ?_⟩
            · simp only [enc, ↓reduceIte]
              split_ifs with h1 h2
              · exact absurd (Fin.ext (by have hv := congrArg Fin.val h1; dsimp only [idxU] at hv; omega)) hne
              · dsimp only [idxU] at h2; have := i.2; omega
              · rfl
            · simp only [enc, ↓reduceIte]
              split_ifs with h1 h2
              · have hv := congrArg Fin.val h1; dsimp only [idxV, idxU] at hv; have := i0.2; omega
              · dsimp only [idxV] at h2; omega
              · rfl
            · simp only [enc, ↓reduceIte]
              split_ifs with h1 h2
              · have hv := congrArg Fin.val h1; dsimp only [idxQ, idxU] at hv; have := i0.2; omega
              · dsimp only [idxQ] at h2; omega
              · rfl
            · exfalso
              simp only [enc, ↓reduceIte] at hp0
              split_ifs at hp0 with h1 h2
              · have hv := congrArg Fin.val h1; dsimp only [idxP, idxU] at hv; have := i0.2; omega
              · dsimp only [idxP] at h2; omega
        · rintro ⟨hU, hV, hQ, hp0⟩
          by_cases hap : a (idxP ⟨0, ht⟩) = true
          · refine ⟨none, ?_⟩
            funext m; have hm := m.2
            simp only [enc, ↓reduceIte]
            by_cases hm0 : m = idxP ⟨0, ht⟩
            · subst hm0; simp [hap]
            · simp only [hm0, decide_false]
              by_cases c1 : m.val < w
              · let ii : Fin w := ⟨m.val, c1⟩
                have hmi : idxU ii = m := Fin.ext rfl
                rw [← hmi]
                by_cases hii : ii = i0
                · subst hii; exact ((hp0 hap).2).symm
                · exact (hU ii hii).symm
              · by_cases c2 : m.val < w + t
                · let kk : Fin t := ⟨m.val - w, by omega⟩
                  have hmk : idxP kk = m := Fin.ext (by dsimp only [idxP, kk]; omega)
                  have hkpos : 0 < kk.val := by
                    by_contra hk0
                    apply hm0; rw [← hmk]; congr 1; exact Fin.ext (by dsimp only [kk] at hk0 ⊢; omega)
                  rw [← hmk]; exact ((hp0 hap).1 kk hkpos).symm
                · by_cases c3 : m.val < 2 * w + t
                  · have := hV ⟨m.val - (w + t), by omega⟩
                    rw [show idxV ⟨m.val - (w + t), by omega⟩ = m from Fin.ext (by dsimp only [idxV]; omega)] at this
                    exact this.symm
                  · have := hQ ⟨m.val - (2 * w + t), by omega⟩
                    rw [show idxQ ⟨m.val - (2 * w + t), by omega⟩ = m from Fin.ext (by dsimp only [idxQ]; omega)] at this
                    exact this.symm
          · refine ⟨some (a (idxU i0), fun r => a (idxP ⟨r.val + 1, by have := r.2; omega⟩)), ?_⟩
            funext m; have hm := m.2
            simp only [enc, ↓reduceIte]
            by_cases hmu : m = idxU i0
            · subst hmu; simp
            · simp only [hmu, ↓reduceIte]
              by_cases hin : w + 1 ≤ m.val ∧ m.val < w + t
              · simp only [hin, ↓reduceDIte]
                exact congrArg a (Fin.ext (by dsimp only [idxP]; omega))
              · simp only [hin, ↓reduceDIte]
                by_cases c1 : m.val < w
                · let ii : Fin w := ⟨m.val, c1⟩
                  have hmi : idxU ii = m := Fin.ext rfl
                  have hne : ii ≠ i0 := fun hc => hmu (by rw [← hmi, hc])
                  rw [← hmi]; exact (hU ii hne).symm
                · by_cases c2 : m.val < w + t
                  · have hm0 : m = idxP ⟨0, ht⟩ := Fin.ext (by dsimp only [idxP]; omega)
                    rw [hm0]; cases hval : a (idxP ⟨0, ht⟩)
                    · rfl
                    · exact absurd hval hap
                  · by_cases c3 : m.val < 2 * w + t
                    · have := hV ⟨m.val - (w + t), by omega⟩
                      rw [show idxV ⟨m.val - (w + t), by omega⟩ = m from Fin.ext (by dsimp only [idxV]; omega)] at this
                      exact this.symm
                    · have := hQ ⟨m.val - (2 * w + t), by omega⟩
                      rw [show idxQ ⟨m.val - (2 * w + t), by omega⟩ = m from Fin.ext (by dsimp only [idxQ]; omega)] at this
                      exact this.symm
    rw [← himg, Finset.card_image_of_injective _ henc_inj, Finset.card_univ, Fintype.card_option,
        Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← pow_succ', show t - 1 + 1 = t by omega]
  -- Now split into the 4 cases of (allL, allR)!
  by_cases hL : allL
  · have hex : ∃ side : Bool, ∀ i : Fin w, x (side, i) = true := ⟨false, hL⟩
    rw [if_pos hex]
    by_cases hR : allR
    · -- Case (allL, allR): all U = 0, all V = 0; either P = 0 or Q = 0; each gives 2^(t-1) non-zero + 1 zero!
      let encBoth : Option (Bool × (Fin (t - 1) → Bool)) → (Fin h → Bool) := fun o m =>
        match o with
        | none => false
        | some (sideP, f) =>
          if sideP then
            if ∀ r, f r = false then decide (m = idxP ⟨0, ht⟩)
            else if hm : w + 1 ≤ m.val ∧ m.val < w + t then f ⟨m.val - (w + 1), by omega⟩
            else false
          else
            if ∀ r, f r = false then decide (m = idxQ ⟨0, ht⟩)
            else if hm : 2 * w + t + 1 ≤ m.val ∧ m.val < 2 * w + 2 * t then f ⟨m.val - (2 * w + t + 1), by omega⟩
            else false
      have henc_inj : Function.Injective encBoth := by
        intro o1 o2 heq
        rcases o1 with _ | ⟨s1, f1⟩ <;> rcases o2 with _ | ⟨s2, f2⟩
        · rfl
        · exfalso
          cases s2
          · by_cases hf : ∀ r, f2 r = false
            · have := congrFun heq (idxQ ⟨0, ht⟩); simp [encBoth, hf] at this
            · push_neg at hf; obtain ⟨r, hr⟩ := hf
              have hrt : f2 r = true := by cases h : f2 r with | false => exact absurd h hr | true => rfl
              have := congrFun heq (idxQ ⟨r.val + 1, by have := r.2; omega⟩)
              have hin : 2 * w + t + 1 ≤ (idxQ ⟨r.val + 1, by have := r.2; omega⟩).val ∧
                  (idxQ ⟨r.val + 1, by have := r.2; omega⟩).val < 2 * w + 2 * t := by dsimp only [idxQ]; omega
              simp only [encBoth, Bool.false_eq_true, ↓reduceIte, show ¬ ∀ r, f2 r = false from fun h => hr (h r), hin, and_self, ↓reduceDIte] at this
              have hsub : ∀ (p : (idxQ ⟨r.val + 1, by have := r.2; omega⟩).val - (2 * w + t + 1) < t - 1), (⟨(idxQ ⟨r.val + 1, by have := r.2; omega⟩).val - (2 * w + t + 1), p⟩ : Fin (t - 1)) = r := fun _ => Fin.ext (by dsimp only [idxQ]; omega)
              rw [hsub, hrt] at this; simp at this
          · by_cases hf : ∀ r, f2 r = false
            · have := congrFun heq (idxP ⟨0, ht⟩); simp [encBoth, hf] at this
            · push_neg at hf; obtain ⟨r, hr⟩ := hf
              have hrt : f2 r = true := by cases h : f2 r with | false => exact absurd h hr | true => rfl
              have := congrFun heq (idxP ⟨r.val + 1, by have := r.2; omega⟩)
              have hin : w + 1 ≤ (idxP ⟨r.val + 1, by have := r.2; omega⟩).val ∧
                  (idxP ⟨r.val + 1, by have := r.2; omega⟩).val < w + t := by dsimp only [idxP]; omega
              simp only [encBoth, ↓reduceIte, show ¬ ∀ r, f2 r = false from fun h => hr (h r), hin, and_self, ↓reduceDIte] at this
              have hsub : ∀ (p : (idxP ⟨r.val + 1, by have := r.2; omega⟩).val - (w + 1) < t - 1), (⟨(idxP ⟨r.val + 1, by have := r.2; omega⟩).val - (w + 1), p⟩ : Fin (t - 1)) = r := fun _ => Fin.ext (by dsimp only [idxP]; omega)
              rw [hsub, hrt] at this; simp at this
        · exfalso
          exact absurd heq.symm (by
            intro h'
            cases s1
            · by_cases hf : ∀ r, f1 r = false
              · have := congrFun h' (idxQ ⟨0, ht⟩); simp [encBoth, hf] at this
              · push_neg at hf; obtain ⟨r, hr⟩ := hf
                have hrt : f1 r = true := by cases h : f1 r with | false => exact absurd h hr | true => rfl
                have := congrFun h' (idxQ ⟨r.val + 1, by have := r.2; omega⟩)
                have hin : 2 * w + t + 1 ≤ (idxQ ⟨r.val + 1, by have := r.2; omega⟩).val ∧
                    (idxQ ⟨r.val + 1, by have := r.2; omega⟩).val < 2 * w + 2 * t := by dsimp only [idxQ]; omega
                simp only [encBoth, Bool.false_eq_true, ↓reduceIte, show ¬ ∀ r, f1 r = false from fun h => hr (h r), hin, and_self, ↓reduceDIte] at this
                have hsub : ∀ (p : (idxQ ⟨r.val + 1, by have := r.2; omega⟩).val - (2 * w + t + 1) < t - 1), (⟨(idxQ ⟨r.val + 1, by have := r.2; omega⟩).val - (2 * w + t + 1), p⟩ : Fin (t - 1)) = r := fun _ => Fin.ext (by dsimp only [idxQ]; omega)
                rw [hsub, hrt] at this; simp at this
            · by_cases hf : ∀ r, f1 r = false
              · have := congrFun h' (idxP ⟨0, ht⟩); simp [encBoth, hf] at this
              · push_neg at hf; obtain ⟨r, hr⟩ := hf
                have hrt : f1 r = true := by cases h : f1 r with | false => exact absurd h hr | true => rfl
                have := congrFun h' (idxP ⟨r.val + 1, by have := r.2; omega⟩)
                have hin : w + 1 ≤ (idxP ⟨r.val + 1, by have := r.2; omega⟩).val ∧
                    (idxP ⟨r.val + 1, by have := r.2; omega⟩).val < w + t := by dsimp only [idxP]; omega
                simp only [encBoth, ↓reduceIte, show ¬ ∀ r, f1 r = false from fun h => hr (h r), hin, and_self, ↓reduceDIte] at this
                have hsub : ∀ (p : (idxP ⟨r.val + 1, by have := r.2; omega⟩).val - (w + 1) < t - 1), (⟨(idxP ⟨r.val + 1, by have := r.2; omega⟩).val - (w + 1), p⟩ : Fin (t - 1)) = r := fun _ => Fin.ext (by dsimp only [idxP]; omega)
                rw [hsub, hrt] at this; simp at this)
        · have hs : s1 = s2 := by
            by_contra hne
            have hnonzero_side : ∀ (s : Bool) (f : Fin (t - 1) → Bool),
                ∃ m : Fin h, (if s then m.val < w + t else w + t ≤ m.val) ∧ encBoth (some (s, f)) m = true := by
              intro s f
              cases s
              · by_cases hf : ∀ r, f r = false
                · refine ⟨idxQ ⟨0, ht⟩, by simp only [idxQ, Bool.false_eq_true, ↓reduceIte]; omega, ?_⟩; simp [encBoth, hf]
                · push_neg at hf; obtain ⟨r, hr⟩ := hf
                  have hrt : f r = true := by cases h : f r with | false => exact absurd h hr | true => rfl
                  refine ⟨idxQ ⟨r.val + 1, by have := r.2; omega⟩, by simp only [idxQ, Bool.false_eq_true, ↓reduceIte]; omega, ?_⟩
                  have hin : 2 * w + t + 1 ≤ (idxQ ⟨r.val + 1, by have := r.2; omega⟩).val ∧
                      (idxQ ⟨r.val + 1, by have := r.2; omega⟩).val < 2 * w + 2 * t := by dsimp only [idxQ]; omega
                  simp only [encBoth, Bool.false_eq_true, ↓reduceIte, show ¬ ∀ r, f r = false from fun h => hr (h r), hin, and_self, ↓reduceDIte]
                  have hsub : ∀ (p : (idxQ ⟨r.val + 1, by have := r.2; omega⟩).val - (2 * w + t + 1) < t - 1), (⟨(idxQ ⟨r.val + 1, by have := r.2; omega⟩).val - (2 * w + t + 1), p⟩ : Fin (t - 1)) = r := fun _ => Fin.ext (by dsimp only [idxQ]; omega)
                  rw [hsub, hrt]
              · by_cases hf : ∀ r, f r = false
                · refine ⟨idxP ⟨0, ht⟩, by simp only [idxP, ↓reduceIte]; omega, ?_⟩; simp [encBoth, hf]
                · push_neg at hf; obtain ⟨r, hr⟩ := hf
                  have hrt : f r = true := by cases h : f r with | false => exact absurd h hr | true => rfl
                  refine ⟨idxP ⟨r.val + 1, by have := r.2; omega⟩, by simp only [idxP, ↓reduceIte]; have := r.2; omega, ?_⟩
                  have hin : w + 1 ≤ (idxP ⟨r.val + 1, by have := r.2; omega⟩).val ∧
                      (idxP ⟨r.val + 1, by have := r.2; omega⟩).val < w + t := by dsimp only [idxP]; omega
                  simp only [encBoth, ↓reduceIte, show ¬ ∀ r, f r = false from fun h => hr (h r), hin, and_self, ↓reduceDIte]
                  have hsub : ∀ (p : (idxP ⟨r.val + 1, by have := r.2; omega⟩).val - (w + 1) < t - 1), (⟨(idxP ⟨r.val + 1, by have := r.2; omega⟩).val - (w + 1), p⟩ : Fin (t - 1)) = r := fun _ => Fin.ext (by dsimp only [idxP]; omega)
                  rw [hsub, hrt]
            obtain ⟨m, hm, hm1⟩ := hnonzero_side s1 f1
            have hm2 : encBoth (some (s2, f2)) m = true := by rw [← heq]; exact hm1
            cases s1 <;> cases s2
            · exact hne rfl
            · simp only [Bool.false_eq_true, ↓reduceIte] at hm
              simp only [encBoth, ↓reduceIte] at hm2
              split_ifs at hm2 with hf hin
              · simp only [decide_eq_true_eq] at hm2; subst hm2; dsimp only [idxP] at hm; omega
              · omega
            · simp only [↓reduceIte] at hm
              simp only [encBoth, Bool.false_eq_true, ↓reduceIte] at hm2
              split_ifs at hm2 with hf hin
              · simp only [decide_eq_true_eq] at hm2; subst hm2; dsimp only [idxQ] at hm; omega
              · omega
            · exact hne rfl
          subst hs
          refine congrArg some (Prod.ext rfl ?_)
          funext r; dsimp only; have hr := r.2
          cases s1
          · by_cases hf1 : ∀ r', f1 r' = false <;> by_cases hf2 : ∀ r', f2 r' = false
            · rw [hf1 r, hf2 r]
            · exfalso; have := congrFun heq (idxQ ⟨0, ht⟩)
              have hnot : ¬ (2 * w + t + 1 ≤ (idxQ ⟨0, ht⟩).val ∧ (idxQ ⟨0, ht⟩).val < 2 * w + 2 * t) := by dsimp only [idxQ]; omega
              simp only [encBoth, Bool.false_eq_true, ↓reduceIte] at this
              rw [if_pos hf1, if_neg hf2, dif_neg hnot] at this
              simp at this
            · exfalso; have := congrFun heq (idxQ ⟨0, ht⟩)
              have hnot : ¬ (2 * w + t + 1 ≤ (idxQ ⟨0, ht⟩).val ∧ (idxQ ⟨0, ht⟩).val < 2 * w + 2 * t) := by dsimp only [idxQ]; omega
              simp only [encBoth, Bool.false_eq_true, ↓reduceIte] at this
              rw [if_neg hf1, if_pos hf2, dif_neg hnot] at this
              simp at this
            · have := congrFun heq (idxQ ⟨r.val + 1, by omega⟩)
              have hin : 2 * w + t + 1 ≤ (idxQ ⟨r.val + 1, by omega⟩).val ∧
                  (idxQ ⟨r.val + 1, by omega⟩).val < 2 * w + 2 * t := by dsimp only [idxQ]; omega
              simp only [encBoth, Bool.false_eq_true, ↓reduceIte, hf1, hf2, hin, and_self, ↓reduceDIte] at this
              have hsub : ∀ (p : (idxQ ⟨r.val + 1, by omega⟩).val - (2 * w + t + 1) < t - 1), (⟨(idxQ ⟨r.val + 1, by omega⟩).val - (2 * w + t + 1), p⟩ : Fin (t - 1)) = r := fun _ => Fin.ext (by dsimp only [idxQ]; omega)
              rwa [hsub] at this
          · by_cases hf1 : ∀ r', f1 r' = false <;> by_cases hf2 : ∀ r', f2 r' = false
            · rw [hf1 r, hf2 r]
            · exfalso; have := congrFun heq (idxP ⟨0, ht⟩)
              have hnot : ¬ (w + 1 ≤ (idxP ⟨0, ht⟩).val ∧ (idxP ⟨0, ht⟩).val < w + t) := by dsimp only [idxP]; omega
              simp only [encBoth, ↓reduceIte] at this
              rw [if_pos hf1, if_neg hf2, dif_neg hnot] at this
              simp at this
            · exfalso; have := congrFun heq (idxP ⟨0, ht⟩)
              have hnot : ¬ (w + 1 ≤ (idxP ⟨0, ht⟩).val ∧ (idxP ⟨0, ht⟩).val < w + t) := by dsimp only [idxP]; omega
              simp only [encBoth, ↓reduceIte] at this
              rw [if_neg hf1, if_pos hf2, dif_neg hnot] at this
              simp at this
            · have := congrFun heq (idxP ⟨r.val + 1, by omega⟩)
              have hin : w + 1 ≤ (idxP ⟨r.val + 1, by omega⟩).val ∧
                  (idxP ⟨r.val + 1, by omega⟩).val < w + t := by dsimp only [idxP]; omega
              simp only [encBoth, ↓reduceIte, hf1, hf2, hin, and_self, ↓reduceDIte] at this
              have hsub : ∀ (p : (idxP ⟨r.val + 1, by omega⟩).val - (w + 1) < t - 1), (⟨(idxP ⟨r.val + 1, by omega⟩).val - (w + 1), p⟩ : Fin (t - 1)) = r := fun _ => Fin.ext (by dsimp only [idxP]; omega)
              rwa [hsub] at this
      have himg : Finset.univ.image encBoth = sols F x := by
        ext a
        simp only [Finset.mem_image, sols, Finset.mem_filter, Finset.mem_univ, true_and, hsat_iff]
        constructor
        · rintro ⟨o, rfl⟩
          rcases o with _ | ⟨s, f⟩
          · refine ⟨fun _ h => by simp at h, fun _ _ => hL, fun _ h => by simp at h, fun _ _ => hR,
              fun h => by simp at h, fun h => by simp at h, fun _ _ _ _ h => by simp at h⟩
          · cases s
            · refine ⟨fun i h => ?_, fun k _ => hL, fun i h => ?_, fun k _ => hR, fun hp0 => ?_, fun hq0 => ?_, fun l r hl hr hal => ?_⟩
              · exfalso; simp only [encBoth, Bool.false_eq_true, ↓reduceIte] at h
                split_ifs at h with hf hin
                · simp only [decide_eq_true_eq] at h; have hv := congrArg Fin.val h; dsimp only [idxU, idxQ] at hv; have := i.2; omega
                · dsimp only [idxU] at hin; have := i.2; omega
              · exfalso; simp only [encBoth, Bool.false_eq_true, ↓reduceIte] at h
                split_ifs at h with hf hin
                · simp only [decide_eq_true_eq] at h; have hv := congrArg Fin.val h; dsimp only [idxV, idxQ] at hv; have := i.2; omega
                · dsimp only [idxV] at hin; have := i.2; omega
              · exfalso; simp only [encBoth, Bool.false_eq_true, ↓reduceIte] at hp0
                split_ifs at hp0 with hf hin
                · simp only [decide_eq_true_eq] at hp0; have hv := congrArg Fin.val hp0; dsimp only [idxP, idxQ] at hv; omega
                · dsimp only [idxP] at hin; omega
              · by_cases hf : ∀ r, f r = false
                · refine ⟨fun k hk => ?_, fun i => ?_⟩
                  · simp only [encBoth, Bool.false_eq_true, ↓reduceIte]; rw [if_pos hf]; simp only [decide_eq_false_iff_not]
                    intro hc; have hv := congrArg Fin.val hc; dsimp only [idxQ] at hv; omega
                  · simp only [encBoth, Bool.false_eq_true, ↓reduceIte]; rw [if_pos hf]; simp only [decide_eq_false_iff_not]
                    intro hc; have hv := congrArg Fin.val hc; dsimp only [idxV, idxQ] at hv; have := i.2; omega
                · exfalso
                  have hnot : ¬ (2 * w + t + 1 ≤ (idxQ ⟨0, ht⟩).val ∧ (idxQ ⟨0, ht⟩).val < 2 * w + 2 * t) := by
                    dsimp only [idxQ]; omega
                  simp only [encBoth, Bool.false_eq_true, ↓reduceIte] at hq0
                  rw [if_neg hf, dif_neg hnot] at hq0
                  cases hq0
              · exfalso; simp only [encBoth, Bool.false_eq_true, ↓reduceIte] at hal
                split_ifs at hal with hf hin
                · simp only [decide_eq_true_eq] at hal; subst hal; dsimp only [idxQ] at hl; omega
                · omega
            · refine ⟨fun i h => ?_, fun k _ => hL, fun i h => ?_, fun k _ => hR, fun hp0 => ?_, fun hq0 => ?_, fun l r hl hr hal => ?_⟩
              · exfalso; simp only [encBoth, ↓reduceIte] at h
                split_ifs at h with hf hin
                · simp only [decide_eq_true_eq] at h; have hv := congrArg Fin.val h; dsimp only [idxU, idxP] at hv; have := i.2; omega
                · dsimp only [idxU] at hin; have := i.2; omega
              · exfalso; simp only [encBoth, ↓reduceIte] at h
                split_ifs at h with hf hin
                · simp only [decide_eq_true_eq] at h; have hv := congrArg Fin.val h; dsimp only [idxV, idxP] at hv; have := i.2; omega
                · dsimp only [idxV] at hin; omega
              · by_cases hf : ∀ r, f r = false
                · refine ⟨fun k hk => ?_, fun i => ?_⟩
                  · simp only [encBoth, ↓reduceIte]; rw [if_pos hf]; simp only [decide_eq_false_iff_not]
                    intro hc; have hv := congrArg Fin.val hc; dsimp only [idxP] at hv; omega
                  · simp only [encBoth, ↓reduceIte]; rw [if_pos hf]; simp only [decide_eq_false_iff_not]
                    intro hc; have hv := congrArg Fin.val hc; dsimp only [idxU, idxP] at hv; have := i.2; omega
                · exfalso
                  have hnot : ¬ (w + 1 ≤ (idxP ⟨0, ht⟩).val ∧ (idxP ⟨0, ht⟩).val < w + t) := by
                    dsimp only [idxP]; omega
                  simp only [encBoth, ↓reduceIte] at hp0
                  rw [if_neg hf, dif_neg hnot] at hp0
                  cases hp0
              · exfalso; simp only [encBoth, ↓reduceIte] at hq0
                split_ifs at hq0 with hf hin
                · simp only [decide_eq_true_eq] at hq0; have hv := congrArg Fin.val hq0; dsimp only [idxQ, idxP] at hv; omega
                · dsimp only [idxQ] at hin; omega
              · simp only [encBoth, ↓reduceIte]
                split_ifs with hf hin
                · simp only [decide_eq_false_iff_not]; intro hc; subst hc; dsimp only [idxP] at hr; omega
                · omega
                · rfl
        · rintro ⟨hU, _, hV, _, hp0, hq0, hLR⟩
          have hU0 : ∀ i, a (idxU i) = false := fun i => by
            cases hval : a (idxU i)
            · rfl
            · have := (hU i hval).2.1; rw [hR i] at this; simp at this
          have hV0 : ∀ i, a (idxV i) = false := fun i => by
            cases hval : a (idxV i)
            · rfl
            · have := (hV i hval).2.1; rw [hL i] at this; simp at this
          by_cases hP_zero : ∀ k : Fin t, a (idxP k) = false
          · by_cases hQ_zero : ∀ k : Fin t, a (idxQ k) = false
            · refine ⟨none, ?_⟩
              exact ((hall_zero_iff a).mp ⟨hU0, hP_zero, hV0, hQ_zero⟩).symm
            · refine ⟨some (false, fun r => a (idxQ ⟨r.val + 1, by have := r.2; omega⟩)), ?_⟩
              funext m; have hm := m.2
              simp only [encBoth, Bool.false_eq_true, ↓reduceIte]
              by_cases hf : ∀ r : Fin (t - 1), a (idxQ ⟨r.val + 1, by have := r.2; omega⟩) = false
              · rw [if_pos hf]
                have haq0 : a (idxQ ⟨0, ht⟩) = true := by
                  by_contra hne
                  have hf0 : a (idxQ ⟨0, ht⟩) = false := Bool.eq_false_iff.mpr hne
                  apply hQ_zero; intro k
                  by_cases hk0 : k.val = 0
                  · rw [show k = ⟨0, ht⟩ from Fin.ext hk0]; exact hf0
                  · have := hf ⟨k.val - 1, by have := k.2; omega⟩
                    rwa [show (⟨k.val - 1 + 1, _⟩ : Fin t) = k from Fin.ext (by dsimp only; omega)] at this
                by_cases hm0 : m = idxQ ⟨0, ht⟩
                · subst hm0; simp [haq0]
                · simp only [hm0, decide_false]
                  by_cases c1 : m.val < w
                  · exact (hU0 ⟨m.val, c1⟩).symm
                  · by_cases c2 : m.val < w + t
                    · have := hP_zero ⟨m.val - w, by omega⟩
                      rw [show idxP ⟨m.val - w, by omega⟩ = m from Fin.ext (by dsimp only [idxP]; omega)] at this
                      exact this.symm
                    · by_cases c3 : m.val < 2 * w + t
                      · have := hV0 ⟨m.val - (w + t), by omega⟩
                        rw [show idxV ⟨m.val - (w + t), by omega⟩ = m from Fin.ext (by dsimp only [idxV]; omega)] at this
                        exact this.symm
                      · let kk : Fin t := ⟨m.val - (2 * w + t), by omega⟩
                        have hmk : idxQ kk = m := Fin.ext (by dsimp only [idxQ, kk]; omega)
                        have hkpos : 0 < kk.val := by
                          by_contra hk0; apply hm0; rw [← hmk]; congr 1; exact Fin.ext (by dsimp only [kk] at hk0 ⊢; omega)
                        rw [← hmk]; exact ((hq0 haq0).1 kk hkpos).symm
              · rw [if_neg hf]
                by_cases hin : 2 * w + t + 1 ≤ m.val ∧ m.val < 2 * w + 2 * t
                · simp only [hin, ↓reduceDIte]; exact congrArg a (Fin.ext (by dsimp only [idxQ]; omega))
                · simp only [hin, ↓reduceDIte]
                  by_cases c1 : m.val < w
                  · exact (hU0 ⟨m.val, c1⟩).symm
                  · by_cases c2 : m.val < w + t
                    · have := hP_zero ⟨m.val - w, by omega⟩
                      rw [show idxP ⟨m.val - w, by omega⟩ = m from Fin.ext (by dsimp only [idxP]; omega)] at this
                      exact this.symm
                    · by_cases c3 : m.val < 2 * w + t
                      · have := hV0 ⟨m.val - (w + t), by omega⟩
                        rw [show idxV ⟨m.val - (w + t), by omega⟩ = m from Fin.ext (by dsimp only [idxV]; omega)] at this
                        exact this.symm
                      · have hm0 : m = idxQ ⟨0, ht⟩ := Fin.ext (by dsimp only [idxQ]; omega)
                        rw [hm0]; cases hval : a (idxQ ⟨0, ht⟩)
                        · rfl
                        · exfalso; apply hf; intro r; exact (hq0 hval).1 ⟨r.val + 1, by have := r.2; omega⟩ (Nat.succ_pos _)
          · push_neg at hP_zero; obtain ⟨k0, hk0⟩ := hP_zero
            have hk0t : a (idxP k0) = true := by cases h : a (idxP k0) with | false => exact absurd h hk0 | true => rfl
            have hQ_zero : ∀ k : Fin t, a (idxQ k) = false := fun k =>
              hLR (idxP k0) (idxQ k) (by dsimp only [idxP]; have := k0.2; omega) (by dsimp only [idxQ]; omega) hk0t
            refine ⟨some (true, fun r => a (idxP ⟨r.val + 1, by have := r.2; omega⟩)), ?_⟩
            funext m; have hm := m.2
            simp only [encBoth, ↓reduceIte]
            by_cases hf : ∀ r : Fin (t - 1), a (idxP ⟨r.val + 1, by have := r.2; omega⟩) = false
            · rw [if_pos hf]
              have hap0 : a (idxP ⟨0, ht⟩) = true := by
                by_cases h0 : k0.val = 0
                · rwa [show k0 = ⟨0, ht⟩ from Fin.ext h0] at hk0t
                · have := hf ⟨k0.val - 1, by have := k0.2; omega⟩
                  rw [show (⟨k0.val - 1 + 1, _⟩ : Fin t) = k0 from Fin.ext (by dsimp only; omega), hk0t] at this
                  simp at this
              by_cases hm0 : m = idxP ⟨0, ht⟩
              · subst hm0; simp [hap0]
              · simp only [hm0, decide_false]
                by_cases c1 : m.val < w
                · exact (hU0 ⟨m.val, c1⟩).symm
                · by_cases c2 : m.val < w + t
                  · let kk : Fin t := ⟨m.val - w, by omega⟩
                    have hmk : idxP kk = m := Fin.ext (by dsimp only [idxP, kk]; omega)
                    have hkpos : 0 < kk.val := by
                      by_contra h0; apply hm0; rw [← hmk]; congr 1; exact Fin.ext (by dsimp only [kk] at h0 ⊢; omega)
                    rw [← hmk]; exact ((hp0 hap0).1 kk hkpos).symm
                  · by_cases c3 : m.val < 2 * w + t
                    · have := hV0 ⟨m.val - (w + t), by omega⟩
                      rw [show idxV ⟨m.val - (w + t), by omega⟩ = m from Fin.ext (by dsimp only [idxV]; omega)] at this
                      exact this.symm
                    · have := hQ_zero ⟨m.val - (2 * w + t), by omega⟩
                      rw [show idxQ ⟨m.val - (2 * w + t), by omega⟩ = m from Fin.ext (by dsimp only [idxQ]; omega)] at this
                      exact this.symm
            · rw [if_neg hf]
              by_cases hin : w + 1 ≤ m.val ∧ m.val < w + t
              · simp only [hin, ↓reduceDIte]; exact congrArg a (Fin.ext (by dsimp only [idxP]; omega))
              · simp only [hin, ↓reduceDIte]
                by_cases c1 : m.val < w
                · exact (hU0 ⟨m.val, c1⟩).symm
                · by_cases c2 : m.val < w + t
                  · have hm0 : m = idxP ⟨0, ht⟩ := Fin.ext (by dsimp only [idxP]; omega)
                    rw [hm0]; cases hval : a (idxP ⟨0, ht⟩)
                    · rfl
                    · exfalso; apply hf; intro r; exact (hp0 hval).1 ⟨r.val + 1, by have := r.2; omega⟩ (Nat.succ_pos _)
                  · by_cases c3 : m.val < 2 * w + t
                    · have := hV0 ⟨m.val - (w + t), by omega⟩
                      rw [show idxV ⟨m.val - (w + t), by omega⟩ = m from Fin.ext (by dsimp only [idxV]; omega)] at this
                      exact this.symm
                    · have := hQ_zero ⟨m.val - (2 * w + t), by omega⟩
                      rw [show idxQ ⟨m.val - (2 * w + t), by omega⟩ = m from Fin.ext (by dsimp only [idxQ]; omega)] at this
                      exact this.symm
      rw [← himg, Finset.card_image_of_injective _ henc_inj, Finset.card_univ, Fintype.card_option,
          Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [← pow_succ', show t - 1 + 1 = t by omega]
    · -- Case (allL, ¬allR): unique i0 in U, all V/Q = 0
      obtain ⟨i0, ⟨hxi0, hprev0⟩, huniq⟩ := hfirst_false true hR
      have hsol_eq : sols F x = Finset.univ.filter (fun a =>
          (∀ i, i ≠ i0 → a (idxU i) = false) ∧ (∀ i, a (idxV i) = false) ∧ (∀ k, a (idxQ k) = false) ∧
          (a (idxP ⟨0, ht⟩) = true → (∀ k : Fin t, 0 < k.val → a (idxP k) = false) ∧ a (idxU i0) = false)) := by
        ext a; simp only [sols, Finset.mem_filter, Finset.mem_univ, true_and, hsat_iff]
        constructor
        · rintro ⟨hU, _, hV, hQ, hp0, _, _⟩
          refine ⟨fun i hne => ?_, fun i => ?_, fun k => ?_, fun hp => ⟨(hp0 hp).1, (hp0 hp).2 i0⟩⟩
          · cases hval : a (idxU i)
            · rfl
            · exact absurd (huniq i (hU i hval).2) hne
          · cases hval : a (idxV i)
            · rfl
            · exact absurd (hV i hval).1 hR
          · cases hval : a (idxQ k)
            · rfl
            · exact absurd (hQ k hval) hR
        · rintro ⟨hU, hV, hQ, hp0⟩
          refine ⟨fun i hui => ?_, fun _ _ => hL, fun i hvi => by rw [hV i] at hvi; simp at hvi,
            fun k hqk => by rw [hQ k] at hqk; simp at hqk,
            fun hp => ⟨(hp0 hp).1, fun i => if hii : i = i0 then hii ▸ (hp0 hp).2 else hU i hii⟩,
            fun hq => by rw [hQ ⟨0, ht⟩] at hq; simp at hq,
            fun l r hl hr _ => ?_⟩
          · by_cases hii : i = i0
            · subst hii; exact ⟨hL, hxi0, hprev0⟩
            · rw [hU i hii] at hui; simp at hui
          · have hrm := r.2
            by_cases c3 : r.val < 2 * w + t
            · have := hV ⟨r.val - (w + t), by omega⟩
              rwa [show idxV ⟨r.val - (w + t), by omega⟩ = r from Fin.ext (by dsimp only [idxV]; omega)] at this
            · have := hQ ⟨r.val - (2 * w + t), by omega⟩
              rwa [show idxQ ⟨r.val - (2 * w + t), by omega⟩ = r from Fin.ext (by dsimp only [idxQ]; omega)] at this
      rw [hsol_eq]
      simpa using hcount_one_side true i0
  · by_cases hR : allR
    · -- Case (¬allL, allR): symmetric
      have hex : ∃ side : Bool, ∀ i : Fin w, x (side, i) = true := ⟨true, hR⟩
      rw [if_pos hex]
      obtain ⟨i0, ⟨hxi0, hprev0⟩, huniq⟩ := hfirst_false false hL
      have hsol_eq : sols F x = Finset.univ.filter (fun a =>
          (∀ i, i ≠ i0 → a (idxV i) = false) ∧ (∀ i, a (idxU i) = false) ∧ (∀ k, a (idxP k) = false) ∧
          (a (idxQ ⟨0, ht⟩) = true → (∀ k : Fin t, 0 < k.val → a (idxQ k) = false) ∧ a (idxV i0) = false)) := by
        ext a; simp only [sols, Finset.mem_filter, Finset.mem_univ, true_and, hsat_iff]
        constructor
        · rintro ⟨hU, hP, hV, _, _, hq0, _⟩
          refine ⟨fun i hne => ?_, fun i => ?_, fun k => ?_, fun hq => ⟨(hq0 hq).1, (hq0 hq).2 i0⟩⟩
          · cases hval : a (idxV i)
            · rfl
            · exact absurd (huniq i (hV i hval).2) hne
          · cases hval : a (idxU i)
            · rfl
            · exact absurd (hU i hval).1 hL
          · cases hval : a (idxP k)
            · rfl
            · exact absurd (hP k hval) hL
        · rintro ⟨hV, hU, hP, hq0⟩
          refine ⟨fun i hui => by rw [hU i] at hui; simp at hui,
            fun k hpk => by rw [hP k] at hpk; simp at hpk,
            fun i hvi => ?_, fun _ _ => hR,
            fun hp => by rw [hP ⟨0, ht⟩] at hp; simp at hp,
            fun hq => ⟨(hq0 hq).1, fun i => if hii : i = i0 then hii ▸ (hq0 hq).2 else hV i hii⟩,
            fun l r hl _ hal => ?_⟩
          · by_cases hii : i = i0
            · subst hii; exact ⟨hR, hxi0, hprev0⟩
            · rw [hV i hii] at hvi; simp at hvi
          · exfalso
            by_cases c1 : l.val < w
            · have := hU ⟨l.val, c1⟩; rw [show idxU ⟨l.val, c1⟩ = l from Fin.ext rfl] at this; rw [this] at hal; simp at hal
            · have := hP ⟨l.val - w, by omega⟩
              rw [show idxP ⟨l.val - w, by omega⟩ = l from Fin.ext (by dsimp only [idxP]; omega)] at this
              rw [this] at hal; simp at hal
      rw [hsol_eq]
      simpa using hcount_one_side false i0
    · -- Case (¬allL, ¬allR): only all-false!
      have hno : ¬ ∃ side : Bool, ∀ i : Fin w, x (side, i) = true := by
        rintro ⟨_ | _, hs⟩
        · exact hL hs
        · exact hR hs
      rw [if_neg hno]
      have hsol_eq : sols F x = {fun _ => false} := by
        ext a; simp only [sols, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hsat_iff]
        constructor
        · rintro ⟨hU, hP, hV, hQ, _, _, _⟩
          refine (hall_zero_iff a).mp ⟨fun i => ?_, fun k => ?_, fun i => ?_, fun k => ?_⟩
          · cases h : a (idxU i)
            · rfl
            · exact absurd (hU i h).1 hL
          · cases h : a (idxP k)
            · rfl
            · exact absurd (hP k h) hL
          · cases h : a (idxV i)
            · rfl
            · exact absurd (hV i h).1 hR
          · cases h : a (idxQ k)
            · rfl
            · exact absurd (hQ k h) hR
        · rintro rfl
          exact ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h,
            fun _ h => by simp at h, fun h => by simp at h, fun h => by simp at h,
            fun _ _ _ _ h => by simp at h⟩
      rw [hsol_eq, Finset.card_singleton]

/-! ### Part 2: 2-SAT Implication Closure & Lower Bound 2*(w + t) ≤ h -/

private def impF {w h : Nat} (F : Finset (Clause w h)) (l1 l2 : Lit w h) : Prop :=
  (l1, negLit l2) ∈ F ∨ (negLit l2, l1) ∈ F

private lemma impF_contra {w h : Nat} (F : Finset (Clause w h)) {l1 l2 : Lit w h}
    (h1 : impF F l1 l2) : impF F (negLit l2) (negLit l1) := by
  rw [impF, negLit_negLit]
  exact h1.symm

private lemma reach_contra {w h : Nat} (F : Finset (Clause w h)) {l1 l2 : Lit w h}
    (hr : Relation.ReflTransGen (impF F) l1 l2) :
    Relation.ReflTransGen (impF F) (negLit l2) (negLit l1) := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (impF_contra F hstep) ih

private lemma reach_sound {w h : Nat} (F : Finset (Clause w h)) (x : Inp w → Bool) (a : Fin h → Bool)
    (hsat : satF F x a) {l1 l2 : Lit w h} (hr : Relation.ReflTransGen (impF F) l1 l2)
    (h1 : evalLit x a l1 = true) : evalLit x a l2 = true := by
  rw [satF_iff_eval] at hsat
  induction hr with
  | refl => exact h1
  | @tail mid dst _ hstep ih =>
    have hmid := ih
    rcases hstep with hc | hc
    · have hnot := hsat _ hc
      by_cases hd : evalLit x a dst = true
      · exact hd
      · have hdf : evalLit x a dst = false := Bool.eq_false_iff.mpr hd
        exact absurd ⟨hmid, by rw [evalLit_neg, hdf]; rfl⟩ hnot
    · have hnot := hsat _ hc
      by_cases hd : evalLit x a dst = true
      · exact hd
      · have hdf : evalLit x a dst = false := Bool.eq_false_iff.mpr hd
        exact absurd ⟨by rw [evalLit_neg, hdf]; rfl, hmid⟩ hnot

private lemma sat_extend {w h : Nat} (F : Finset (Clause w h)) (x : Inp w → Bool)
    (hne : (sols F x).Nonempty)
    (T : Finset (Lit w h))
    (hinp : ∀ i : Inp w, (Sum.inl i, x i) ∈ T)
    (hclosed : ∀ l1 l2, l1 ∈ T → Relation.ReflTransGen (impF F) l1 l2 → l2 ∈ T)
    (hcons : ∀ l ∈ T, negLit l ∉ T) :
    ∃ a : Fin h → Bool, satF F x a ∧ ∀ l ∈ T, evalLit x a l = true := by
  let unass (S : Finset (Lit w h)) : Finset (Fin h) :=
    Finset.univ.filter (fun k => (Sum.inr k, true) ∉ S ∧ (Sum.inr k, false) ∉ S)
  suffices ∀ n (S : Finset (Lit w h)), (unass S).card = n →
      (∀ i : Inp w, (Sum.inl i, x i) ∈ S) →
      (∀ l1 l2, l1 ∈ S → Relation.ReflTransGen (impF F) l1 l2 → l2 ∈ S) →
      (∀ l ∈ S, negLit l ∉ S) →
      ∃ a : Fin h → Bool, satF F x a ∧ ∀ l ∈ S, evalLit x a l = true by
    exact this (unass T).card T rfl hinp hclosed hcons
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hS_inp hS_cl hS_cons
    by_cases h0 : n = 0
    · subst h0
      have hall : ∀ k : Fin h, (Sum.inr k, true) ∈ S ∨ (Sum.inr k, false) ∈ S := by
        intro k
        by_contra hnot
        push_neg at hnot
        have hk : k ∈ unass S := by simp [unass, hnot]
        have hpos : 0 < (unass S).card := Finset.card_pos.mpr ⟨k, hk⟩
        omega
      let a : Fin h → Bool := fun k => decide ((Sum.inr k, true) ∈ S)
      have heval : ∀ l : Lit w h, evalLit x a l = true ↔ l ∈ S := by
        rintro ⟨i | k, b⟩
        · simp only [evalLit_true_iff, Sum.elim_inl]
          constructor
          · intro hb; subst hb; exact hS_inp i
          · intro hmem
            by_contra hne_b
            have hneg : negLit ((Sum.inl i, x i) : Lit w h) = (Sum.inl i, b) := by
              simp only [negLit]; exact Prod.ext rfl (by cases hx : x i <;> cases b <;> simp [hx] at hne_b ⊢)
            exact hS_cons _ (hS_inp i) (hneg ▸ hmem)
        · simp only [evalLit_true_iff, Sum.elim_inr, a]
          cases b
          · simp only [decide_eq_false_iff_not]
            constructor
            · intro hnt; exact (hall k).resolve_left hnt
            · intro hf ht; exact hS_cons (Sum.inr k, true) ht hf
          · simp only [decide_eq_true_eq]
      refine ⟨a, ?_, fun l hl => (heval l).mpr hl⟩
      rw [satF_iff_eval]
      intro c hc ⟨h1, h2⟩
      have hm1 : c.1 ∈ S := (heval c.1).mp h1
      have hm2 : c.2 ∈ S := (heval c.2).mp h2
      have himp : impF F c.1 (negLit c.2) := Or.inl (by rw [negLit_negLit]; exact hc)
      have hneg2 : negLit c.2 ∈ S := hS_cl c.1 (negLit c.2) hm1 (Relation.ReflTransGen.single himp)
      exact hS_cons c.2 hm2 hneg2
    · have hpos : 0 < (unass S).card := by omega
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
      simp only [unass, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      obtain ⟨a_ex, ha_ex⟩ := hne
      simp only [sols, Finset.mem_filter, Finset.mem_univ, true_and] at ha_ex
      have hno_both : ¬ (Relation.ReflTransGen (impF F) (Sum.inr k, true) (Sum.inr k, false) ∧
          Relation.ReflTransGen (impF F) (Sum.inr k, false) (Sum.inr k, true)) := by
        rintro ⟨h1, h2⟩
        cases hav : a_ex k
        · have := reach_sound F x a_ex ha_ex h2 (by simp [evalLit, hav])
          simp [evalLit, hav] at this
        · have := reach_sound F x a_ex ha_ex h1 (by simp [evalLit, hav])
          simp [evalLit, hav] at this
      have hex_v : ∃ v : Bool, ¬ Relation.ReflTransGen (impF F) (Sum.inr k, v) (Sum.inr k, !v) := by
        by_cases h1 : Relation.ReflTransGen (impF F) (Sum.inr k, true) (Sum.inr k, false)
        · exact ⟨false, fun h2 => hno_both ⟨h1, h2⟩⟩
        · exact ⟨true, h1⟩
      obtain ⟨v, hv⟩ := hex_v
      let l0 : Lit w h := (Sum.inr k, v)
      let S' : Finset (Lit w h) := S ∪ Finset.univ.filter (Relation.ReflTransGen (impF F) l0)
      have hS'_sub : S ⊆ S' := Finset.subset_union_left
      have hl0_mem : l0 ∈ S' := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩)
      have hS'_cl : ∀ l1 l2, l1 ∈ S' → Relation.ReflTransGen (impF F) l1 l2 → l2 ∈ S' := by
        intro l1 l2 hm1 hr
        rcases Finset.mem_union.mp hm1 with h1 | h1
        · exact Finset.mem_union_left _ (hS_cl l1 l2 h1 hr)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
          exact Finset.mem_union_right _ (by simp [h1.trans hr])
      have hS'_cons : ∀ l ∈ S', negLit l ∉ S' := by
        intro l hl hnl
        rcases Finset.mem_union.mp hl with h1 | h1 <;> rcases Finset.mem_union.mp hnl with h2 | h2
        · exact hS_cons l h1 h2
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
          have hc := reach_contra F h2
          rw [negLit_negLit] at hc
          have hmem := hS_cl l (negLit l0) h1 hc
          cases v <;> simp [l0, negLit] at hmem <;> (first | exact hk.1 hmem | exact hk.2 hmem)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
          have hc := reach_contra F h1
          have hmem := hS_cl (negLit l) (negLit l0) h2 hc
          cases v <;> simp [l0, negLit] at hmem <;> (first | exact hk.1 hmem | exact hk.2 hmem)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          have hc := reach_contra F h2
          rw [negLit_negLit] at hc
          exact hv (h1.trans hc)
      have hunass_lt : (unass S').card < n := by
        rw [← hcard]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun m hm => ?_, fun heq => ?_⟩
        · simp only [unass, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
          exact ⟨fun h => hm.1 (hS'_sub h), fun h => hm.2 (hS'_sub h)⟩
        · have hkm : k ∈ unass S' := by rw [heq]; simp [unass, hk]
          simp only [unass, Finset.mem_filter, Finset.mem_univ, true_and] at hkm
          cases v
          · exact hkm.2 hl0_mem
          · exact hkm.1 hl0_mem
      obtain ⟨a, ha_sat, ha_T⟩ := ih (unass S').card hunass_lt S' rfl
        (fun i => hS'_sub (hS_inp i)) hS'_cl hS'_cons
      exact ⟨a, ha_sat, fun l hl => ha_T l (hS'_sub hl)⟩

private lemma lower_bound {w t h : Nat} (hw : 0 < w) (ht : 0 < t)
    (F : Finset (Clause w h))
    (hspec : ∀ x : Inp w → Bool, (sols F x).card =
      if ∃ side : Bool, ∀ i : Fin w, x (side, i) = true then 2 ^ t + 1 else 1) :
    2 * (w + t) ≤ h := by
  have hne : ∀ x : Inp w → Bool, (sols F x).Nonempty := fun x =>
    Finset.card_pos.mp (by rw [hspec x]; split_ifs; exact Nat.succ_pos _; omega)
  let forced (x : Inp w → Bool) (l : Lit w h) : Prop :=
    (∃ i : Inp w, Relation.ReflTransGen (impF F) (Sum.inl i, x i) l) ∨
    (∃ l0 : Lit w h, Relation.ReflTransGen (impF F) (negLit l0) l0 ∧ Relation.ReflTransGen (impF F) l0 l)
  let Tx (x : Inp w → Bool) : Finset (Lit w h) := Finset.univ.filter (forced x)
  have hTx_sound : ∀ x a, satF F x a → ∀ l ∈ Tx x, evalLit x a l = true := by
    intro x a hsat l hl
    simp only [Tx, Finset.mem_filter, Finset.mem_univ, true_and, forced] at hl
    rcases hl with ⟨i, hr⟩ | ⟨l0, hself, hr⟩
    · exact reach_sound F x a hsat hr (by simp [evalLit])
    · have hl0 : evalLit x a l0 = true := by
        cases hv : evalLit x a l0
        · exfalso
          have := reach_sound F x a hsat hself (by rw [evalLit_neg, hv]; rfl)
          rw [hv] at this; simp at this
        · rfl
      exact reach_sound F x a hsat hr hl0
  have hTx_inp : ∀ x i, (Sum.inl i, x i) ∈ Tx x := fun x i => by
    simp only [Tx, Finset.mem_filter, Finset.mem_univ, true_and, forced]; exact Or.inl ⟨i, Relation.ReflTransGen.refl⟩
  have hTx_cl : ∀ x l1 l2, l1 ∈ Tx x → Relation.ReflTransGen (impF F) l1 l2 → l2 ∈ Tx x := by
    intro x l1 l2 h1 hr
    simp only [Tx, Finset.mem_filter, Finset.mem_univ, true_and, forced] at h1 ⊢
    rcases h1 with ⟨i, h⟩ | ⟨l0, hself, h⟩
    · exact Or.inl ⟨i, h.trans hr⟩
    · exact Or.inr ⟨l0, hself, h.trans hr⟩
  have hTx_cons : ∀ x l, l ∈ Tx x → negLit l ∉ Tx x := by
    intro x l h1 h2
    obtain ⟨a, ha⟩ := hne x
    simp only [sols, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have e1 := hTx_sound x a ha l h1
    have e2 := hTx_sound x a ha (negLit l) h2
    rw [evalLit_neg, e1] at e2; simp at e2
  let Free (x : Inp w → Bool) : Finset (Fin h) :=
    Finset.univ.filter (fun k => (Sum.inr k, true) ∉ Tx x ∧ (Sum.inr k, false) ∉ Tx x)
  have hFree_iff : ∀ x k, k ∈ Free x ↔ ∃ a ∈ sols F x, ∃ b ∈ sols F x, a k ≠ b k := by
    intro x k
    simp only [Free, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hnt, hnf⟩
      have hmk : ∀ v : Bool, ∃ a ∈ sols F x, a k = v := by
        intro v
        let l0 : Lit w h := (Sum.inr k, v)
        have hno_self : ¬ Relation.ReflTransGen (impF F) l0 (negLit l0) := by
          intro hself
          have hmem : negLit l0 ∈ Tx x := by
            simp only [Tx, Finset.mem_filter, Finset.mem_univ, true_and, forced]
            exact Or.inr ⟨negLit l0, by rw [negLit_negLit]; exact hself, Relation.ReflTransGen.refl⟩
          cases v
          · exact hnt hmem
          · exact hnf hmem
        let T' := Tx x ∪ Finset.univ.filter (Relation.ReflTransGen (impF F) l0)
        have hT'_cl : ∀ l1 l2, l1 ∈ T' → Relation.ReflTransGen (impF F) l1 l2 → l2 ∈ T' := by
          intro l1 l2 hm1 hr
          rcases Finset.mem_union.mp hm1 with h1 | h1
          · exact Finset.mem_union_left _ (hTx_cl x l1 l2 h1 hr)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
            exact Finset.mem_union_right _ (by simp [h1.trans hr])
        have hT'_cons : ∀ l ∈ T', negLit l ∉ T' := by
          intro l hl hnl
          rcases Finset.mem_union.mp hl with h1 | h1 <;> rcases Finset.mem_union.mp hnl with h2 | h2
          · exact hTx_cons x l h1 h2
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
            have hc := reach_contra F h2; rw [negLit_negLit] at hc
            have hmem := hTx_cl x l (negLit l0) h1 hc
            cases v <;> simp [l0, negLit] at hmem <;> (first | exact hnt hmem | exact hnf hmem)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
            have hc := reach_contra F h1
            have hmem := hTx_cl x (negLit l) (negLit l0) h2 hc
            cases v <;> simp [l0, negLit] at hmem <;> (first | exact hnt hmem | exact hnf hmem)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            have hc := reach_contra F h2; rw [negLit_negLit] at hc
            exact hno_self (h1.trans hc)
        obtain ⟨a, ha_sat, ha_T⟩ := sat_extend F x (hne x) T'
          (fun i => Finset.mem_union_left _ (hTx_inp x i)) hT'_cl hT'_cons
        have hl0_ev := ha_T l0 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩))
        simp only [evalLit_true_iff, Sum.elim_inr, l0] at hl0_ev
        exact ⟨a, by simp [sols, ha_sat], hl0_ev⟩
      obtain ⟨a, ha, hat⟩ := hmk true
      obtain ⟨b, hb, hbf⟩ := hmk false
      exact ⟨a, ha, b, hb, by rw [hat, hbf]; decide⟩
    · rintro ⟨a, ha, b, hb, hne_k⟩
      simp only [sols, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      constructor <;> intro hmem
      · have ea := hTx_sound x a ha _ hmem
        have eb := hTx_sound x b hb _ hmem
        simp only [evalLit_true_iff, Sum.elim_inr] at ea eb
        exact hne_k (ea.trans eb.symm)
      · have ea := hTx_sound x a ha _ hmem
        have eb := hTx_sound x b hb _ hmem
        simp only [evalLit_true_iff, Sum.elim_inr] at ea eb
        exact hne_k (ea.trans eb.symm)
  -- Define canonical inputs
  let x00 : Inp w → Bool := fun _ => false
  let x11 : Inp w → Bool := fun _ => true
  let xLi (i : Fin w) : Inp w → Bool := fun p => if p.1 then decide (p.2 ≠ i) else true
  let xRj (j : Fin w) : Inp w → Bool := fun p => if p.1 then true else decide (p.2 ≠ j)
  let xNeg (i j : Fin w) : Inp w → Bool := fun p => if p.1 then decide (p.2 ≠ i) else decide (p.2 ≠ j)
  have hcard_x00 : (sols F x00).card = 1 := by
    rw [hspec x00, if_neg]; rintro ⟨_, hs⟩; have := hs ⟨0, hw⟩; simp [x00] at this
  have hcard_x11 : (sols F x11).card = 2 ^ t + 1 := by
    rw [hspec x11, if_pos ⟨false, fun _ => rfl⟩]
  have hcard_xLi : ∀ i, (sols F (xLi i)).card = 2 ^ t + 1 := fun i => by
    rw [hspec (xLi i), if_pos ⟨false, fun _ => rfl⟩]
  have hcard_xRj : ∀ j, (sols F (xRj j)).card = 2 ^ t + 1 := fun j => by
    rw [hspec (xRj j), if_pos ⟨true, fun _ => rfl⟩]
  have hcard_xNeg : ∀ i j, (sols F (xNeg i j)).card = 1 := fun i j => by
    rw [hspec (xNeg i j), if_neg]
    rintro ⟨_ | _, hs⟩
    · have := hs j; simp [xNeg] at this
    · have := hs i; simp [xNeg] at this
  -- Key: if |sols F x| = 1, then Free x = ∅
  have hFree_empty_of_one : ∀ x, (sols F x).card = 1 → Free x = ∅ := by
    intro x hc
    ext k; simp only [Finset.notMem_empty, iff_false]
    rw [hFree_iff]
    rintro ⟨a, ha, b, hb, hne_k⟩
    obtain ⟨c, hce⟩ := Finset.card_eq_one.mp hc
    rw [hce] at ha hb
    simp only [Finset.mem_singleton] at ha hb
    exact hne_k (by rw [ha, hb])
  -- Key: Tx(z) ⊆ Tx(x) ∪ Tx(y) whenever ∀ p, z p = x p ∨ z p = y p!
  have hTx_cover : ∀ x y z : Inp w → Bool, (∀ p, z p = x p ∨ z p = y p) →
      Tx z ⊆ Tx x ∪ Tx y := by
    intro x y z hcov l hl
    simp only [Tx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, forced] at hl ⊢
    rcases hl with ⟨i, hr⟩ | ⟨l0, hself, hr⟩
    · rcases hcov i with hzx | hzy
      · left; exact Or.inl ⟨i, hzx ▸ hr⟩
      · right; exact Or.inl ⟨i, hzy ▸ hr⟩
    · left; exact Or.inr ⟨l0, hself, hr⟩
  have hFree_inter_sub : ∀ x y z : Inp w → Bool, (∀ p, z p = x p ∨ z p = y p) →
      Free x ∩ Free y ⊆ Free z := by
    intro x y z hcov k hk
    simp only [Free, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    have hsub := hTx_cover x y z hcov
    exact ⟨fun h => (Finset.mem_union.mp (hsub h)).elim hk.1.1 hk.2.1,
           fun h => (Finset.mem_union.mp (hsub h)).elim hk.1.2 hk.2.2⟩
  -- Define U_L, U_R and prove Disjoint U_L U_R!
  let UL : Finset (Fin h) := Finset.univ.biUnion Free ∩ Finset.univ.biUnion (fun i => Free (xLi i))
  let UR : Finset (Fin h) := Finset.univ.biUnion (fun j => Free (xRj j))
  have hUL_eq : UL = Finset.univ.biUnion (fun i => Free (xLi i)) := by
    ext k; simp only [UL, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun ⟨i, hi⟩ => ⟨⟨xLi i, hi⟩, ⟨i, hi⟩⟩⟩
  have hDisj_UL_UR : Disjoint UL UR := by
    rw [hUL_eq, Finset.disjoint_left]
    intro k hkL hkR
    simp only [UR, Finset.mem_biUnion, Finset.mem_univ, true_and] at hkL hkR
    obtain ⟨i, hi⟩ := hkL
    obtain ⟨j, hj⟩ := hkR
    have hcov : ∀ p : Inp w, xNeg i j p = xLi i p ∨ xNeg i j p = xRj j p := by
      rintro ⟨_ | _, r⟩
      · right; rfl
      · left; rfl
    have hmem := hFree_inter_sub (xLi i) (xRj j) (xNeg i j) hcov (Finset.mem_inter.mpr ⟨hi, hj⟩)
    rw [hFree_empty_of_one (xNeg i j) (hcard_xNeg i j)] at hmem
    simp at hmem
  -- Define V = variables free at some input, and base vector a00 (unique sol of x00)
  let V : Finset (Fin h) := Finset.univ.biUnion Free
  obtain ⟨a00, ha00_mem⟩ := hne x00
  have ha00_sat : satF F x00 a00 := by simpa [sols] using ha00_mem
  -- Crucial: for any k ∈ V and any x, (inr k, !a00 k) ∉ Tx x!
  have hV_not_opp : ∀ k ∈ V, ∀ x, (Sum.inr k, !a00 k) ∉ Tx x := by
    intro k hkV x hmem
    simp only [V, Finset.mem_biUnion, Finset.mem_univ, true_and] at hkV
    obtain ⟨y, hy⟩ := hkV
    have hk00 : k ∉ Free x00 := by rw [hFree_empty_of_one x00 hcard_x00]; simp
    have h00_mem : (Sum.inr k, a00 k) ∈ Tx x00 := by
      by_contra hnot
      simp only [Free, Finset.mem_filter, Finset.mem_univ, true_and] at hk00
      have hother : (Sum.inr k, !a00 k) ∈ Tx x00 := by
        by_contra hno
        apply hk00
        cases hval : a00 k
        · rw [hval] at hnot hno; exact ⟨hno, hnot⟩
        · rw [hval] at hnot hno; exact ⟨hnot, hno⟩
      have hbad := hTx_sound x00 a00 ha00_sat _ hother
      simp only [evalLit_true_iff, Sum.elim_inr] at hbad
      cases hval : a00 k <;> rw [hval] at hbad <;> simp at hbad
    simp only [Tx, Finset.mem_filter, Finset.mem_univ, true_and, forced] at hmem h00_mem
    rcases hmem with ⟨i, hi⟩ | ⟨l0, hself, hr⟩
    · rcases h00_mem with ⟨j, hj⟩ | ⟨l0, hself, hr⟩
      · by_cases hij : i = j
        · subst hij
          by_cases hxi : x i = false
          · rw [hxi] at hi
            have h1 : (Sum.inr k, !a00 k) ∈ Tx x00 := by
              simp only [Tx, Finset.mem_filter, Finset.mem_univ, true_and, forced]
              exact Or.inl ⟨i, hi⟩
            have h2 : (Sum.inr k, a00 k) ∈ Tx x00 := by
              simp only [Tx, Finset.mem_filter, Finset.mem_univ, true_and, forced]
              exact Or.inl ⟨i, hj⟩
            exact hTx_cons x00 (Sum.inr k, a00 k) h2 h1
          · have hxit : x i = true := by cases h : x i with | false => exact absurd h hxi | true => rfl
            rw [hxit] at hi
            simp only [Free, Finset.mem_filter, Finset.mem_univ, true_and] at hy
            cases hyi : y i
            · have h2 : (Sum.inr k, a00 k) ∈ Tx y := by
                simp only [Tx, Finset.mem_filter, Finset.mem_univ, true_and, forced]
                exact Or.inl ⟨i, by rw [hyi]; exact hj⟩
              cases hv : a00 k with | false => exact hy.2 (hv ▸ h2) | true => exact hy.1 (hv ▸ h2)
            · have h1 : (Sum.inr k, !a00 k) ∈ Tx y := by
                simp only [Tx, Finset.mem_filter, Finset.mem_univ, true_and, forced]
                exact Or.inl ⟨i, by rw [hyi]; exact hi⟩
              cases hv : a00 k with | false => exact hy.1 (by rw [hv] at h1; exact h1) | true => exact hy.2 (by rw [hv] at h1; exact h1)
        · let z : Inp w → Bool := fun p => if p = i then x i else false
          have h1 : (Sum.inr k, !a00 k) ∈ Tx z := by
            simp only [Tx, Finset.mem_filter, Finset.mem_univ, true_and, forced]
            exact Or.inl ⟨i, by simp [z, hi]⟩
          have h2 : (Sum.inr k, a00 k) ∈ Tx z := by
            simp only [Tx, Finset.mem_filter, Finset.mem_univ, true_and, forced]
            exact Or.inl ⟨j, by simpa [z, Ne.symm hij, x00] using hj⟩
          exact hTx_cons z (Sum.inr k, a00 k) h2 h1
      · simp only [Free, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have h2 : (Sum.inr k, a00 k) ∈ Tx y := by
          simp only [Tx, Finset.mem_filter, Finset.mem_univ, true_and, forced]
          exact Or.inr ⟨l0, hself, hr⟩
        cases hv : a00 k with | false => exact hy.2 (hv ▸ h2) | true => exact hy.1 (hv ▸ h2)
    · simp only [Free, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have h1 : (Sum.inr k, !a00 k) ∈ Tx y := by
        simp only [Tx, Finset.mem_filter, Finset.mem_univ, true_and, forced]
        exact Or.inr ⟨l0, hself, hr⟩
      cases hv : a00 k with | false => exact hy.1 (by rw [hv] at h1; exact h1) | true => exact hy.2 (by rw [hv] at h1; exact h1)
  -- Projection lemma: for any x, y, a ∈ sols F x, and W ⊆ V ∩ Free y closed under !a00-implications,
  -- combining a on W with base_y outside W gives an element of sols F y!
  let baseSol (y : Inp w → Bool) : Fin h → Bool := fun k =>
    if k ∈ V then a00 k else (Classical.choose (hne y)) k
  have hproj_sat : ∀ (x y : Inp w → Bool) (a : Fin h → Bool), satF F x a →
      ∀ (W : Finset (Fin h)), W ⊆ V → W ⊆ Free y →
      (∀ k ∈ W, ∀ m ∈ V, Relation.ReflTransGen (impF F) (Sum.inr k, !a00 k) (Sum.inr m, !a00 m) → m ∈ W) →
      satF F y (fun k => if k ∈ W then a k else baseSol y k) := by
    intro x y a hsat_a W hWV hWF hWcl
    let by_wit := Classical.choose (hne y)
    have hby_sat : satF F y by_wit := (Finset.mem_filter.mp (Classical.choose_spec (hne y))).2
    have hnotV_in_Ty : ∀ k, k ∉ V → (Sum.inr k, by_wit k) ∈ Tx y := by
      intro k hkV
      have hnf : k ∉ Free y := fun h => hkV (Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _, h⟩)
      simp only [Free, Finset.mem_filter, Finset.mem_univ, true_and] at hnf
      by_contra hnot
      have hother : (Sum.inr k, !by_wit k) ∈ Tx y := by
        cases hval : by_wit k with | false => exact by_contra (fun h' => hnf ⟨h', by rw [hval] at hnot; exact hnot⟩) | true => exact by_contra (fun h' => hnf ⟨by rw [hval] at hnot; exact hnot, h'⟩)
      have := hTx_sound y by_wit hby_sat _ hother
      simp [evalLit] at this
    let a' : Fin h → Bool := fun k => if k ∈ W then a k else baseSol y k
    rw [satF_iff_eval]
    intro c hc ⟨h1, h2⟩
    -- Helper: if evalLit y a' l = true, then either l = (inr k, !a00 k) with k ∈ W ∧ a k = !a00 k,
    -- or l = (inr k, a00 k) with k ∈ V, or l ∈ Tx y!
    have hcase : ∀ l : Lit w h, evalLit y a' l = true →
        (∃ k ∈ W, l = (Sum.inr k, !a00 k) ∧ a k = !a00 k) ∨
        (∃ k ∈ V, l = (Sum.inr k, a00 k)) ∨
        l ∈ Tx y := by
      rintro ⟨i | k, b⟩ hev
      · simp only [evalLit_true_iff, Sum.elim_inl] at hev
        subst hev; exact Or.inr (Or.inr (hTx_inp y i))
      · simp only [evalLit_true_iff, Sum.elim_inr, a'] at hev
        by_cases hkW : k ∈ W
        · simp only [hkW, ↓reduceIte] at hev
          by_cases hb : b = a00 k
          · exact Or.inr (Or.inl ⟨k, hWV hkW, by rw [hb]⟩)
          · have hbn : b = !a00 k := by cases b <;> cases ha : a00 k <;> simp [ha] at hb ⊢
            exact Or.inl ⟨k, hkW, by rw [hbn], by rw [hev, hbn]⟩
        · simp only [hkW, ↓reduceIte, baseSol] at hev
          by_cases hkV : k ∈ V
          · simp only [hkV, ↓reduceIte] at hev
            exact Or.inr (Or.inl ⟨k, hkV, by rw [hev]⟩)
          · simp only [hkV, ↓reduceIte] at hev
            rw [← hev]
            exact Or.inr (Or.inr (hnotV_in_Ty k hkV))
    have himp12 : impF F c.1 (negLit c.2) := Or.inl (by rw [negLit_negLit]; exact hc)
    have himp21 : impF F c.2 (negLit c.1) := Or.inr (by rw [negLit_negLit]; exact hc)
    rcases hcase c.1 h1 with ⟨k1, hk1W, hc1, ha1⟩ | ⟨k1, hk1V, hc1⟩ | ht1 <;>
    rcases hcase c.2 h2 with ⟨k2, hk2W, hc2, ha2⟩ | ⟨k2, hk2V, hc2⟩ | ht2
    · -- Both in W with !a00: violates satF F x a!
      rw [satF_iff_eval] at hsat_a
      exact hsat_a c hc ⟨by rw [hc1]; simp [evalLit, ha1], by rw [hc2]; simp [evalLit, ha2]⟩
    · -- k1 ∈ W (!a00), k2 ∈ V (a00): imp gives (k1, !a00) -> (k2, !a00), so k2 ∈ W, violates satF F x a?
      -- Wait: if k2 ∈ W and a k2 = a00 k2, then STILL violates satF F x a!
      have hk2W : k2 ∈ W := hWcl k1 hk1W k2 hk2V (by
        rw [hc1, hc2] at himp12; exact Relation.ReflTransGen.single himp12)
      -- Wait: if k2 ∈ W, then a' k2 = a k2, so h2 says a k2 = a00 k2!
      simp only [hc2, evalLit_true_iff, Sum.elim_inr, a', hk2W, ↓reduceIte] at h2
      rw [satF_iff_eval] at hsat_a
      exact hsat_a c hc ⟨by rw [hc1]; simp [evalLit, ha1], by rw [hc2]; simp [evalLit, h2]⟩
    · -- k1 ∈ W (!a00), c.2 ∈ Tx y: imp21 gives (k1, a00) ∈ Tx y, contradicting k1 ∈ Free y!
      have hmem : negLit c.1 ∈ Tx y := hTx_cl y c.2 (negLit c.1) ht2 (Relation.ReflTransGen.single himp21)
      rw [hc1] at hmem; simp only [negLit, Bool.not_not] at hmem
      have hfk := hWF hk1W
      simp only [Free, Finset.mem_filter, Finset.mem_univ, true_and] at hfk
      cases hv : a00 k1 with | false => exact hfk.2 (hv ▸ hmem) | true => exact hfk.1 (hv ▸ hmem)
    · -- k1 ∈ V (a00), k2 ∈ W (!a00): symmetric
      have hk1W : k1 ∈ W := hWcl k2 hk2W k1 hk1V (by
        rw [hc1, hc2] at himp21; exact Relation.ReflTransGen.single himp21)
      simp only [hc1, evalLit_true_iff, Sum.elim_inr, a', hk1W, ↓reduceIte] at h1
      rw [satF_iff_eval] at hsat_a
      exact hsat_a c hc ⟨by rw [hc1]; simp [evalLit, h1], by rw [hc2]; simp [evalLit, ha2]⟩
    · -- Both in V with a00: violates satF F x00 a00!
      rw [satF_iff_eval] at ha00_sat
      exact ha00_sat c hc ⟨by rw [hc1]; simp [evalLit], by rw [hc2]; simp [evalLit]⟩
    · -- k1 ∈ V (a00), c.2 ∈ Tx y: imp21 gives (k1, !a00) ∈ Tx y, contradicting hV_not_opp!
      have hmem : negLit c.1 ∈ Tx y := hTx_cl y c.2 (negLit c.1) ht2 (Relation.ReflTransGen.single himp21)
      rw [hc1] at hmem
      exact hV_not_opp k1 hk1V y hmem
    · -- c.1 ∈ Tx y, k2 ∈ W (!a00): symmetric
      have hmem : negLit c.2 ∈ Tx y := hTx_cl y c.1 (negLit c.2) ht1 (Relation.ReflTransGen.single himp12)
      rw [hc2] at hmem; simp only [negLit, Bool.not_not] at hmem
      have hfk := hWF hk2W
      simp only [Free, Finset.mem_filter, Finset.mem_univ, true_and] at hfk
      cases hv : a00 k2 with | false => exact hfk.2 (hv ▸ hmem) | true => exact hfk.1 (hv ▸ hmem)
    · -- c.1 ∈ Tx y, k2 ∈ V (a00)
      have hmem : negLit c.2 ∈ Tx y := hTx_cl y c.1 (negLit c.2) ht1 (Relation.ReflTransGen.single himp12)
      rw [hc2] at hmem
      exact hV_not_opp k2 hk2V y hmem
    · -- Both in Tx y: contradicts hTx_cons!
      have hmem : negLit c.2 ∈ Tx y := hTx_cl y c.1 (negLit c.2) ht1 (Relation.ReflTransGen.single himp12)
      exact hTx_cons y c.2 ht2 hmem
  -- Helper: Free x is always closed under !a00-implications inside V!
  have hFree_cl : ∀ x k, k ∈ Free x → ∀ m ∈ V,
      Relation.ReflTransGen (impF F) (Sum.inr k, !a00 k) (Sum.inr m, !a00 m) → m ∈ Free x := by
    intro x k hk m hmV hr
    simp only [Free, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    constructor
    · intro hm_in
      by_cases ha : a00 m = true
      · have hc := reach_contra F hr
        simp only [negLit, ha, Bool.not_true, Bool.not_false] at hc
        have hk_in := hTx_cl x _ _ hm_in hc
        cases hka : a00 k <;> simp [hka] at hk_in <;> (first | exact hk.1 hk_in | exact hk.2 hk_in)
      · have haf : a00 m = false := Bool.eq_false_iff.mpr ha
        have := hV_not_opp m hmV x; rw [haf] at this; exact this hm_in
    · intro hm_in
      by_cases ha : a00 m = false
      · have hc := reach_contra F hr
        simp only [negLit, ha, Bool.not_false, Bool.not_true] at hc
        have hk_in := hTx_cl x _ _ hm_in hc
        cases hka : a00 k <;> simp [hka] at hk_in <;> (first | exact hk.1 hk_in | exact hk.2 hk_in)
      · have hat : a00 m = true := by cases h : a00 m with | false => exact absurd h ha | true => rfl
        have := hV_not_opp m hmV x; rw [hat] at this; exact this hm_in
  -- Define AL = Free x11 ∩ UL, AR = Free x11 ∩ UR, Di = Free (xLi i) \ AL, Ej = Free (xRj j) \ AR
  let AL : Finset (Fin h) := Free x11 ∩ UL
  let AR : Finset (Fin h) := Free x11 ∩ UR
  let Di (i : Fin w) : Finset (Fin h) := Free (xLi i) \ AL
  let Ej (j : Fin w) : Finset (Fin h) := Free (xRj j) \ AR
  have hUL_sub_V : UL ⊆ V := fun k hk => by
    rw [hUL_eq] at hk; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hk
    obtain ⟨i, hi⟩ := hk; exact Finset.mem_biUnion.mpr ⟨xLi i, Finset.mem_univ _, hi⟩
  have hUR_sub_V : UR ⊆ V := fun k hk => by
    simp only [UR, Finset.mem_biUnion, Finset.mem_univ, true_and] at hk
    obtain ⟨j, hj⟩ := hk; exact Finset.mem_biUnion.mpr ⟨xRj j, Finset.mem_univ _, hj⟩
  have hAL_cl : ∀ k ∈ AL, ∀ m ∈ V,
      Relation.ReflTransGen (impF F) (Sum.inr k, !a00 k) (Sum.inr m, !a00 m) → m ∈ AL := by
    intro k hk m hmV hr
    simp only [AL, hUL_eq, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and] at hk ⊢
    obtain ⟨h11, i, hi⟩ := hk
    exact ⟨hFree_cl x11 k h11 m hmV hr, i, hFree_cl (xLi i) k hi m hmV hr⟩
  have hAR_cl : ∀ k ∈ AR, ∀ m ∈ V,
      Relation.ReflTransGen (impF F) (Sum.inr k, !a00 k) (Sum.inr m, !a00 m) → m ∈ AR := by
    intro k hk m hmV hr
    simp only [AR, UR, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and] at hk ⊢
    obtain ⟨h11, j, hj⟩ := hk
    exact ⟨hFree_cl x11 k h11 m hmV hr, j, hFree_cl (xRj j) k hj m hmV hr⟩
  -- Pairwise disjointness of Di and of Ej!
  have hDi_disj : ∀ i1 i2 : Fin w, i1 ≠ i2 → Disjoint (Di i1) (Di i2) := by
    intro i1 i2 hne_i
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Di, Finset.mem_sdiff] at hk1 hk2
    have hcov : ∀ p : Inp w, x11 p = xLi i1 p ∨ x11 p = xLi i2 p := by
      rintro ⟨_ | _, r⟩
      · left; rfl
      · by_cases hr1 : r = i1
        · right; simp [x11, xLi, hr1, hne_i]
        · left; simp [x11, xLi, hr1]
    have h11 : k ∈ Free x11 := hFree_inter_sub (xLi i1) (xLi i2) x11 hcov (Finset.mem_inter.mpr ⟨hk1.1, hk2.1⟩)
    have hkUL : k ∈ UL := by rw [hUL_eq]; exact Finset.mem_biUnion.mpr ⟨i1, Finset.mem_univ _, hk1.1⟩
    exact hk1.2 (Finset.mem_inter.mpr ⟨h11, hkUL⟩)
  have hEj_disj : ∀ j1 j2 : Fin w, j1 ≠ j2 → Disjoint (Ej j1) (Ej j2) := by
    intro j1 j2 hne_j
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Ej, Finset.mem_sdiff] at hk1 hk2
    have hcov : ∀ p : Inp w, x11 p = xRj j1 p ∨ x11 p = xRj j2 p := by
      rintro ⟨_ | _, r⟩
      · by_cases hr1 : r = j1
        · right; simp [x11, xRj, hr1, hne_j]
        · left; simp [x11, xRj, hr1]
      · left; rfl
    have h11 : k ∈ Free x11 := hFree_inter_sub (xRj j1) (xRj j2) x11 hcov (Finset.mem_inter.mpr ⟨hk1.1, hk2.1⟩)
    have hkUR : k ∈ UR := Finset.mem_biUnion.mpr ⟨j1, Finset.mem_univ _, hk1.1⟩
    exact hk1.2 (Finset.mem_inter.mpr ⟨h11, hkUR⟩)
  -- Count cL = |S11_AL| - 1 and cR = |S11_AR| - 1!
  let S11_AL : Finset (Fin h → Bool) := (sols F x11).image (fun a k => if k ∈ AL then a k else baseSol x11 k)
  let S11_AR : Finset (Fin h → Bool) := (sols F x11).image (fun a k => if k ∈ AR then a k else baseSol x11 k)
  have hbase11 : baseSol x11 ∈ sols F x11 := by
    obtain ⟨a, ha⟩ := hne x11
    simp only [sols, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    have := hproj_sat x11 x11 a ha ∅ (Finset.empty_subset _) (Finset.empty_subset _) (fun _ h => by simp at h)
    simpa using this
  have hbase_in_AL : baseSol x11 ∈ S11_AL := by
    refine Finset.mem_image.mpr ⟨baseSol x11, hbase11, ?_⟩
    funext k; split_ifs <;> rfl
  have hbase_in_AR : baseSol x11 ∈ S11_AR := by
    refine Finset.mem_image.mpr ⟨baseSol x11, hbase11, ?_⟩
    funext k; split_ifs <;> rfl
  have hS11_AL_sub : S11_AL ⊆ sols F x11 := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    simp only [sols, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact hproj_sat x11 x11 a ha AL (Finset.inter_subset_right.trans hUL_sub_V) Finset.inter_subset_left hAL_cl
  have hS11_AR_sub : S11_AR ⊆ sols F x11 := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    simp only [sols, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact hproj_sat x11 x11 a ha AR (Finset.inter_subset_right.trans hUR_sub_V) Finset.inter_subset_left hAR_cl
  have hS11_inter : S11_AL ∩ S11_AR = {baseSol x11} := by
    ext b
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨a1, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨a2, _, heq⟩ := Finset.mem_image.mp h2
      funext k
      by_cases hkL : k ∈ AL
      · have hkR : k ∉ AR := fun hr => Finset.disjoint_left.mp hDisj_UL_UR (Finset.mem_inter.mp hkL).2 (Finset.mem_inter.mp hr).2
        have := congrFun heq k
        simp only [hkL, hkR, ↓reduceIte] at this ⊢
        exact this.symm
      · simp [hkL]
    · rintro rfl; exact ⟨hbase_in_AL, hbase_in_AR⟩
  have hsum_c : S11_AL.card + S11_AR.card ≤ 2 ^ t + 2 := by
    have hu := Finset.card_union_add_card_inter S11_AL S11_AR
    rw [hS11_inter, Finset.card_singleton] at hu
    have hle : (S11_AL ∪ S11_AR).card ≤ (sols F x11).card :=
      Finset.card_le_card (Finset.union_subset hS11_AL_sub hS11_AR_sub)
    rw [hcard_x11] at hle
    omega
  -- Bounds: S11_AL.card ≤ 2^AL.card, S11_AR.card ≤ 2^AR.card
  have hAL_pow : S11_AL.card ≤ 2 ^ AL.card := by
    have hcard_f : Fintype.card (AL → Bool) = 2 ^ AL.card := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    rw [← hcard_f]
    let proj : (Fin h → Bool) → (AL → Bool) := fun a k => a k.1
    have hinj : Set.InjOn proj S11_AL := by
      intro b1 hb1 b2 hb2 heq
      obtain ⟨a1, _, rfl⟩ := Finset.mem_image.mp hb1
      obtain ⟨a2, _, rfl⟩ := Finset.mem_image.mp hb2
      funext k
      by_cases hk : k ∈ AL
      · have := congrFun heq ⟨k, hk⟩; simpa [proj, hk] using this
      · simp [hk]
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_univ _
  have hAR_pow : S11_AR.card ≤ 2 ^ AR.card := by
    have hcard_f : Fintype.card (AR → Bool) = 2 ^ AR.card := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    rw [← hcard_f]
    let proj : (Fin h → Bool) → (AR → Bool) := fun a k => a k.1
    have hinj : Set.InjOn proj S11_AR := by
      intro b1 hb1 b2 hb2 heq
      obtain ⟨a1, _, rfl⟩ := Finset.mem_image.mp hb1
      obtain ⟨a2, _, rfl⟩ := Finset.mem_image.mp hb2
      funext k
      by_cases hk : k ∈ AR
      · have := congrFun heq ⟨k, hk⟩; simpa [proj, hk] using this
      · simp [hk]
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_univ _
  -- Bounds: 2^t + 1 ≤ S11_AL.card * 2^(Di i).card and 2^t + 1 ≤ S11_AR.card * 2^(Ej j).card
  have hDi_bound : ∀ i : Fin w, 2 ^ t + 1 ≤ S11_AL.card * 2 ^ (Di i).card := by
    intro i
    rw [← hcard_xLi i]
    let mapL : (Fin h → Bool) → (Fin h → Bool) × (Di i → Bool) :=
      fun a => (fun k => if k ∈ AL then a k else baseSol x11 k, fun k => a k.1)
    have hmap_sub : (sols F (xLi i)).image mapL ⊆ S11_AL ×ˢ (Finset.univ : Finset (Di i → Bool)) := by
      intro p hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
      simp only [Finset.mem_product, Finset.mem_univ, and_true]
      simp only [sols, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have hsat11 : satF F x11 (fun k => if k ∈ AL then a k else baseSol x11 k) :=
        hproj_sat (xLi i) x11 a ha AL (Finset.inter_subset_right.trans hUL_sub_V) Finset.inter_subset_left hAL_cl
      refine Finset.mem_image.mpr ⟨fun k => if k ∈ AL then a k else baseSol x11 k, by simp [sols, hsat11], ?_⟩
      funext k; dsimp only [mapL]; split_ifs <;> rfl
    have hmap_inj : Set.InjOn mapL (sols F (xLi i)) := by
      intro a1 ha1 a2 ha2 heq
      funext k
      by_cases hkf : k ∈ Free (xLi i)
      · by_cases hkA : k ∈ AL
        · have := congrFun (congrArg Prod.fst heq) k
          simpa [mapL, hkA] using this
        · have hkD : k ∈ Di i := Finset.mem_sdiff.mpr ⟨hkf, hkA⟩
          have := congrFun (congrArg Prod.snd heq) ⟨k, hkD⟩
          simpa [mapL] using this
      · by_contra hne_k
        exact hkf ((hFree_iff (xLi i) k).mpr ⟨a1, ha1, a2, ha2, hne_k⟩)
    have hle := Finset.card_le_card hmap_sub
    rw [Finset.card_image_of_injOn hmap_inj, Finset.card_product, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hle
    exact hle
  have hEj_bound : ∀ j : Fin w, 2 ^ t + 1 ≤ S11_AR.card * 2 ^ (Ej j).card := by
    intro j
    rw [← hcard_xRj j]
    let mapR : (Fin h → Bool) → (Fin h → Bool) × (Ej j → Bool) :=
      fun a => (fun k => if k ∈ AR then a k else baseSol x11 k, fun k => a k.1)
    have hmap_sub : (sols F (xRj j)).image mapR ⊆ S11_AR ×ˢ (Finset.univ : Finset (Ej j → Bool)) := by
      intro p hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
      simp only [Finset.mem_product, Finset.mem_univ, and_true]
      simp only [sols, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have hsat11 : satF F x11 (fun k => if k ∈ AR then a k else baseSol x11 k) :=
        hproj_sat (xRj j) x11 a ha AR (Finset.inter_subset_right.trans hUR_sub_V) Finset.inter_subset_left hAR_cl
      refine Finset.mem_image.mpr ⟨fun k => if k ∈ AR then a k else baseSol x11 k, by simp [sols, hsat11], ?_⟩
      funext k; dsimp only [mapR]; split_ifs <;> rfl
    have hmap_inj : Set.InjOn mapR (sols F (xRj j)) := by
      intro a1 ha1 a2 ha2 heq
      funext k
      by_cases hkf : k ∈ Free (xRj j)
      · by_cases hkA : k ∈ AR
        · have := congrFun (congrArg Prod.fst heq) k
          simpa [mapR, hkA] using this
        · have hkE : k ∈ Ej j := Finset.mem_sdiff.mpr ⟨hkf, hkA⟩
          have := congrFun (congrArg Prod.snd heq) ⟨k, hkE⟩
          simpa [mapR] using this
      · by_contra hne_k
        exact hkf ((hFree_iff (xRj j) k).mpr ⟨a1, ha1, a2, ha2, hne_k⟩)
    have hle := Finset.card_le_card hmap_sub
    rw [Finset.card_image_of_injOn hmap_inj, Finset.card_product, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hle
    exact hle
  -- Size of UL and UR from AL + ∑ Di and AR + ∑ Ej
  have hUL_card : AL.card + ∑ i : Fin w, (Di i).card ≤ UL.card := by
    have hdisj_AD : Disjoint AL (Finset.univ.biUnion Di) := by
      rw [Finset.disjoint_right]
      intro k hk; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Di, Finset.mem_sdiff] at hk
      obtain ⟨_, _, hnot⟩ := hk; exact hnot
    have hsub : AL ∪ Finset.univ.biUnion Di ⊆ UL := by
      apply Finset.union_subset Finset.inter_subset_right
      intro k hk; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Di, Finset.mem_sdiff] at hk
      obtain ⟨i, hi, _⟩ := hk; rw [hUL_eq]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_AD, Finset.card_biUnion (fun i1 _ i2 _ hne => hDi_disj i1 i2 hne)] at hle
    exact hle
  have hUR_card : AR.card + ∑ j : Fin w, (Ej j).card ≤ UR.card := by
    have hdisj_AE : Disjoint AR (Finset.univ.biUnion Ej) := by
      rw [Finset.disjoint_right]
      intro k hk; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Ej, Finset.mem_sdiff] at hk
      obtain ⟨_, _, hnot⟩ := hk; exact hnot
    have hsub : AR ∪ Finset.univ.biUnion Ej ⊆ UR := by
      apply Finset.union_subset Finset.inter_subset_right
      intro k hk; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Ej, Finset.mem_sdiff] at hk
      obtain ⟨j, hj, _⟩ := hk; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_AE, Finset.card_biUnion (fun j1 _ j2 _ hne => hEj_disj j1 j2 hne)] at hle
    exact hle
  have hh_ge : UL.card + UR.card ≤ h := by
    have := Finset.card_le_univ (UL ∪ UR)
    rw [Finset.card_union_of_disjoint hDisj_UL_UR, Fintype.card_fin] at this
    exact this
  -- Final arithmetic!
  have hpow_gt : ∀ a b : Nat, 2 ^ t + 1 ≤ 2 ^ a * 2 ^ b → t + 1 ≤ a + b := by
    intro a b hab
    rw [← pow_add] at hab
    by_contra hlt
    have hle : a + b ≤ t := by omega
    have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) hle
    omega
  have hL_sum : ∀ i : Fin w, t + 1 ≤ AL.card + (Di i).card := fun i =>
    hpow_gt AL.card (Di i).card (le_trans (hDi_bound i) (Nat.mul_le_mul_right _ hAL_pow))
  have hR_sum : ∀ j : Fin w, t + 1 ≤ AR.card + (Ej j).card := fun j =>
    hpow_gt AR.card (Ej j).card (le_trans (hEj_bound j) (Nat.mul_le_mul_right _ hAR_pow))
  have hS11_AL_pos : 1 ≤ S11_AL.card := Finset.card_pos.mpr ⟨_, hbase_in_AL⟩
  have hS11_AR_pos : 1 ≤ S11_AR.card := Finset.card_pos.mpr ⟨_, hbase_in_AR⟩
  by_cases hL_max : S11_AL.card = 2 ^ t + 1
  · have hR_one : S11_AR.card = 1 := by omega
    have hAL_ge : t + 1 ≤ AL.card := by
      have := hAL_pow; rw [hL_max] at this
      exact hpow_gt AL.card 0 (by simpa using this)
    have hEj_ge : ∀ j : Fin w, t + 1 ≤ (Ej j).card := fun j => by
      have := hEj_bound j; rw [hR_one, one_mul] at this
      simpa using hpow_gt 0 (Ej j).card (by simpa using this)
    have hsumE : w * (t + 1) ≤ ∑ j : Fin w, (Ej j).card := by
      have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hEj_ge j)
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this
    have hprod : 2 * (w + t) ≤ (t + 1) + w * (t + 1) := by nlinarith
    omega
  · by_cases hR_max : S11_AR.card = 2 ^ t + 1
    · have hL_one : S11_AL.card = 1 := by omega
      have hAR_ge : t + 1 ≤ AR.card := by
        have := hAR_pow; rw [hR_max] at this
        exact hpow_gt AR.card 0 (by simpa using this)
      have hDi_ge : ∀ i : Fin w, t + 1 ≤ (Di i).card := fun i => by
        have := hDi_bound i; rw [hL_one, one_mul] at this
        simpa using hpow_gt 0 (Di i).card (by simpa using this)
      have hsumD : w * (t + 1) ≤ ∑ i : Fin w, (Di i).card := by
        have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hDi_ge i)
        simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this
      have hprod : 2 * (w + t) ≤ w * (t + 1) + (t + 1) := by nlinarith
      omega
    · have hL_le : S11_AL.card ≤ 2 ^ t := by omega
      have hR_le : S11_AR.card ≤ 2 ^ t := by omega
      have hDi_pos : ∀ i : Fin w, 1 ≤ (Di i).card := fun i => by
        by_contra h0
        have heq0 : (Di i).card = 0 := by omega
        have := hDi_bound i; rw [heq0, pow_zero, mul_one] at this; omega
      have hEj_pos : ∀ j : Fin w, 1 ≤ (Ej j).card := fun j => by
        by_contra h0
        have heq0 : (Ej j).card = 0 := by omega
        have := hEj_bound j; rw [heq0, pow_zero, mul_one] at this; omega
      have hUL_ge : w + t ≤ UL.card := by
        let i0 : Fin w := ⟨0, hw⟩
        have hsplit : ∑ i : Fin w, (Di i).card = (Di i0).card + ∑ i ∈ Finset.univ.erase i0, (Di i).card :=
          (Finset.add_sum_erase Finset.univ (fun i => (Di i).card) (Finset.mem_univ i0)).symm
        have hrest : w - 1 ≤ ∑ i ∈ Finset.univ.erase i0, (Di i).card := by
          have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ.erase i0) => hDi_pos i)
          simpa [Finset.sum_const, Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin] using this
        have h0 := hL_sum i0
        omega
      have hUR_ge : w + t ≤ UR.card := by
        let j0 : Fin w := ⟨0, hw⟩
        have hsplit : ∑ j : Fin w, (Ej j).card = (Ej j0).card + ∑ j ∈ Finset.univ.erase j0, (Ej j).card :=
          (Finset.add_sum_erase Finset.univ (fun j => (Ej j).card) (Finset.mem_univ j0)).symm
        have hrest : w - 1 ≤ ∑ j ∈ Finset.univ.erase j0, (Ej j).card := by
          have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ.erase j0) => hEj_pos j)
          simpa [Finset.sum_const, Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin] using this
        have h0 := hR_sum j0
        omega
      omega

end PEqualNP.Outside.L_lib_2541_aux

theorem PEqualNP.Outside.L_lib_2541 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ∀ w t k : Nat, 0 < w → 0 < t →
    let I := Bool × Fin w
    let C := fun h : Nat => ((I ⊕ Fin h) × Bool) × ((I ⊕ Fin h) × Bool)
    (∃ (h : Nat) (F : Finset (C h)), h ≤ k ∧ ∀ x : I → Bool,
      ((Finset.univ : Finset (Fin h → Bool)).filter (fun a =>
        let read := Sum.elim x a
        ∀ c ∈ F, read c.1.1 ≠ c.1.2 ∨ read c.2.1 ≠ c.2.2)).card =
        if ∃ side : Bool, ∀ i : Fin w, x (side,i) = true then 2^t+1 else 1) ↔
      2*(w+t) ≤ k := by
  intro w t k hw ht
  dsimp only
  constructor
  · rintro ⟨h, F, hle, hspec⟩
    have hlb := PEqualNP.Outside.L_lib_2541_aux.lower_bound hw ht F (fun x => by
      refine Eq.trans ?_ (Eq.trans (hspec x) ?_)
      · refine congrArg Finset.card ?_; ext a; simp [PEqualNP.Outside.L_lib_2541_aux.sols, PEqualNP.Outside.L_lib_2541_aux.satF]
      · by_cases hex : ∃ side : Bool, ∀ i : Fin w, x (side, i) = true <;> simp [hex])
    omega
  · intro hle
    obtain ⟨F, hF⟩ := PEqualNP.Outside.L_lib_2541_aux.upper_bound hw ht
    refine ⟨2 * (w + t), F, hle, fun x => ?_⟩
    refine Eq.trans ?_ (Eq.trans (hF x) ?_)
    · refine congrArg Finset.card ?_; ext a; simp [PEqualNP.Outside.L_lib_2541_aux.sols, PEqualNP.Outside.L_lib_2541_aux.satF]
    · by_cases hex : ∃ side : Bool, ∀ i : Fin w, x (side, i) = true <;> simp [hex]
