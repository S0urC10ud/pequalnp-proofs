import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_1683_aux

open Classical

private def inc {n m : Nat} (u v : Fin m → Fin n) (e : Fin m) (x : Fin n) : Prop :=
  u e = x ∨ v e = x

private def deg {n m : Nat} (u v : Fin m → Fin n) (F : Finset (Fin m)) (x : Fin n) : Nat :=
  (F.filter (fun e => u e = x ∨ v e = x)).card

private def adjIn {n m : Nat} (u v : Fin m → Fin n) (F : Finset (Fin m)) (x y : Fin n) : Prop :=
  ∃ e ∈ F, (u e = x ∧ v e = y) ∨ (v e = x ∧ u e = y)

private lemma adjIn_symm {n m : Nat} {u v : Fin m → Fin n} {F : Finset (Fin m)} {x y : Fin n}
    (h : adjIn u v F x y) : adjIn u v F y x := by
  rcases h with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

private lemma adjIn_mono {n m : Nat} {u v : Fin m → Fin n} {F G : Finset (Fin m)}
    (hFG : F ⊆ G) {x y : Fin n} (h : adjIn u v F x y) : adjIn u v G x y := by
  rcases h with ⟨e, he, hxy⟩
  exact ⟨e, hFG he, hxy⟩

private lemma reach_symm {n m : Nat} {u v : Fin m → Fin n} {F : Finset (Fin m)} {x y : Fin n}
    (h : Relation.ReflTransGen (adjIn u v F) x y) : Relation.ReflTransGen (adjIn u v F) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (adjIn_symm hstep) ih

private lemma reach_mono {n m : Nat} {u v : Fin m → Fin n} {F G : Finset (Fin m)}
    (hFG : F ⊆ G) {x y : Fin n} (h : Relation.ReflTransGen (adjIn u v F) x y) :
    Relation.ReflTransGen (adjIn u v G) x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (adjIn_mono hFG hstep)

private lemma deg_mono {n m : Nat} (u v : Fin m → Fin n) {F G : Finset (Fin m)}
    (hFG : F ⊆ G) (x : Fin n) : deg u v F x ≤ deg u v G x :=
  Finset.card_le_card (Finset.filter_subset_filter _ hFG)

private lemma no_parallel {n m : Nat} {u v : Fin m → Fin n}
    (hno_loop : ∀ e, u e ≠ v e)
    (hforest : ∀ F : Finset (Fin m), F.Nonempty → ∃ x, deg u v F x = 1)
    {e1 e2 : Fin m} (hne : e1 ≠ e2) :
    ¬ ((u e1 = u e2 ∧ v e1 = v e2) ∨ (u e1 = v e2 ∧ v e1 = u e2)) := by
  intro hpar
  obtain ⟨x, hx⟩ := hforest {e1, e2} (Finset.insert_nonempty e1 {e2})
  have h12 : (u e1 = x ∨ v e1 = x) ↔ (u e2 = x ∨ v e2 = x) := by
    rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact or_comm
  by_cases h1 : u e1 = x ∨ v e1 = x
  · have h2 : u e2 = x ∨ v e2 = x := h12.mp h1
    have hf : ({e1, e2} : Finset (Fin m)).filter (fun e => u e = x ∨ v e = x) = {e1, e2} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact And.left
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, h1⟩
        · exact ⟨Or.inr rfl, h2⟩
    dsimp only [deg] at hx
    rw [hf, Finset.card_pair hne] at hx; omega
  · have h2 : ¬ (u e2 = x ∨ v e2 = x) := fun h => h1 (h12.mpr h)
    have hf : ({e1, e2} : Finset (Fin m)).filter (fun e => u e = x ∨ v e = x) = ∅ := by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl | rfl, hc⟩
      · exact h1 hc
      · exact h2 hc
    dsimp only [deg] at hx
    rw [hf, Finset.card_empty] at hx; omega

-- Removing an edge incident to a degree-1 vertex (not equal to src or dst) preserves reachability!
private lemma reach_erase_leaf {n m : Nat} {u v : Fin m → Fin n}
    (hno_loop : ∀ e, u e ≠ v e)
    {S : Finset (Fin m)} {x a b : Fin n} {e0 : Fin m}
    (hx_ne_a : x ≠ a) (hx_ne_b : x ≠ b)
    (he0 : e0 ∈ S) (hdeg1 : deg u v S x = 1) (hinc : u e0 = x ∨ v e0 = x)
    (hreach : Relation.ReflTransGen (adjIn u v S) a b) :
    Relation.ReflTransGen (adjIn u v (S.erase e0)) a b := by
  have hunique : ∀ e ∈ S, (u e = x ∨ v e = x) → e = e0 := by
    intro e he hinc_e
    by_contra hne
    have hsub : ({e, e0} : Finset (Fin m)) ⊆ S.filter (fun e' => u e' = x ∨ v e' = x) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨he, hinc_e⟩
      · exact Finset.mem_filter.mpr ⟨he0, hinc⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hc
    dsimp only [deg] at hdeg1; omega
  let y : Fin n := if u e0 = x then v e0 else u e0
  have hy_ne_x : y ≠ x := by
    dsimp only [y]
    split_ifs with h
    · intro h'; exact hno_loop e0 (h.trans h'.symm)
    · exact h
  have hnb_is_y : ∀ z, adjIn u v S x z → z = y := by
    rintro z ⟨e, heS, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have he := hunique e heS (Or.inl h1); subst e
      dsimp only [y]; rw [if_pos h1, h2]
    · have he := hunique e heS (Or.inr h1); subst e
      dsimp only [y]; rw [if_neg (fun h => hno_loop e0 (h.trans h1.symm)), h2]
  have hinv : (b ≠ x → Relation.ReflTransGen (adjIn u v (S.erase e0)) a b) ∧
      (b = x → Relation.ReflTransGen (adjIn u v (S.erase e0)) a y) := by
    clear hx_ne_b
    induction hreach with
    | refl =>
      exact ⟨fun _ => Relation.ReflTransGen.refl, fun h => absurd h.symm hx_ne_a⟩
    | @tail c d _ hcd ih =>
      by_cases hc : c = x
      · subst hc
        have hd : d = y := hnb_is_y d hcd
        subst hd
        exact ⟨fun _ => ih.2 rfl, fun h => absurd h hy_ne_x⟩
      · have hac := ih.1 hc
        by_cases hd : d = x
        · subst hd
          have hcy : c = y := hnb_is_y c (adjIn_symm hcd)
          subst hcy
          exact ⟨fun h => absurd rfl h, fun _ => hac⟩
        · obtain ⟨e, heS, he⟩ := hcd
          have he_ne : e ≠ e0 := by
            intro h; subst h
            rcases hinc with h1 | h1 <;> rcases he with ⟨h2, h3⟩ | ⟨h2, h3⟩
            · exact hc (h2.symm.trans h1)
            · exact hd (h3.symm.trans h1)
            · exact hd (h3.symm.trans h1)
            · exact hc (h2.symm.trans h1)
          have had : Relation.ReflTransGen (adjIn u v (S.erase e0)) a d :=
            hac.tail ⟨e, Finset.mem_erase.mpr ⟨he_ne, heS⟩, he⟩
          exact ⟨fun _ => had, fun h => absurd h hd⟩
  exact hinv.1 hx_ne_b.symm

private lemma no_reach_without_edge {n m : Nat} {u v : Fin m → Fin n}
    (hno_loop : ∀ e, u e ≠ v e)
    (hforest : ∀ F : Finset (Fin m), F.Nonempty → ∃ x, deg u v F x = 1)
    {F : Finset (Fin m)} {e : Fin m} (he : e ∈ F) :
    ¬ Relation.ReflTransGen (adjIn u v (F.erase e)) (u e) (v e) := by
  intro hreach
  let goodS : Finset (Finset (Fin m)) :=
    (F.erase e).powerset.filter (fun S => Relation.ReflTransGen (adjIn u v S) (u e) (v e))
  have hne : goodS.Nonempty := ⟨F.erase e, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, hreach⟩⟩
  obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image goodS Finset.card hne
  simp only [goodS, Finset.mem_filter, Finset.mem_powerset] at hS_mem
  rcases hS_mem with ⟨hS_sub, hS_reach⟩
  have he_notS : e ∉ S := fun h => (Finset.notMem_erase e F) (hS_sub h)
  obtain ⟨x, hx⟩ := hforest (insert e S) (Finset.insert_nonempty e S)
  -- Helper: if u e ≠ v e and reach S (u e) (v e), then deg S (u e) ≥ 1 and deg S (v e) ≥ 1!
  have hdeg_end : ∀ a b, a ≠ b → Relation.ReflTransGen (adjIn u v S) a b → 1 ≤ deg u v S a := by
    intro a b hab hr
    cases hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact absurd rfl hab
    | head hstep _ =>
      rcases hstep with ⟨e', he', ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
      · exact Finset.card_pos.mpr ⟨e', Finset.mem_filter.mpr ⟨he', Or.inl rfl⟩⟩
      · exact Finset.card_pos.mpr ⟨e', Finset.mem_filter.mpr ⟨he', Or.inr rfl⟩⟩
  by_cases hxe : u e = x ∨ v e = x
  · -- x ∈ {u e, v e}: then e is incident to x AND at least one edge of S is incident to x, so deg (insert e S) x ≥ 2!
    have hdegS_pos : 1 ≤ deg u v S x := by
      rcases hxe with rfl | rfl
      · exact hdeg_end (u e) (v e) (hno_loop e) hS_reach
      · exact hdeg_end (v e) (u e) (Ne.symm (hno_loop e)) (reach_symm hS_reach)
    have hfilt : (insert e S).filter (fun e' => u e' = x ∨ v e' = x) =
        insert e (S.filter (fun e' => u e' = x ∨ v e' = x)) := by
      rw [Finset.filter_insert, if_pos hxe]
    have he_nf : e ∉ S.filter (fun e' => u e' = x ∨ v e' = x) := fun h => he_notS (Finset.mem_filter.mp h).1
    dsimp only [deg] at hx hdegS_pos
    rw [hfilt, Finset.card_insert_of_notMem he_nf] at hx
    omega
  · -- x ∉ {u e, v e}: so deg S x = deg (insert e S) x = 1!
    have hfilt : (insert e S).filter (fun e' => u e' = x ∨ v e' = x) =
        S.filter (fun e' => u e' = x ∨ v e' = x) := by
      rw [Finset.filter_insert, if_neg hxe]
    have hdegS1 : deg u v S x = 1 := by dsimp only [deg] at hx ⊢; rw [← hfilt]; exact hx
    obtain ⟨e0, he0_mem⟩ := Finset.card_pos.mp (by dsimp only [deg] at hdegS1; omega : 0 < (S.filter (fun e' => u e' = x ∨ v e' = x)).card)
    simp only [Finset.mem_filter] at he0_mem
    have hne_u : x ≠ u e := fun h => hxe (Or.inl h.symm)
    have hne_v : x ≠ v e := fun h => hxe (Or.inr h.symm)
    have hr' := reach_erase_leaf hno_loop hne_u hne_v he0_mem.1 hdegS1 he0_mem.2 hS_reach
    have hS'_mem : S.erase e0 ∈ goodS :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset e0 S).trans hS_sub), hr'⟩
    have hmin := hS_min (S.erase e0) hS'_mem
    have hc := Finset.card_erase_add_one he0_mem.1
    omega

private lemma good_is_involution {n m : Nat} {u v : Fin m → Fin n}
    (hno_loop : ∀ e, u e ≠ v e)
    (hforest : ∀ F : Finset (Fin m), F.Nonempty → ∃ x, deg u v F x = 1)
    (π : Equiv.Perm (Fin n))
    (hgood : ∀ i, π i = i ∨ ∃ e, (u e = i ∧ v e = π i) ∨ (v e = i ∧ u e = π i)) :
    ∀ i, π (π i) = i := by
  intro i
  by_contra hne
  have hpi_ne : π i ≠ i := fun h => hne (by rw [h, h])
  obtain ⟨e0, he0⟩ := (hgood i).resolve_left hpi_ne
  -- Walk along (π^[k] i) for k ≥ 1 until returning to i (exists since Fin n is finite!)
  have hex_pos : ∃ k : Nat, 1 ≤ k ∧ (π^[k]) i = i := by
    have hp : ¬ Function.Injective (fun k : Nat => (π^[k]) i) := fun hinj => by
      have := Finite.of_injective _ hinj
      exact not_finite Nat
    unfold Function.Injective at hp; push_neg at hp
    obtain ⟨a, b, hab, hne_ab⟩ := hp
    by_cases hlt : a < b
    · refine ⟨b - a, by omega, ?_⟩
      have h1 : (π^[a]) ((π^[b - a]) i) = (π^[a]) i := by
        rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]; exact hab.symm
      exact (π.injective.iterate a) h1
    · refine ⟨a - b, by omega, ?_⟩
      have h1 : (π^[b]) ((π^[a - b]) i) = (π^[b]) i := by
        rw [← Function.iterate_add_apply, show b + (a - b) = a by omega]; exact hab
      exact (π.injective.iterate b) h1
  let k0 := Nat.find hex_pos
  have hk0_spec : 1 ≤ k0 ∧ (π^[k0]) i = i := Nat.find_spec hex_pos
  have hk0_min : ∀ k, 1 ≤ k → k < k0 → (π^[k]) i ≠ i := fun k h1 hlt => by
    intro h; exact Nat.find_min hex_pos hlt ⟨h1, h⟩
  have hk0_ge3 : 3 ≤ k0 := by
    by_contra hlt
    have hk_cases : k0 = 1 ∨ k0 = 2 := by omega
    rcases hk_cases with h1 | h2
    · rw [h1] at hk0_spec; simp at hk0_spec; exact hpi_ne hk0_spec
    · rw [h2] at hk0_spec; simp [Function.iterate_succ_apply'] at hk0_spec; exact hne hk0_spec
  -- Show reach (univ.erase e0) (π i) i by walking from k = 1 to k0!
  have hwalk : ∀ d, d ≤ k0 - 1 →
      Relation.ReflTransGen (adjIn u v (Finset.univ.erase e0)) (π i) ((π^[1 + d]) i) := by
    intro d
    induction d with
    | zero => intro _; simp; exact Relation.ReflTransGen.refl
    | succ d ihd =>
      intro hle
      have hprev := ihd (by omega)
      have hcur_ne : π ((π^[1 + d]) i) ≠ (π^[1 + d]) i := by
        intro heq
        have hstep1 : (π^[1 + d]) (π i) = (π^[1 + d]) i := by
          rw [← Function.iterate_succ_apply' π (1 + d) i, Function.iterate_succ_apply π (1 + d) i] at heq
          exact heq
        exact hpi_ne ((π.injective.iterate (1 + d)) hstep1)
      obtain ⟨e, he⟩ := (hgood ((π^[1 + d]) i)).resolve_left hcur_ne
      have he_ne_e0 : e ≠ e0 := by
        intro heq; subst heq
        -- Then {(π^[1+d]) i, (π^[2+d]) i} = {i, π i}!
        have hpair : ((π^[1 + d]) i = i ∧ π ((π^[1 + d]) i) = π i) ∨
                     ((π^[1 + d]) i = π i ∧ π ((π^[1 + d]) i) = i) := by
          rcases he0 with ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ <;> rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨ha.symm.trans h0a, hb.symm.trans h0b⟩
          · exact Or.inr ⟨ha.symm.trans h0b, hb.symm.trans h0a⟩
          · exact Or.inr ⟨ha.symm.trans h0b, hb.symm.trans h0a⟩
          · exact Or.inl ⟨ha.symm.trans h0a, hb.symm.trans h0b⟩
        rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact hk0_min (1 + d) (by omega) (by omega) h1
        · rw [h1] at h2; exact hne h2
      have hadj : adjIn u v (Finset.univ.erase e0) ((π^[1 + d]) i) ((π^[1 + (d + 1)]) i) := by
        refine ⟨e, Finset.mem_erase.mpr ⟨he_ne_e0, Finset.mem_univ _⟩, ?_⟩
        have hsucc : (π^[1 + (d + 1)]) i = π ((π^[1 + d]) i) := by
          rw [show 1 + (d + 1) = (1 + d) + 1 by omega, Function.iterate_succ_apply']
        rw [hsucc]; exact he
      exact hprev.tail hadj
  have hreach_pi_i : Relation.ReflTransGen (adjIn u v (Finset.univ.erase e0)) (π i) i := by
    have := hwalk (k0 - 1) (le_refl _)
    rw [show 1 + (k0 - 1) = k0 by omega, hk0_spec.2] at this
    exact this
  rcases he0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h2, ← h1] at hreach_pi_i
    exact no_reach_without_edge hno_loop hforest (Finset.mem_univ e0) (reach_symm hreach_pi_i)
  · rw [← h2, ← h1] at hreach_pi_i
    exact no_reach_without_edge hno_loop hforest (Finset.mem_univ e0) hreach_pi_i

-- Matching <-> good Perm correspondence
private def isMatching {n m : Nat} (u v : Fin m → Fin n) (M : Finset (Fin m)) : Prop :=
  ∀ x : Fin n, deg u v M x ≤ 1

private noncomputable def permFunOfMatching {n m : Nat} (u v : Fin m → Fin n)
    (M : Finset (Fin m)) (x : Fin n) : Fin n :=
  if h : ∃ e ∈ M, u e = x ∨ v e = x then
    let e := h.choose
    if u e = x then v e else u e
  else x

private lemma permFunOfMatching_invol {n m : Nat} {u v : Fin m → Fin n}
    (hno_loop : ∀ e, u e ≠ v e) {M : Finset (Fin m)} (hM : isMatching u v M) :
    ∀ x, permFunOfMatching u v M (permFunOfMatching u v M x) = x := by
  have hunique : ∀ x e1 e2, e1 ∈ M → e2 ∈ M → (u e1 = x ∨ v e1 = x) → (u e2 = x ∨ v e2 = x) → e1 = e2 := by
    intro x e1 e2 h1 h2 hi1 hi2
    by_contra hne
    have hsub : ({e1, e2} : Finset (Fin m)) ⊆ M.filter (fun e => u e = x ∨ v e = x) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨h1, hi1⟩
      · exact Finset.mem_filter.mpr ⟨h2, hi2⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hc
    have := hM x; dsimp only [deg] at this; omega
  intro x
  by_cases hx : ∃ e ∈ M, u e = x ∨ v e = x
  · let e := hx.choose
    have heM : e ∈ M := hx.choose_spec.1
    have he_inc : u e = x ∨ v e = x := hx.choose_spec.2
    have hval1 : permFunOfMatching u v M x = if u e = x then v e else u e := dif_pos hx
    rw [hval1]
    by_cases hux : u e = x
    · rw [if_pos hux]
      have hy : ∃ e' ∈ M, u e' = v e ∨ v e' = v e := ⟨e, heM, Or.inr rfl⟩
      dsimp only [permFunOfMatching]; rw [dif_pos hy]
      have heq : hy.choose = e := hunique (v e) hy.choose e hy.choose_spec.1 heM hy.choose_spec.2 (Or.inr rfl)
      rw [heq, if_neg (hno_loop e), hux]
    · rw [if_neg hux]
      have hvx : v e = x := he_inc.resolve_left hux
      have hy : ∃ e' ∈ M, u e' = u e ∨ v e' = u e := ⟨e, heM, Or.inl rfl⟩
      dsimp only [permFunOfMatching]; rw [dif_pos hy]
      have heq : hy.choose = e := hunique (u e) hy.choose e hy.choose_spec.1 heM hy.choose_spec.2 (Or.inl rfl)
      rw [heq, if_pos rfl, hvx]
  · have hval1 : permFunOfMatching u v M x = x := dif_neg hx
    rw [hval1, hval1]

private noncomputable def permOfMatching {n m : Nat} {u v : Fin m → Fin n}
    (hno_loop : ∀ e, u e ≠ v e) {M : Finset (Fin m)} (hM : isMatching u v M) : Equiv.Perm (Fin n) :=
  { toFun := permFunOfMatching u v M
    invFun := permFunOfMatching u v M
    left_inv := permFunOfMatching_invol hno_loop hM
    right_inv := permFunOfMatching_invol hno_loop hM }

private lemma permOfMatching_apply_edge {n m : Nat} {u v : Fin m → Fin n}
    (hno_loop : ∀ e, u e ≠ v e) {M : Finset (Fin m)} (hM : isMatching u v M) {e : Fin m} (he : e ∈ M) :
    permOfMatching hno_loop hM (u e) = v e ∧ permOfMatching hno_loop hM (v e) = u e := by
  have hunique : ∀ x e1 e2, e1 ∈ M → e2 ∈ M → (u e1 = x ∨ v e1 = x) → (u e2 = x ∨ v e2 = x) → e1 = e2 := by
    intro x e1 e2 h1 h2 hi1 hi2
    by_contra hne
    have hsub : ({e1, e2} : Finset (Fin m)) ⊆ M.filter (fun e => u e = x ∨ v e = x) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨h1, hi1⟩
      · exact Finset.mem_filter.mpr ⟨h2, hi2⟩
    have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hc
    have := hM x; dsimp only [deg] at this; omega
  constructor
  · change permFunOfMatching u v M (u e) = v e
    have hx : ∃ e' ∈ M, u e' = u e ∨ v e' = u e := ⟨e, he, Or.inl rfl⟩
    rw [permFunOfMatching, dif_pos hx]
    have heq := hunique (u e) hx.choose e hx.choose_spec.1 he hx.choose_spec.2 (Or.inl rfl)
    rw [heq, if_pos rfl]
  · change permFunOfMatching u v M (v e) = u e
    have hx : ∃ e' ∈ M, u e' = v e ∨ v e' = v e := ⟨e, he, Or.inr rfl⟩
    rw [permFunOfMatching, dif_pos hx]
    have heq := hunique (v e) hx.choose e hx.choose_spec.1 he hx.choose_spec.2 (Or.inr rfl)
    rw [heq, if_neg (hno_loop e)]

private lemma permOfMatching_apply_unmatched {n m : Nat} {u v : Fin m → Fin n}
    (hno_loop : ∀ e, u e ≠ v e) {M : Finset (Fin m)} (hM : isMatching u v M) {x : Fin n}
    (hx : ∀ e ∈ M, u e ≠ x ∧ v e ≠ x) :
    permOfMatching hno_loop hM x = x := by
  change permFunOfMatching u v M x = x
  rw [permFunOfMatching, dif_neg]
  rintro ⟨e, heM, h1 | h2⟩
  · exact (hx e heM).1 h1
  · exact (hx e heM).2 h2

private lemma permOfMatching_good {n m : Nat} {u v : Fin m → Fin n}
    (hno_loop : ∀ e, u e ≠ v e) {M : Finset (Fin m)} (hM : isMatching u v M) :
    ∀ i, permOfMatching hno_loop hM i = i ∨
      ∃ e, (u e = i ∧ v e = permOfMatching hno_loop hM i) ∨
           (v e = i ∧ u e = permOfMatching hno_loop hM i) := by
  intro i
  by_cases hi : ∃ e ∈ M, u e = i ∨ v e = i
  · obtain ⟨e, heM, h1 | h2⟩ := hi
    · right; refine ⟨e, Or.inl ⟨h1, ?_⟩⟩
      rw [← h1, (permOfMatching_apply_edge hno_loop hM heM).1]
    · right; refine ⟨e, Or.inr ⟨h2, ?_⟩⟩
      rw [← h2, (permOfMatching_apply_edge hno_loop hM heM).2]
  · left; apply permOfMatching_apply_unmatched hno_loop hM
    intro e heM; exact ⟨fun h => hi ⟨e, heM, Or.inl h⟩, fun h => hi ⟨e, heM, Or.inr h⟩⟩

private lemma exists_matching_of_good {n m : Nat} {u v : Fin m → Fin n}
    (hno_loop : ∀ e, u e ≠ v e)
    (hforest : ∀ F : Finset (Fin m), F.Nonempty → ∃ x, deg u v F x = 1)
    (π : Equiv.Perm (Fin n))
    (hgood : ∀ i, π i = i ∨ ∃ e, (u e = i ∧ v e = π i) ∨ (v e = i ∧ u e = π i)) :
    ∃ (M : Finset (Fin m)) (hM : isMatching u v M), π = permOfMatching hno_loop hM := by
  have hinv := good_is_involution hno_loop hforest π hgood
  let M : Finset (Fin m) := Finset.univ.filter (fun e => π (u e) = v e)
  have hM : isMatching u v M := by
    intro x
    by_contra hgt
    have hge2 : 2 ≤ (M.filter (fun e => u e = x ∨ v e = x)).card := by dsimp only [deg] at hgt; omega
    obtain ⟨e1, he1, e2, he2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (M.filter (fun e => u e = x ∨ v e = x)).card)
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
    rcases he1 with ⟨h1p, h1u | h1v⟩ <;> rcases he2 with ⟨h2p, h2u | h2v⟩
    · have hv : v e1 = v e2 := by rw [← h1p, ← h2p, h1u, h2u]
      exact no_parallel hno_loop hforest hne (Or.inl ⟨h1u.trans h2u.symm, hv⟩)
    · have h2p' : π (v e2) = u e2 := by rw [← h2p, hinv]
      have hu : v e1 = u e2 := by rw [← h1p, h1u, ← h2v, h2p']
      exact no_parallel hno_loop hforest hne (Or.inr ⟨h1u.trans h2v.symm, hu⟩)
    · have h1p' : π (v e1) = u e1 := by rw [← h1p, hinv]
      have hv : u e1 = v e2 := by rw [← h1p', h1v, ← h2u, h2p]
      exact no_parallel hno_loop hforest hne (Or.inr ⟨hv, h1v.trans h2u.symm⟩)
    · have h1p' : π (v e1) = u e1 := by rw [← h1p, hinv]
      have h2p' : π (v e2) = u e2 := by rw [← h2p, hinv]
      have hu : u e1 = u e2 := by rw [← h1p', ← h2p', h1v, h2v]
      exact no_parallel hno_loop hforest hne (Or.inl ⟨hu, h1v.trans h2v.symm⟩)
  refine ⟨M, hM, ?_⟩
  ext x
  rcases hgood x with hfix | ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · by_cases hx : ∃ e ∈ M, u e = x ∨ v e = x
    · obtain ⟨e, heM, h1 | h2⟩ := hx
      · have hp : π (u e) = v e := (Finset.mem_filter.mp heM).2
        rw [h1, hfix] at hp; exact absurd (h1.trans hp) (hno_loop e)
      · have hp : π (u e) = v e := (Finset.mem_filter.mp heM).2
        have hp' : π (v e) = u e := by rw [← hp, hinv]
        rw [h2, hfix] at hp'; exact absurd (hp'.symm.trans h2.symm) (hno_loop e)
    · rw [hfix, permOfMatching_apply_unmatched hno_loop hM (fun e heM => ⟨fun h => hx ⟨e, heM, Or.inl h⟩, fun h => hx ⟨e, heM, Or.inr h⟩⟩)]
  · have heM : e ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h1, h2]⟩
    rw [← h1, (permOfMatching_apply_edge hno_loop hM heM).1, h1, h2]
  · have heM : e ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h2, hinv, h1]⟩
    rw [← h1, (permOfMatching_apply_edge hno_loop hM heM).2, h1, h2]

-- Cut of a matching M across U
private def cutOf {n m : Nat} (u v : Fin m → Fin n) (U : Finset (Fin n)) (M : Finset (Fin m)) : Finset (Fin m) :=
  M.filter (fun e => (u e ∈ U ∧ v e ∉ U) ∨ (v e ∈ U ∧ u e ∉ U))

private lemma mem_image_permOfMatching {n m : Nat} {u v : Fin m → Fin n}
    (hno_loop : ∀ e, u e ≠ v e) {M : Finset (Fin m)} (hM : isMatching u v M)
    (U : Finset (Fin n)) (z : Fin n) :
    z ∈ U.image (permOfMatching hno_loop hM) ↔
    (z ∈ U ∧ ∀ e ∈ cutOf u v U M, u e ≠ z ∧ v e ≠ z) ∨
    (z ∉ U ∧ ∃ e ∈ cutOf u v U M, u e = z ∨ v e = z) := by
  have hinv := permFunOfMatching_invol hno_loop hM
  have hmem_iff : z ∈ U.image (permOfMatching hno_loop hM) ↔ permOfMatching hno_loop hM z ∈ U := by
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, haU, rfl⟩
      have : permOfMatching hno_loop hM (permOfMatching hno_loop hM a) = a := hinv a
      rw [this]; exact haU
    · intro hzU
      exact ⟨permOfMatching hno_loop hM z, hzU, hinv z⟩
  rw [hmem_iff]
  by_cases hzM : ∃ e ∈ M, u e = z ∨ v e = z
  · obtain ⟨e, heM, h1 | h2⟩ := hzM
    · have hpe := permOfMatching_apply_edge hno_loop hM heM
      have hpz : permOfMatching hno_loop hM z = v e := by rw [← h1, hpe.1]
      rw [hpz]
      have hunique : ∀ e' ∈ M, (u e' = z ∨ v e' = z) → e' = e := by
        intro e' he' hinc'
        by_contra hne
        have hsub : ({e', e} : Finset (Fin m)) ⊆ M.filter (fun f => u f = z ∨ v f = z) := by
          intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨he', hinc'⟩
          · exact Finset.mem_filter.mpr ⟨heM, Or.inl h1⟩
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hc
        have := hM z; dsimp only [deg] at this; omega
      by_cases hzU : z ∈ U <;> by_cases hvU : v e ∈ U
      · have hncut : e ∉ cutOf u v U M := by simp [cutOf, h1, hzU, hvU]
        simp only [hzU, hvU, not_true_eq_false, false_and, or_false, true_and, true_iff]
        intro e' he'
        have he'M : e' ∈ M := (Finset.mem_filter.mp he').1
        exact ⟨fun h => hncut (hunique e' he'M (Or.inl h) ▸ he'), fun h => hncut (hunique e' he'M (Or.inr h) ▸ he')⟩
      · have hcut : e ∈ cutOf u v U M := by simp [cutOf, heM, h1, hzU, hvU]
        simp only [hzU, hvU, not_true_eq_false, false_and, or_false, true_and, false_iff, not_forall]
        exact ⟨e, hcut, fun h => h.1 h1⟩
      · have hcut : e ∈ cutOf u v U M := by simp [cutOf, heM, h1, hzU, hvU]
        simp only [hzU, hvU, false_and, false_or, not_false_eq_true, true_and, true_iff]
        exact ⟨e, hcut, Or.inl h1⟩
      · have hncut : e ∉ cutOf u v U M := by simp [cutOf, h1, hzU, hvU]
        simp only [hzU, hvU, false_and, false_or, not_false_eq_true, true_and, false_iff, not_exists]
        rintro e' ⟨he', hinc'⟩
        exact hncut (hunique e' (Finset.mem_filter.mp he').1 hinc' ▸ he')
    · have hpe := permOfMatching_apply_edge hno_loop hM heM
      have hpz : permOfMatching hno_loop hM z = u e := by rw [← h2, hpe.2]
      rw [hpz]
      have hunique : ∀ e' ∈ M, (u e' = z ∨ v e' = z) → e' = e := by
        intro e' he' hinc'
        by_contra hne
        have hsub : ({e', e} : Finset (Fin m)) ⊆ M.filter (fun f => u f = z ∨ v f = z) := by
          intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨he', hinc'⟩
          · exact Finset.mem_filter.mpr ⟨heM, Or.inr h2⟩
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hc
        have := hM z; dsimp only [deg] at this; omega
      by_cases hzU : z ∈ U <;> by_cases huU : u e ∈ U
      · have hncut : e ∉ cutOf u v U M := by simp [cutOf, h2, hzU, huU]
        simp only [hzU, huU, not_true_eq_false, false_and, or_false, true_and, true_iff]
        intro e' he'
        have he'M : e' ∈ M := (Finset.mem_filter.mp he').1
        exact ⟨fun h => hncut (hunique e' he'M (Or.inl h) ▸ he'), fun h => hncut (hunique e' he'M (Or.inr h) ▸ he')⟩
      · have hcut : e ∈ cutOf u v U M := by simp [cutOf, heM, h2, hzU, huU]
        simp only [hzU, huU, not_true_eq_false, false_and, or_false, true_and, false_iff, not_forall]
        exact ⟨e, hcut, fun h => h.2 h2⟩
      · have hcut : e ∈ cutOf u v U M := by simp [cutOf, heM, h2, hzU, huU]
        simp only [hzU, huU, false_and, false_or, not_false_eq_true, true_and, true_iff]
        exact ⟨e, hcut, Or.inr h2⟩
      · have hncut : e ∉ cutOf u v U M := by simp [cutOf, h2, hzU, huU]
        simp only [hzU, huU, false_and, false_or, not_false_eq_true, true_and, false_iff, not_exists]
        rintro e' ⟨he', hinc'⟩
        exact hncut (hunique e' (Finset.mem_filter.mp he').1 hinc' ▸ he')
  · have hfix := permOfMatching_apply_unmatched hno_loop hM (fun e heM => ⟨fun h => hzM ⟨e, heM, Or.inl h⟩, fun h => hzM ⟨e, heM, Or.inr h⟩⟩)
    rw [hfix]
    have hnone : ∀ e ∈ cutOf u v U M, u e ≠ z ∧ v e ≠ z := fun e he =>
      ⟨fun h => hzM ⟨e, (Finset.mem_filter.mp he).1, Or.inl h⟩,
       fun h => hzM ⟨e, (Finset.mem_filter.mp he).1, Or.inr h⟩⟩
    by_cases hzU : z ∈ U
    · simp only [hzU, not_true_eq_false, false_and, or_false, true_and, true_iff]; exact hnone
    · simp only [hzU, false_and, false_or, not_false_eq_true, true_and, false_iff, not_exists]
      rintro e ⟨he, h1 | h2⟩
      · exact (hnone e he).1 h1
      · exact (hnone e he).2 h2

private lemma image_eq_iff_cut_eq {n m : Nat} {u v : Fin m → Fin n}
    (hno_loop : ∀ e, u e ≠ v e)
    (hforest : ∀ F : Finset (Fin m), F.Nonempty → ∃ x, deg u v F x = 1)
    (U : Finset (Fin n)) {M1 M2 : Finset (Fin m)} (hM1 : isMatching u v M1) (hM2 : isMatching u v M2) :
    U.image (permOfMatching hno_loop hM1) = U.image (permOfMatching hno_loop hM2) ↔
    cutOf u v U M1 = cutOf u v U M2 := by
  constructor
  · intro heq
    by_contra hne
    let S := symmDiff (cutOf u v U M1) (cutOf u v U M2)
    have hSne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h; exact hne (symmDiff_eq_bot.mp h)
    obtain ⟨x, hx⟩ := hforest S hSne
    obtain ⟨e0, he0⟩ := Finset.card_pos.mp (by dsimp only [deg] at hx; omega : 0 < (S.filter (fun e => u e = x ∨ v e = x)).card)
    simp only [Finset.mem_filter] at he0
    have hinc0 : u e0 = x ∨ v e0 = x := he0.2
    -- Notice: every edge of cutOf M1 and cutOf M2 at x is UNIQUE since M1, M2 are matchings!
    have hdeg1_le : deg u v (cutOf u v U M1) x ≤ 1 := le_trans (deg_mono u v (Finset.filter_subset _ _) x) (hM1 x)
    have hdeg2_le : deg u v (cutOf u v U M2) x ≤ 1 := le_trans (deg_mono u v (Finset.filter_subset _ _) x) (hM2 x)
    have he0_sym : e0 ∈ symmDiff (cutOf u v U M1) (cutOf u v U M2) := he0.1
    rw [Finset.mem_symmDiff] at he0_sym
    -- WLOG one of cutOf M1, cutOf M2 has e0 at x and the OTHER has ZERO edges at x!
    have hcontra : ∀ (A B : Finset (Fin m)) (hA : isMatching u v A) (hB : isMatching u v B),
        e0 ∈ cutOf u v U A → e0 ∉ cutOf u v U B →
        deg u v (symmDiff (cutOf u v U A) (cutOf u v U B)) x = 1 →
        (x ∈ U.image (permOfMatching hno_loop hA) ↔
         x ∈ U.image (permOfMatching hno_loop hB)) → False := by
      intro A B hA hB he0A he0nB hdegS hiff
      -- Show B has NO edge in cutOf U B incident to x!
      have hB_none : ∀ e ∈ cutOf u v U B, u e ≠ x ∧ v e ≠ x := by
        intro e heB
        constructor <;> intro hx_eq
        · have he_ne : e ≠ e0 := fun h => he0nB (h ▸ heB)
          have he_notA : e ∉ cutOf u v U A := by
            intro heA
            have hsub : ({e, e0} : Finset (Fin m)) ⊆ A.filter (fun f => u f = x ∨ v f = x) := by
              intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
              rcases hf with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heA).1, Or.inl hx_eq⟩
              · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he0A).1, hinc0⟩
            have hc := Finset.card_le_card hsub; rw [Finset.card_pair he_ne] at hc
            have := hA x; dsimp only [deg] at this; omega
          have he_sym : e ∈ symmDiff (cutOf u v U A) (cutOf u v U B) :=
            Finset.mem_symmDiff.mpr (Or.inr ⟨heB, he_notA⟩)
          have he0_sym' : e0 ∈ symmDiff (cutOf u v U A) (cutOf u v U B) :=
            Finset.mem_symmDiff.mpr (Or.inl ⟨he0A, he0nB⟩)
          have hsub : ({e, e0} : Finset (Fin m)) ⊆ (symmDiff (cutOf u v U A) (cutOf u v U B)).filter (fun f => u f = x ∨ v f = x) := by
            intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨he_sym, Or.inl hx_eq⟩
            · exact Finset.mem_filter.mpr ⟨he0_sym', hinc0⟩
          have hc := Finset.card_le_card hsub; rw [Finset.card_pair he_ne] at hc
          dsimp only [deg] at hdegS; omega
        · have he_ne : e ≠ e0 := fun h => he0nB (h ▸ heB)
          have he_notA : e ∉ cutOf u v U A := by
            intro heA
            have hsub : ({e, e0} : Finset (Fin m)) ⊆ A.filter (fun f => u f = x ∨ v f = x) := by
              intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
              rcases hf with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heA).1, Or.inr hx_eq⟩
              · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he0A).1, hinc0⟩
            have hc := Finset.card_le_card hsub; rw [Finset.card_pair he_ne] at hc
            have := hA x; dsimp only [deg] at this; omega
          have he_sym : e ∈ symmDiff (cutOf u v U A) (cutOf u v U B) :=
            Finset.mem_symmDiff.mpr (Or.inr ⟨heB, he_notA⟩)
          have he0_sym' : e0 ∈ symmDiff (cutOf u v U A) (cutOf u v U B) :=
            Finset.mem_symmDiff.mpr (Or.inl ⟨he0A, he0nB⟩)
          have hsub : ({e, e0} : Finset (Fin m)) ⊆ (symmDiff (cutOf u v U A) (cutOf u v U B)).filter (fun f => u f = x ∨ v f = x) := by
            intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨he_sym, Or.inr hx_eq⟩
            · exact Finset.mem_filter.mpr ⟨he0_sym', hinc0⟩
          have hc := Finset.card_le_card hsub; rw [Finset.card_pair he_ne] at hc
          dsimp only [deg] at hdegS; omega
      rw [mem_image_permOfMatching hno_loop hA U x, mem_image_permOfMatching hno_loop hB U x] at hiff
      by_cases hxU : x ∈ U
      · have hB_in : (x ∈ U ∧ ∀ e ∈ cutOf u v U B, u e ≠ x ∧ v e ≠ x) ∨ (x ∉ U ∧ ∃ e ∈ cutOf u v U B, u e = x ∨ v e = x) :=
          Or.inl ⟨hxU, hB_none⟩
        rcases hiff.mpr hB_in with ⟨_, hA_none⟩ | ⟨hnxU, _⟩
        · rcases hinc0 with h1 | h2
          · exact (hA_none e0 he0A).1 h1
          · exact (hA_none e0 he0A).2 h2
        · exact hnxU hxU
      · have hA_in : (x ∈ U ∧ ∀ e ∈ cutOf u v U A, u e ≠ x ∧ v e ≠ x) ∨ (x ∉ U ∧ ∃ e ∈ cutOf u v U A, u e = x ∨ v e = x) :=
          Or.inr ⟨hxU, e0, he0A, hinc0⟩
        rcases hiff.mp hA_in with ⟨hxU', _⟩ | ⟨_, e, heB, h1 | h2⟩
        · exact hxU hxU'
        · exact (hB_none e heB).1 h1
        · exact (hB_none e heB).2 h2
    have hiff_x : x ∈ U.image (permOfMatching hno_loop hM1) ↔ x ∈ U.image (permOfMatching hno_loop hM2) := by
      rw [heq]
    rcases he0_sym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hcontra M1 M2 hM1 hM2 h1 h2 hx hiff_x
    · exact hcontra M2 M1 hM2 hM1 h1 h2 (by rwa [symmDiff_comm]) hiff_x.symm
  · intro hcut
    ext z
    rw [mem_image_permOfMatching hno_loop hM1 U z, mem_image_permOfMatching hno_loop hM2 U z, hcut]

private def evec {n m h : Nat} (u v : Fin m → Fin n) (P : Fin h → Finset (Fin n)) (e : Fin m) (j : Fin h) : ZMod 2 :=
  (if u e ∈ P j then 1 else 0) + (if v e ∈ P j then 1 else 0)

private lemma parity_of_matching {n m h : Nat} {u v : Fin m → Fin n}
    (hno_loop : ∀ e, u e ≠ v e) (P : Fin h → Finset (Fin n)) (U : Finset (Fin n))
    {M : Finset (Fin m)} (hM : isMatching u v M) (j : Fin h) :
    (((U.image (permOfMatching hno_loop hM)) ∩ P j).card : ZMod 2) =
    ((U ∩ P j).card : ZMod 2) + ∑ e ∈ cutOf u v U M, evec u v P e j := by
  have hcard_sum : ∀ S : Finset (Fin n), ((S ∩ P j).card : ZMod 2) =
      ∑ x ∈ (Finset.univ : Finset (Fin n)), if x ∈ S ∧ x ∈ P j then (1 : ZMod 2) else 0 := by
    intro S
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext x; simp
  rw [hcard_sum, hcard_sum]
  -- Expand ∑ e ∈ cutOf u v U M, evec u v P e j as ∑ x ∈ univ, if (∃ e ∈ cutOf, u e = x ∨ v e = x) ∧ x ∈ P j then 1 else 0!
  have hsum_cut : (∑ e ∈ cutOf u v U M, evec u v P e j) =
      ∑ x : Fin n, if (∃ e ∈ cutOf u v U M, u e = x ∨ v e = x) ∧ x ∈ P j then (1 : ZMod 2) else 0 := by
    have hdisj_e : ∀ x : Fin n,
        (∑ e ∈ cutOf u v U M, ((if u e = x ∧ u e ∈ P j then (1 : ZMod 2) else 0) +
                               (if v e = x ∧ v e ∈ P j then (1 : ZMod 2) else 0))) =
        if (∃ e ∈ cutOf u v U M, u e = x ∨ v e = x) ∧ x ∈ P j then (1 : ZMod 2) else 0 := by
      intro x
      by_cases hex : ∃ e ∈ cutOf u v U M, u e = x ∨ v e = x
      · rcases hex with ⟨e0, he0, hinc0⟩
        have hex' : ∃ e ∈ cutOf u v U M, u e = x ∨ v e = x := ⟨e0, he0, hinc0⟩
        have hunique : ∀ e ∈ cutOf u v U M, (u e = x ∨ v e = x) → e = e0 := by
          intro e he hinc
          by_contra hne
          have hsub : ({e, e0} : Finset (Fin m)) ⊆ M.filter (fun f => u f = x ∨ v f = x) := by
            intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, hinc⟩
            · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he0).1, hinc0⟩
          have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hc
          have := hM x; dsimp only [deg] at this; omega
        rw [Finset.sum_eq_single e0]
        · rcases hinc0 with h1 | h2
          · have h2 : v e0 ≠ x := fun h => hno_loop e0 (h1.trans h.symm)
            rw [h1]; by_cases hxP : x ∈ P j <;> simp [h2, hxP, hex']
          · have h1 : u e0 ≠ x := fun h => hno_loop e0 (h.trans h2.symm)
            rw [h2]; by_cases hxP : x ∈ P j <;> simp [h1, hxP, hex']
        · intro e he hne
          have hn1 : u e ≠ x := fun h => hne (hunique e he (Or.inl h))
          have hn2 : v e ≠ x := fun h => hne (hunique e he (Or.inr h))
          simp [hn1, hn2]
        · intro h; exact absurd he0 h
      · rw [if_neg (fun h => hex h.1)]
        apply Finset.sum_eq_zero; intro e he
        have hn1 : u e ≠ x := fun h => hex ⟨e, he, Or.inl h⟩
        have hn2 : v e ≠ x := fun h => hex ⟨e, he, Or.inr h⟩
        simp [hn1, hn2]
    calc (∑ e ∈ cutOf u v U M, evec u v P e j)
        = ∑ e ∈ cutOf u v U M, ∑ x : Fin n,
            ((if u e = x ∧ u e ∈ P j then (1 : ZMod 2) else 0) +
             (if v e = x ∧ v e ∈ P j then (1 : ZMod 2) else 0)) := by
          refine Finset.sum_congr rfl (fun e _ => ?_)
          rw [Finset.sum_add_distrib]
          have h1 : (∑ x : Fin n, if u e = x ∧ u e ∈ P j then (1 : ZMod 2) else 0) = if u e ∈ P j then 1 else 0 := by
            rw [Finset.sum_eq_single (u e)]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · simp
          have h2 : (∑ x : Fin n, if v e = x ∧ v e ∈ P j then (1 : ZMod 2) else 0) = if v e ∈ P j then 1 else 0 := by
            rw [Finset.sum_eq_single (v e)]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · simp
          rw [h1, h2]; rfl
      _ = ∑ x : Fin n, ∑ e ∈ cutOf u v U M,
            ((if u e = x ∧ u e ∈ P j then (1 : ZMod 2) else 0) +
             (if v e = x ∧ v e ∈ P j then (1 : ZMod 2) else 0)) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun x _ => hdisj_e x)
  rw [hsum_cut, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [mem_image_permOfMatching hno_loop hM U x]
  by_cases hxP : x ∈ P j
  · by_cases hxU : x ∈ U
    · by_cases hex : ∃ e ∈ cutOf u v U M, u e = x ∨ v e = x
      · have hnot : ¬ ∀ e ∈ cutOf u v U M, u e ≠ x ∧ v e ≠ x := by
          rcases hex with ⟨e, he, h1 | h2⟩
          · intro h; exact (h e he).1 h1
          · intro h; exact (h e he).2 h2
        simp only [hxP, hxU, hex, hnot, not_true_eq_false, false_and, or_false, and_true, and_false, ↓reduceIte]
        decide
      · have hall : ∀ e ∈ cutOf u v U M, u e ≠ x ∧ v e ≠ x := fun e he =>
          ⟨fun h => hex ⟨e, he, Or.inl h⟩, fun h => hex ⟨e, he, Or.inr h⟩⟩
        rw [if_pos ⟨Or.inl ⟨hxU, hall⟩, hxP⟩, if_pos ⟨hxU, hxP⟩, if_neg (fun h => hex h.1), add_zero]
    · by_cases hex : ∃ e ∈ cutOf u v U M, u e = x ∨ v e = x <;> simp [hxP, hxU, hex]
  · simp [hxP]

private lemma card_mod2_eq_iff_zmod2 (a b : Nat) :
    a % 2 = b % 2 ↔ (a : ZMod 2) = (b : ZMod 2) := by
  rw [ZMod.natCast_eq_natCast_iff']

-- Realize ANY edge vector map w on a forest as V (u e) + V (v e) = w e (over ZMod 2)!
private lemma exists_vertex_vec {n m h : Nat} {u v : Fin m → Fin n}
    (hno_loop : ∀ e, u e ≠ v e)
    (hforest : ∀ F : Finset (Fin m), F.Nonempty → ∃ x, deg u v F x = 1)
    (w : Fin m → Fin h → ZMod 2) :
    ∃ V : Fin n → Fin h → ZMod 2, ∀ e : Fin m, ∀ j : Fin h, V (u e) j + V (v e) j = w e j := by
  suffices ∀ (k : Nat) (F : Finset (Fin m)), F.card = k →
      ∃ V : Fin n → Fin h → ZMod 2, ∀ e ∈ F, ∀ j : Fin h, V (u e) j + V (v e) j = w e j by
    obtain ⟨V, hV⟩ := this Finset.univ.card Finset.univ rfl
    exact ⟨V, fun e => hV e (Finset.mem_univ _)⟩
  intro k
  induction k with
  | zero =>
    intro F hF
    rw [Finset.card_eq_zero] at hF; subst hF
    exact ⟨fun _ _ => 0, fun e he => absurd he (Finset.notMem_empty _)⟩
  | succ k ih =>
    intro F hF
    obtain ⟨x, hx⟩ := hforest F (Finset.card_pos.mp (by omega))
    obtain ⟨e0, he0⟩ := Finset.card_pos.mp (by dsimp only [deg] at hx; omega : 0 < (F.filter (fun e => u e = x ∨ v e = x)).card)
    simp only [Finset.mem_filter] at he0
    have hcard_er : (F.erase e0).card = k := by
      have := Finset.card_erase_add_one he0.1; omega
    obtain ⟨V', hV'⟩ := ih (F.erase e0) hcard_er
    have hx_not_er : ∀ e ∈ F.erase e0, u e ≠ x ∧ v e ≠ x := by
      intro e he
      have he_ne : e ≠ e0 := (Finset.mem_erase.mp he).1
      have heF : e ∈ F := (Finset.mem_erase.mp he).2
      constructor <;> intro hinc
      · have hsub : ({e, e0} : Finset (Fin m)) ⊆ F.filter (fun f => u f = x ∨ v f = x) := by
          intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨heF, Or.inl hinc⟩
          · exact Finset.mem_filter.mpr ⟨he0.1, he0.2⟩
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair he_ne] at hc
        dsimp only [deg] at hx; omega
      · have hsub : ({e, e0} : Finset (Fin m)) ⊆ F.filter (fun f => u f = x ∨ v f = x) := by
          intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨heF, Or.inr hinc⟩
          · exact Finset.mem_filter.mpr ⟨he0.1, he0.2⟩
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair he_ne] at hc
        dsimp only [deg] at hx; omega
    let y := if u e0 = x then v e0 else u e0
    let V : Fin n → Fin h → ZMod 2 := fun z j => if z = x then V' y j + w e0 j else V' z j
    refine ⟨V, fun e he j => ?_⟩
    by_cases he_eq : e = e0
    · subst he_eq
      rcases he0.2 with h1 | h2
      · have hy : y = v e := if_pos h1
        have hvne : v e ≠ x := fun h => hno_loop e (h1.trans h.symm)
        simp only [V, h1, ↓reduceIte, hvne, hy]
        have h2z : ∀ a : ZMod 2, a + a = 0 := by decide
        calc V' (v e) j + w e j + V' (v e) j = (V' (v e) j + V' (v e) j) + w e j := by ring
          _ = 0 + w e j := by rw [h2z]
          _ = w e j := zero_add _
      · have hune : u e ≠ x := fun h => hno_loop e (h.trans h2.symm)
        have hy : y = u e := if_neg hune
        simp only [V, h2, ↓reduceIte, hune, hy]
        have h2z : ∀ a : ZMod 2, a + a = 0 := by decide
        calc V' (u e) j + (V' (u e) j + w e j) = (V' (u e) j + V' (u e) j) + w e j := by ring
          _ = 0 + w e j := by rw [h2z]
          _ = w e j := zero_add _
    · have he_er : e ∈ F.erase e0 := Finset.mem_erase.mpr ⟨he_eq, he⟩
      have hne := hx_not_er e he_er
      simp only [V, hne.1, hne.2, ↓reduceIte]
      exact hV' e he_er j

-- =========================================================================
-- PART 1: Permanent row tree <-> ∀ i, deg univ i + 1 ≤ 2^h
-- =========================================================================

private lemma tree_contains_singletons {n : Nat} (T : Finset (Finset (Fin n)))
    (hnonempty : ∀ U ∈ T, U.Nonempty)
    (hsplit : ∀ U ∈ T, 2 ≤ U.card → ∃ L ∈ T, ∃ R ∈ T, Disjoint L R ∧ L ∪ R = U) :
    ∀ U ∈ T, ∀ i ∈ U, ({i} : Finset (Fin n)) ∈ T := by
  intro U
  obtain ⟨k, hk⟩ : ∃ k, U.card = k := ⟨U.card, rfl⟩
  induction k using Nat.strong_induction_on generalizing U with
  | ind k ih =>
    intro hUT i hiU
    by_cases hk1 : k = 1
    · have heq : U = {i} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hiU, fun y hy => by
        by_contra hne
        have hsub : ({i, y} : Finset (Fin n)) ⊆ U := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl; exact hiU; exact hy
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair (Ne.symm hne), hk] at hc; omega⟩
      rwa [← heq]
    · have hk_pos : 0 < k := by rw [← hk]; exact Finset.card_pos.mpr (hnonempty U hUT)
      obtain ⟨L, hLT, R, hRT, hdisj, hunion⟩ := hsplit U hUT (by omega)
      have hcard_sum : L.card + R.card = k := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, hk]
      have hL_pos : 0 < L.card := Finset.card_pos.mpr (hnonempty L hLT)
      have hR_pos : 0 < R.card := Finset.card_pos.mpr (hnonempty R hRT)
      rw [← hunion, Finset.mem_union] at hiU
      rcases hiU with hiL | hiR
      · exact ih L.card (by omega) L rfl hLT i hiL
      · exact ih R.card (by omega) R rfl hRT i hiR

private lemma part1_fwd {n m h : Nat} {u v : Fin m → Fin n}
    (hno_loop : ∀ e, u e ≠ v e)
    (hforest : ∀ F : Finset (Fin m), F.Nonempty → ∃ x, deg u v F x = 1)
    (P : Fin h → Finset (Fin n)) (T : Finset (Finset (Fin n)))
    (huniv : Finset.univ ∈ T)
    (hT : ∀ U ∈ T, U.Nonempty ∧
      ∀ π ρ : Equiv.Perm (Fin n),
        (∀ i, π i = i ∨ ∃ e, (u e = i ∧ v e = π i) ∨ (v e = i ∧ u e = π i)) →
        (∀ i, ρ i = i ∨ ∃ e, (u e = i ∧ v e = ρ i) ∨ (v e = i ∧ u e = ρ i)) →
        (∀ j, ((U.image π) ∩ P j).card % 2 = ((U.image ρ) ∩ P j).card % 2) →
        U.image π = U.image ρ)
    (hsplit : ∀ U ∈ T, 2 ≤ U.card → ∃ L ∈ T, ∃ R ∈ T, Disjoint L R ∧ L ∪ R = U) :
    ∀ i : Fin n, deg u v Finset.univ i + 1 ≤ 2 ^ h := by
  intro i
  have hsing : ({i} : Finset (Fin n)) ∈ T :=
    tree_contains_singletons T (fun U hU => (hT U hU).1) hsplit Finset.univ huniv i (Finset.mem_univ i)
  have hreads := (hT {i} hsing).2
  let incE : Finset (Fin m) := Finset.univ.filter (fun e => u e = i ∨ v e = i)
  let M_of : Option incE → Finset (Fin m)
    | none => ∅
    | some e => {e.1}
  have hM_match : ∀ o : Option incE, isMatching u v (M_of o) := by
    intro o x
    cases o with
    | none => simp [M_of, deg]
    | some e =>
      dsimp only [M_of, deg]
      exact le_trans (Finset.card_filter_le _ _) (by simp)
  let phi : Option incE → (Fin h → ZMod 2) := fun o j =>
    ((({i} : Finset (Fin n)).image (permOfMatching hno_loop (hM_match o)) ∩ P j).card : ZMod 2)
  have hphi_inj : Function.Injective phi := by
    intro o1 o2 hEq
    have hmod : ∀ j, ((({i} : Finset (Fin n)).image (permOfMatching hno_loop (hM_match o1)) ∩ P j).card) % 2 =
        ((({i} : Finset (Fin n)).image (permOfMatching hno_loop (hM_match o2)) ∩ P j).card) % 2 := fun j =>
      (card_mod2_eq_iff_zmod2 _ _).mpr (congrFun hEq j)
    have himg := hreads (permOfMatching hno_loop (hM_match o1)) (permOfMatching hno_loop (hM_match o2))
      (permOfMatching_good hno_loop (hM_match o1)) (permOfMatching_good hno_loop (hM_match o2)) hmod
    have hcut := (image_eq_iff_cut_eq hno_loop hforest {i} (hM_match o1) (hM_match o2)).mp himg
    have hcut_eq : ∀ o : Option incE, cutOf u v {i} (M_of o) = M_of o := by
      intro o
      cases o with
      | none => simp [cutOf, M_of]
      | some e =>
        ext f
        simp only [cutOf, M_of, Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro rfl
        rcases (Finset.mem_filter.mp e.2).2 with hu | hv
        · exact Or.inl ⟨hu, fun h => hno_loop e.1 (hu.trans h.symm)⟩
        · exact Or.inr ⟨hv, fun h => hno_loop e.1 (h.trans hv.symm)⟩
    rw [hcut_eq o1, hcut_eq o2] at hcut
    cases o1 with
    | none =>
      cases o2 with
      | none => rfl
      | some e2 => exact absurd hcut.symm (Finset.singleton_ne_empty e2.1)
    | some e1 =>
      cases o2 with
      | none => exact absurd hcut (Finset.singleton_ne_empty e1.1)
      | some e2 =>
        have : e1.1 = e2.1 := Finset.singleton_injective hcut
        exact congrArg some (Subtype.ext this)
  have hle := Fintype.card_le_of_injective phi hphi_inj
  simp only [Fintype.card_option, Fintype.card_coe, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hle
  exact hle

-- Distance-2 coloring of a forest using 2^h colors (Fin h → ZMod 2)
private lemma exists_dist2_coloring {n m h : Nat} {u v : Fin m → Fin n}
    (hno_loop : ∀ e, u e ≠ v e)
    (hforest : ∀ F : Finset (Fin m), F.Nonempty → ∃ x, deg u v F x = 1)
    (hdeg_le : ∀ i : Fin n, deg u v Finset.univ i + 1 ≤ 2 ^ h) :
    ∃ V : Fin n → Fin h → ZMod 2,
      (∀ e : Fin m, V (u e) ≠ V (v e)) ∧
      (∀ e1 e2 : Fin m, e1 ≠ e2 →
        (u e1 = u e2 → V (v e1) ≠ V (v e2)) ∧
        (u e1 = v e2 → V (v e1) ≠ V (u e2)) ∧
        (v e1 = u e2 → V (u e1) ≠ V (v e2)) ∧
        (v e1 = v e2 → V (u e1) ≠ V (u e2))) := by
  suffices ∀ (k : Nat) (F : Finset (Fin m)), F.card = k →
      ∃ V : Fin n → Fin h → ZMod 2,
        (∀ e ∈ F, V (u e) ≠ V (v e)) ∧
        (∀ e1 ∈ F, ∀ e2 ∈ F, e1 ≠ e2 →
          (u e1 = u e2 → V (v e1) ≠ V (v e2)) ∧
          (u e1 = v e2 → V (v e1) ≠ V (u e2)) ∧
          (v e1 = u e2 → V (u e1) ≠ V (v e2)) ∧
          (v e1 = v e2 → V (u e1) ≠ V (u e2))) by
    obtain ⟨V, h1, h2⟩ := this Finset.univ.card Finset.univ rfl
    exact ⟨V, fun e => h1 e (Finset.mem_univ _), fun e1 e2 hne => h2 e1 (Finset.mem_univ _) e2 (Finset.mem_univ _) hne⟩
  intro k
  induction k with
  | zero =>
    intro F hF; rw [Finset.card_eq_zero] at hF; subst hF
    exact ⟨fun _ _ => 0, fun e he => absurd he (Finset.notMem_empty _), fun e1 he1 => absurd he1 (Finset.notMem_empty _)⟩
  | succ k ih =>
    intro F hF
    obtain ⟨x, hx⟩ := hforest F (Finset.card_pos.mp (by omega))
    obtain ⟨e0, he0⟩ := Finset.card_pos.mp (by dsimp only [deg] at hx; omega : 0 < (F.filter (fun e => u e = x ∨ v e = x)).card)
    simp only [Finset.mem_filter] at he0
    have hcard_er : (F.erase e0).card = k := by have := Finset.card_erase_add_one he0.1; omega
    obtain ⟨V', hV1, hV2⟩ := ih (F.erase e0) hcard_er
    have hx_not_er : ∀ e ∈ F.erase e0, u e ≠ x ∧ v e ≠ x := by
      intro e he
      have he_ne : e ≠ e0 := (Finset.mem_erase.mp he).1
      have heF : e ∈ F := (Finset.mem_erase.mp he).2
      constructor <;> intro hinc
      · have hsub : ({e, e0} : Finset (Fin m)) ⊆ F.filter (fun f => u f = x ∨ v f = x) := by
          intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨heF, Or.inl hinc⟩
          · exact Finset.mem_filter.mpr ⟨he0.1, he0.2⟩
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair he_ne] at hc
        dsimp only [deg] at hx; omega
      · have hsub : ({e, e0} : Finset (Fin m)) ⊆ F.filter (fun f => u f = x ∨ v f = x) := by
          intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨heF, Or.inr hinc⟩
          · exact Finset.mem_filter.mpr ⟨he0.1, he0.2⟩
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair he_ne] at hc
        dsimp only [deg] at hx; omega
    let y : Fin n := if u e0 = x then v e0 else u e0
    have hy_inc : u e0 = y ∨ v e0 = y := by
      rcases he0.2 with h1 | h2
      · right; simp [y, h1]
      · left; have hu : u e0 ≠ x := fun h => hno_loop e0 (h.trans h2.symm); simp [y, hu]
    have hy_ne_x : y ≠ x := by
      rcases he0.2 with h1 | h2
      · simp only [y, h1, ↓reduceIte]; exact fun h => hno_loop e0 (h1.trans h.symm)
      · have hu : u e0 ≠ x := fun h => hno_loop e0 (h.trans h2.symm)
        simp only [y, hu, ↓reduceIte]; exact hu
    -- Forbidden colors for x: V' y AND V' (other e y) for all e ∈ (F.erase e0).filter (inc y)!
    let incY : Finset (Fin m) := (F.erase e0).filter (fun e => u e = y ∨ v e = y)
    let forb : Finset (Fin h → ZMod 2) := insert (V' y) (incY.image (fun e => V' (if u e = y then v e else u e)))
    have hforb_card : forb.card < 2 ^ h := by
      have h1 : forb.card ≤ incY.card + 1 :=
        le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (Finset.card_image_le) 1)
      have hincY_lt : incY.card + 1 ≤ deg u v Finset.univ y := by
        have hsub : insert e0 incY ⊆ Finset.univ.filter (fun e => u e = y ∨ v e = y) := by
          intro e he; simp only [Finset.mem_insert, incY, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and] at he ⊢
          rcases he with rfl | ⟨_, hinc⟩; exact hy_inc; exact hinc
        have he0_not : e0 ∉ incY := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem he0_not] at hc
        exact hc
      have hdy := hdeg_le y
      omega
    have hex_col : ∃ c : Fin h → ZMod 2, c ∉ forb := by
      by_contra hall; push_neg at hall
      have hu : Finset.univ ⊆ forb := fun c _ => hall c
      have hc := Finset.card_le_card hu
      simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hc
      omega
    obtain ⟨c, hc_nf⟩ := hex_col
    have hc_ne_y : c ≠ V' y := fun h => hc_nf (h ▸ Finset.mem_insert_self _ _)
    have hc_ne_nb : ∀ e ∈ incY, c ≠ V' (if u e = y then v e else u e) := fun e he h =>
      hc_nf (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e, he, h.symm⟩))
    let V : Fin n → Fin h → ZMod 2 := fun z => if z = x then c else V' z
    refine ⟨V, ?_, ?_⟩
    · intro e heF
      by_cases he : e = e0
      · subst he
        rcases he0.2 with h1 | h2
        · have hy : y = v e := if_pos h1
          have hvne : v e ≠ x := fun h => hno_loop e (h1.trans h.symm)
          simp only [V, h1, ↓reduceIte, hvne]; rwa [← hy]
        · have hune : u e ≠ x := fun h => hno_loop e (h.trans h2.symm)
          have hy : y = u e := if_neg hune
          simp only [V, h2, ↓reduceIte, hune]; rw [← hy]; exact hc_ne_y.symm
      · have her : e ∈ F.erase e0 := Finset.mem_erase.mpr ⟨he, heF⟩
        have hne := hx_not_er e her
        simp only [V, hne.1, hne.2, ↓reduceIte]
        exact hV1 e her
    · intro e1 he1 e2 he2 hne12
      -- Helper for when one edge is e0 and the other is e ∈ F.erase e0 sharing endpoint y!
      have hpair_e0 : ∀ e ∈ F.erase e0,
          (u e0 = u e → V (v e0) ≠ V (v e)) ∧
          (u e0 = v e → V (v e0) ≠ V (u e)) ∧
          (v e0 = u e → V (u e0) ≠ V (v e)) ∧
          (v e0 = v e → V (u e0) ≠ V (u e)) := by
        intro e her
        have hne_x := hx_not_er e her
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · have hux : u e0 ≠ x := fun hx' => hne_x.1 (h.symm.trans hx')
          have hvx : v e0 = x := he0.2.resolve_left hux
          have hy_eq : y = u e0 := if_neg hux
          have he_incY : e ∈ incY := Finset.mem_filter.mpr ⟨her, Or.inl (h.symm.trans hy_eq.symm)⟩
          have hc' := hc_ne_nb e he_incY
          rw [if_pos (h.symm.trans hy_eq.symm)] at hc'
          simp only [V, hvx, ↓reduceIte, hne_x.2]; exact hc'
        · have hux : u e0 ≠ x := fun hx' => hne_x.2 (h.symm.trans hx')
          have hvx : v e0 = x := he0.2.resolve_left hux
          have hy_eq : y = u e0 := if_neg hux
          have he_incY : e ∈ incY := Finset.mem_filter.mpr ⟨her, Or.inr (h.symm.trans hy_eq.symm)⟩
          have hc' := hc_ne_nb e he_incY
          have hne_uy : u e ≠ y := fun h' => hno_loop e (h'.trans (hy_eq.trans h))
          rw [if_neg hne_uy] at hc'
          simp only [V, hvx, ↓reduceIte, hne_x.1]; exact hc'
        · have hvx : v e0 ≠ x := fun hx' => hne_x.1 (h.symm.trans hx')
          have hux : u e0 = x := he0.2.resolve_right hvx
          have hy_eq : y = v e0 := if_pos hux
          have he_incY : e ∈ incY := Finset.mem_filter.mpr ⟨her, Or.inl (h.symm.trans hy_eq.symm)⟩
          have hc' := hc_ne_nb e he_incY
          rw [if_pos (h.symm.trans hy_eq.symm)] at hc'
          simp only [V, hux, ↓reduceIte, hne_x.2]; exact hc'
        · have hvx : v e0 ≠ x := fun hx' => hne_x.2 (h.symm.trans hx')
          have hux : u e0 = x := he0.2.resolve_right hvx
          have hy_eq : y = v e0 := if_pos hux
          have he_incY : e ∈ incY := Finset.mem_filter.mpr ⟨her, Or.inr (h.symm.trans hy_eq.symm)⟩
          have hc' := hc_ne_nb e he_incY
          have hne_uy : u e ≠ y := fun h' => hno_loop e (h'.trans (hy_eq.trans h))
          rw [if_neg hne_uy] at hc'
          simp only [V, hux, ↓reduceIte, hne_x.1]; exact hc'
      by_cases h1 : e1 = e0
      · subst h1
        exact hpair_e0 e2 (Finset.mem_erase.mpr ⟨Ne.symm hne12, he2⟩)
      · by_cases h2 : e2 = e0
        · subst h2
          have hp := hpair_e0 e1 (Finset.mem_erase.mpr ⟨h1, he1⟩)
          exact ⟨fun h => (hp.1 h.symm).symm, fun h => (hp.2.2.1 h.symm).symm,
                 fun h => (hp.2.1 h.symm).symm, fun h => (hp.2.2.2 h.symm).symm⟩
        · have her1 : e1 ∈ F.erase e0 := Finset.mem_erase.mpr ⟨h1, he1⟩
          have her2 : e2 ∈ F.erase e0 := Finset.mem_erase.mpr ⟨h2, he2⟩
          have hn1 := hx_not_er e1 her1
          have hn2 := hx_not_er e2 her2
          have hp := hV2 e1 her1 e2 her2 hne12
          simp only [V, hn1.1, hn1.2, hn2.1, hn2.2, ↓reduceIte]
          exact hp

-- Leaf-insertion construction of a binary tree T on S with star-cuts!
private lemma exists_star_tree {n m : Nat} {u v : Fin m → Fin n}
    (hno_loop : ∀ e, u e ≠ v e)
    (hforest : ∀ F : Finset (Fin m), F.Nonempty → ∃ x, deg u v F x = 1) :
    ∀ (k : Nat) (S : Finset (Fin n)), S.card = k → S.Nonempty →
      ∃ T : Finset (Finset (Fin n)), S ∈ T ∧
        (∀ U ∈ T, U.Nonempty ∧ U ⊆ S ∧
          ∃ c : Fin n, ∀ e : Fin m, u e ∈ S → v e ∈ S →
            ((u e ∈ U ∧ v e ∉ U) ∨ (v e ∈ U ∧ u e ∉ U)) → u e = c ∨ v e = c) ∧
        (∀ U ∈ T, 2 ≤ U.card → ∃ L ∈ T, ∃ R ∈ T, Disjoint L R ∧ L ∪ R = U) := by
  intro k
  induction k with
  | zero => intro S hS hne; have := Finset.card_pos.mpr hne; omega
  | succ k ih =>
    intro S hS hSne
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hS
      refine ⟨{{x}}, Finset.mem_singleton_self _, ?_, ?_⟩
      · intro U hU; rw [Finset.mem_singleton] at hU; subst hU
        exact ⟨Finset.singleton_nonempty x, Finset.Subset.refl _, x, fun e hu hv hcut => by
          rcases hcut with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inl (Finset.mem_singleton.mp h1)
          · exact Or.inr (Finset.mem_singleton.mp h1)⟩
      · intro U hU hge; rw [Finset.mem_singleton] at hU; subst hU; simp at hge
    · let Fsub : Finset (Fin m) := Finset.univ.filter (fun e => u e ∈ S ∧ v e ∈ S)
      by_cases hFsub : Fsub.Nonempty
      · -- Pick a leaf x of Fsub with unique incident edge e0 = {x, y} in Fsub!
        obtain ⟨x, hx⟩ := hforest Fsub hFsub
        obtain ⟨e0, he0⟩ := Finset.card_pos.mp (by dsimp only [deg] at hx; omega : 0 < (Fsub.filter (fun e => u e = x ∨ v e = x)).card)
        simp only [Finset.mem_filter, Fsub, Finset.mem_univ, true_and] at he0
        have hxS : x ∈ S := by rcases he0.2 with rfl | rfl; exact he0.1.1; exact he0.1.2
        let y : Fin n := if u e0 = x then v e0 else u e0
        have hyS : y ∈ S := by
          dsimp only [y]; split_ifs; exact he0.1.2; exact he0.1.1
        have hy_ne_x : y ≠ x := by
          rcases he0.2 with h1 | h2
          · simp only [y, h1, ↓reduceIte]; exact fun h => hno_loop e0 (h1.trans h.symm)
          · have h1 : u e0 ≠ x := fun h => hno_loop e0 (h.trans h2.symm)
            simp only [y, h1, ↓reduceIte]; exact h1
        have hx_unique : ∀ e : Fin m, u e ∈ S → v e ∈ S → (u e = x ∨ v e = x) → e = e0 := by
          intro e huS hvS hinc
          by_contra hne
          have hsub : ({e, e0} : Finset (Fin m)) ⊆ Fsub.filter (fun f => u f = x ∨ v f = x) := by
            intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS, hvS⟩, hinc⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he0.1⟩, he0.2⟩
          have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hc
          dsimp only [deg] at hx; omega
        have he0_ends : (u e0 = x ∧ v e0 = y) ∨ (v e0 = x ∧ u e0 = y) := by
          rcases he0.2 with h1 | h2
          · left; exact ⟨h1, by simp [y, h1]⟩
          · right; have hu : u e0 ≠ x := fun h => hno_loop e0 (h.trans h2.symm); exact ⟨h2, by simp [y, hu]⟩
        -- Apply IH to S.erase x!
        have hcard_er : (S.erase x).card = k := by have := Finset.card_erase_add_one hxS; omega
        have hne_er : (S.erase x).Nonempty := ⟨y, Finset.mem_erase.mpr ⟨hy_ne_x, hyS⟩⟩
        obtain ⟨T', hS'_mem, hT'_prop, hT'_split⟩ := ih (S.erase x) hcard_er hne_er
        let liftU (U : Finset (Fin n)) : Finset (Fin n) := if y ∈ U then insert x U else U
        let T : Finset (Finset (Fin n)) := insert {x} (insert {y} (T'.image liftU))
        have hy_in_S' : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hy_ne_x, hyS⟩
        have hlift_S' : liftU (S.erase x) = S := by
          simp only [liftU, hy_in_S', ↓reduceIte, Finset.insert_erase hxS]
        refine ⟨T, ?_, ?_, ?_⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨S.erase x, hS'_mem, hlift_S'⟩))
        · intro U hU
          simp only [T, Finset.mem_insert, Finset.mem_image] at hU
          rcases hU with rfl | rfl | ⟨U', hU'T, rfl⟩
          · refine ⟨Finset.singleton_nonempty x, Finset.singleton_subset_iff.mpr hxS, x, fun e _ _ hcut => ?_⟩
            rcases hcut with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inl (Finset.mem_singleton.mp h1)
            · exact Or.inr (Finset.mem_singleton.mp h1)
          · refine ⟨Finset.singleton_nonempty y, Finset.singleton_subset_iff.mpr hyS, y, fun e _ _ hcut => ?_⟩
            rcases hcut with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inl (Finset.mem_singleton.mp h1)
            · exact Or.inr (Finset.mem_singleton.mp h1)
          · obtain ⟨hU'ne, hU'sub, c, hc⟩ := hT'_prop U' hU'T
            have hx_notU' : x ∉ U' := fun h => (Finset.notMem_erase x S) (hU'sub h)
            by_cases hyU' : y ∈ U'
            · simp only [liftU, hyU', ↓reduceIte]
              refine ⟨Finset.insert_nonempty x U', Finset.insert_subset hxS (hU'sub.trans (Finset.erase_subset x S)), c, ?_⟩
              intro e huS hvS hcut
              by_cases hx_inc : u e = x ∨ v e = x
              · have he_eq : e = e0 := hx_unique e huS hvS hx_inc
                subst he_eq
                exfalso
                rcases he0_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rcases hcut with ⟨_, hnv⟩ | ⟨_, hnu⟩
                  · exact hnv (Finset.mem_insert_of_mem (h2 ▸ hyU'))
                  · exact hnu (h1 ▸ Finset.mem_insert_self x U')
                · rcases hcut with ⟨_, hnv⟩ | ⟨_, hnu⟩
                  · exact hnv (h1 ▸ Finset.mem_insert_self x U')
                  · exact hnu (Finset.mem_insert_of_mem (h2 ▸ hyU'))
              · push_neg at hx_inc
                have huS' : u e ∈ S.erase x := Finset.mem_erase.mpr ⟨hx_inc.1, huS⟩
                have hvS' : v e ∈ S.erase x := Finset.mem_erase.mpr ⟨hx_inc.2, hvS⟩
                have hcut' : (u e ∈ U' ∧ v e ∉ U') ∨ (v e ∈ U' ∧ u e ∉ U') := by
                  simp only [Finset.mem_insert, hx_inc.1, hx_inc.2, false_or] at hcut
                  exact hcut
                exact hc e huS' hvS' hcut'
            · simp only [liftU, hyU', ↓reduceIte]
              refine ⟨hU'ne, hU'sub.trans (Finset.erase_subset x S), c, ?_⟩
              intro e huS hvS hcut
              by_cases hx_inc : u e = x ∨ v e = x
              · have he_eq : e = e0 := hx_unique e huS hvS hx_inc
                subst he_eq
                exfalso
                rcases he0_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rcases hcut with ⟨hu, _⟩ | ⟨hv, _⟩
                  · exact hx_notU' (h1 ▸ hu)
                  · exact hyU' (h2 ▸ hv)
                · rcases hcut with ⟨hu, _⟩ | ⟨hv, _⟩
                  · exact hyU' (h2 ▸ hu)
                  · exact hx_notU' (h1 ▸ hv)
              · push_neg at hx_inc
                exact hc e (Finset.mem_erase.mpr ⟨hx_inc.1, huS⟩) (Finset.mem_erase.mpr ⟨hx_inc.2, hvS⟩) hcut
        · intro U hU hge2
          simp only [T, Finset.mem_insert, Finset.mem_image] at hU
          rcases hU with rfl | rfl | ⟨U', hU'T, rfl⟩
          · simp at hge2
          · simp at hge2
          · have hx_notU' : x ∉ U' := fun h => (Finset.notMem_erase x S) ((hT'_prop U' hU'T).2.1 h)
            by_cases hyU' : y ∈ U'
            · simp only [liftU, hyU', ↓reduceIte] at hge2 ⊢
              by_cases hU'1 : U'.card = 1
              · have hU'eq : U' = {y} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hyU', fun z hz => by
                  by_contra hne
                  have hsub : ({y, z} : Finset (Fin n)) ⊆ U' := by
                    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                    rcases hw with rfl | rfl; exact hyU'; exact hz
                  have hc := Finset.card_le_card hsub; rw [Finset.card_pair (Ne.symm hne), hU'1] at hc; omega⟩
                rw [hU'eq]
                refine ⟨{x}, Finset.mem_insert_self _ _, {y}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_, ?_⟩
                · simp [hy_ne_x.symm]
                · ext z; simp
              · have hU'pos : 0 < U'.card := Finset.card_pos.mpr (hT'_prop U' hU'T).1
                obtain ⟨L', hL'T, R', hR'T, hdisj, hunion⟩ := hT'_split U' hU'T (by omega)
                rw [← hunion, Finset.mem_union] at hyU'
                rcases hyU' with hyL | hyR
                · have hnyR : y ∉ R' := Finset.disjoint_left.mp hdisj hyL
                  have hnxR : x ∉ R' := fun h => hx_notU' (hunion ▸ Finset.mem_union_right L' h)
                  refine ⟨liftU L', Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨L', hL'T, rfl⟩)),
                          liftU R', Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨R', hR'T, rfl⟩)), ?_, ?_⟩
                  · simp only [liftU, hyL, hnyR, ↓reduceIte, Finset.disjoint_insert_left]
                    exact ⟨hnxR, hdisj⟩
                  · simp only [liftU, hyL, hnyR, ↓reduceIte, Finset.insert_union, hunion]
                · have hnyL : y ∉ L' := Finset.disjoint_right.mp hdisj hyR
                  have hnxL : x ∉ L' := fun h => hx_notU' (hunion ▸ Finset.mem_union_left R' h)
                  refine ⟨liftU L', Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨L', hL'T, rfl⟩)),
                          liftU R', Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨R', hR'T, rfl⟩)), ?_, ?_⟩
                  · simp only [liftU, hnyL, hyR, ↓reduceIte, Finset.disjoint_insert_right]
                    exact ⟨hnxL, hdisj⟩
                  · simp only [liftU, hnyL, hyR, ↓reduceIte, Finset.union_insert, hunion]
            · simp only [liftU, hyU', ↓reduceIte] at hge2 ⊢
              obtain ⟨L', hL'T, R', hR'T, hdisj, hunion⟩ := hT'_split U' hU'T hge2
              have hnyL : y ∉ L' := fun h => hyU' (hunion ▸ Finset.mem_union_left R' h)
              have hnyR : y ∉ R' := fun h => hyU' (hunion ▸ Finset.mem_union_right L' h)
              refine ⟨liftU L', Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨L', hL'T, rfl⟩)),
                      liftU R', Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨R', hR'T, rfl⟩)), ?_, ?_⟩
              · simp only [liftU, hnyL, hnyR, ↓reduceIte]; exact hdisj
              · simp only [liftU, hnyL, hnyR, ↓reduceIte]; exact hunion
      · -- Fsub is empty (no edges inside S): pick any x ∈ S and split S = {x} ∪ (S.erase x)!
        obtain ⟨x, hxS⟩ := hSne
        have hcard_er : (S.erase x).card = k := by have := Finset.card_erase_add_one hxS; omega
        have hne_er : (S.erase x).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨T', hS'_mem, hT'_prop, hT'_split⟩ := ih (S.erase x) hcard_er hne_er
        have hno_edge : ∀ e : Fin m, u e ∈ S → v e ∈ S → False := fun e hu hv =>
          hFsub ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv⟩⟩
        refine ⟨insert S (insert {x} T'), Finset.mem_insert_self _ _, ?_, ?_⟩
        · intro U hU
          simp only [Finset.mem_insert] at hU
          rcases hU with rfl | rfl | hU'
          · exact ⟨⟨x, hxS⟩, Finset.Subset.refl _, x, fun e hu hv _ => absurd (hno_edge e hu hv) False.elim⟩
          · exact ⟨Finset.singleton_nonempty x, Finset.singleton_subset_iff.mpr hxS, x, fun e hu hv _ => absurd (hno_edge e hu hv) False.elim⟩
          · exact ⟨(hT'_prop U hU').1, (hT'_prop U hU').2.1.trans (Finset.erase_subset x S), x, fun e hu hv _ => absurd (hno_edge e hu hv) False.elim⟩
        · intro U hU hge2
          simp only [Finset.mem_insert] at hU
          rcases hU with hUS | hUx | hU'
          · rw [hUS]
            refine ⟨{x}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), S.erase x,
                    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hS'_mem), by simp, ?_⟩
            ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
            by_cases hzx : z = x
            · subst hzx; simp [hxS]
            · simp [hzx]
          · rw [hUx] at hge2; simp at hge2
          · obtain ⟨L, hLT, R, hRT, hdisj, hunion⟩ := hT'_split U hU' hge2
            exact ⟨L, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hLT),
                   R, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hRT), hdisj, hunion⟩

private lemma part1_bwd {n m h : Nat} {u v : Fin m → Fin n} (hn : 0 < n)
    (hno_loop : ∀ e, u e ≠ v e)
    (hforest : ∀ F : Finset (Fin m), F.Nonempty → ∃ x, deg u v F x = 1)
    (hdeg_le : ∀ i : Fin n, deg u v Finset.univ i + 1 ≤ 2 ^ h) :
    ∃ (P : Fin h → Finset (Fin n)) (T : Finset (Finset (Fin n))), Finset.univ ∈ T ∧
      (∀ U ∈ T, U.Nonempty ∧
        ∀ π ρ : Equiv.Perm (Fin n),
          (∀ i, π i = i ∨ ∃ e, (u e = i ∧ v e = π i) ∨ (v e = i ∧ u e = π i)) →
          (∀ i, ρ i = i ∨ ∃ e, (u e = i ∧ v e = ρ i) ∨ (v e = i ∧ u e = ρ i)) →
          (∀ j, ((U.image π) ∩ P j).card % 2 = ((U.image ρ) ∩ P j).card % 2) →
          U.image π = U.image ρ) ∧
      (∀ U ∈ T, 2 ≤ U.card → ∃ L ∈ T, ∃ R ∈ T, Disjoint L R ∧ L ∪ R = U) := by
  obtain ⟨V, hV1, hV2⟩ := exists_dist2_coloring hno_loop hforest hdeg_le
  let P : Fin h → Finset (Fin n) := fun j => Finset.univ.filter (fun x => V x j = 1)
  have hevec_eq : ∀ e : Fin m, ∀ j : Fin h, evec u v P e j = V (u e) j + V (v e) j := by
    intro e j
    simp only [evec, P, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : ∀ a : ZMod 2, (if a = 1 then (1 : ZMod 2) else 0) = a := by decide
    rw [h1, h1]
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨T, huniv_mem, hT_prop, hT_split⟩ :=
    exists_star_tree hno_loop hforest (Finset.univ : Finset (Fin n)).card Finset.univ rfl huniv_ne
  refine ⟨P, T, huniv_mem, ?_, hT_split⟩
  intro U hUT
  obtain ⟨hUne, _, c, hc⟩ := hT_prop U hUT
  refine ⟨hUne, ?_⟩
  intro π ρ hπ hρ hmod
  obtain ⟨M1, hM1, rfl⟩ := exists_matching_of_good hno_loop hforest π hπ
  obtain ⟨M2, hM2, rfl⟩ := exists_matching_of_good hno_loop hforest ρ hρ
  rw [image_eq_iff_cut_eq hno_loop hforest U hM1 hM2]
  have hsum_eq : ∀ j : Fin h, ∑ e ∈ cutOf u v U M1, evec u v P e j = ∑ e ∈ cutOf u v U M2, evec u v P e j := by
    intro j
    have h1 := parity_of_matching hno_loop P U hM1 j
    have h2 := parity_of_matching hno_loop P U hM2 j
    have hm := (card_mod2_eq_iff_zmod2 _ _).mp (hmod j)
    rw [h1, h2] at hm
    exact add_left_cancel hm
  -- Every cut edge is incident to c, so cutOf u v U M has card ≤ 1!
  have hcut_card : ∀ M : Finset (Fin m), isMatching u v M → (cutOf u v U M).card ≤ 1 := by
    intro M hM
    have hsub : cutOf u v U M ⊆ M.filter (fun e => u e = c ∨ v e = c) := by
      intro e he
      simp only [cutOf, Finset.mem_filter] at he ⊢
      exact ⟨he.1, hc e (Finset.mem_univ _) (Finset.mem_univ _) he.2⟩
    exact le_trans (Finset.card_le_card hsub) (hM c)
  have h1_le := hcut_card M1 hM1
  have h2_le := hcut_card M2 hM2
  -- Helper: evec P e ≠ 0!
  have hevec_ne0 : ∀ e : Fin m, ∃ j : Fin h, evec u v P e j ≠ 0 := by
    intro e
    by_contra hall; push_neg at hall
    apply hV1 e; funext j
    have hj := hall j; rw [hevec_eq] at hj
    have h2z : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact h2z _ _ hj
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1_le with h10 | h11 <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2_le with h20 | h21
  · rw [Finset.card_eq_zero.mp h10, Finset.card_eq_zero.mp h20]
  · rw [Finset.card_eq_zero.mp h10] at hsum_eq
    obtain ⟨e2, he2⟩ := Finset.card_eq_one.mp h21
    rw [he2] at hsum_eq
    obtain ⟨j, hj⟩ := hevec_ne0 e2
    have := hsum_eq j; simp at this; exact absurd this.symm hj
  · rw [Finset.card_eq_zero.mp h20] at hsum_eq
    obtain ⟨e1, he1⟩ := Finset.card_eq_one.mp h11
    rw [he1] at hsum_eq
    obtain ⟨j, hj⟩ := hevec_ne0 e1
    have := hsum_eq j; simp at this; exact absurd this hj
  · obtain ⟨e1, he1⟩ := Finset.card_eq_one.mp h11
    obtain ⟨e2, he2⟩ := Finset.card_eq_one.mp h21
    rw [he1, he2] at hsum_eq ⊢
    congr 1
    by_contra hne
    have he1_mem : e1 ∈ cutOf u v U M1 := he1 ▸ Finset.mem_singleton_self e1
    have he2_mem : e2 ∈ cutOf u v U M2 := he2 ▸ Finset.mem_singleton_self e2
    have hinc1 : u e1 = c ∨ v e1 = c :=
      hc e1 (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_filter.mp he1_mem).2
    have hinc2 : u e2 = c ∨ v e2 = c :=
      hc e2 (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_filter.mp he2_mem).2
    have heq_evec : ∀ j, V (u e1) j + V (v e1) j = V (u e2) j + V (v e2) j := fun j => by
      have := hsum_eq j; simp only [Finset.sum_singleton, hevec_eq] at this; exact this
    have hp := hV2 e1 e2 hne
    rcases hinc1 with h1a | h1b <;> rcases hinc2 with h2a | h2b
    · apply hp.1 (h1a.trans h2a.symm); funext j
      have := heq_evec j; rw [h1a, h2a] at this; exact add_left_cancel this
    · apply hp.2.1 (h1a.trans h2b.symm); funext j
      have := heq_evec j; rw [h1a, h2b, add_comm (V (u e2) j)] at this; exact add_left_cancel this
    · apply hp.2.2.1 (h1b.trans h2a.symm); funext j
      have := heq_evec j; rw [h1b, h2a, add_comm (V (u e1) j)] at this; exact add_left_cancel this
    · apply hp.2.2.2 (h1b.trans h2b.symm); funext j
      have := heq_evec j; rw [h1b, h2b] at this; exact add_right_cancel this

-- =========================================================================
-- PART 2: Every row cut of a max-deg-3 forest <-> ∀ F, deg F ≤ 2 → F.card ≤ h
-- =========================================================================

-- 2-edge-coloring of any subforest S with max degree ≤ 2 into two disjoint matchings!
private lemma two_edge_color {n m : Nat} {u v : Fin m → Fin n}
    (hno_loop : ∀ e, u e ≠ v e)
    (hforest : ∀ F : Finset (Fin m), F.Nonempty → ∃ x, deg u v F x = 1) :
    ∀ (k : Nat) (S : Finset (Fin m)), S.card = k → (∀ i, deg u v S i ≤ 2) →
      ∃ M1 M2 : Finset (Fin m), Disjoint M1 M2 ∧ M1 ∪ M2 = S ∧ isMatching u v M1 ∧ isMatching u v M2 := by
  intro k
  induction k with
  | zero =>
    intro S hS _; rw [Finset.card_eq_zero] at hS; subst hS
    exact ⟨∅, ∅, Finset.disjoint_empty_left _, Finset.empty_union _, fun _ => by simp [deg], fun _ => by simp [deg]⟩
  | succ k ih =>
    intro S hS hdeg2
    obtain ⟨x, hx⟩ := hforest S (Finset.card_pos.mp (by omega))
    obtain ⟨e0, he0⟩ := Finset.card_pos.mp (by dsimp only [deg] at hx; omega : 0 < (S.filter (fun e => u e = x ∨ v e = x)).card)
    simp only [Finset.mem_filter] at he0
    have hcard_er : (S.erase e0).card = k := by have := Finset.card_erase_add_one he0.1; omega
    obtain ⟨M1, M2, hdisj, hunion, hM1, hM2⟩ := ih (S.erase e0) hcard_er
      (fun i => le_trans (deg_mono u v (Finset.erase_subset e0 S) i) (hdeg2 i))
    have hx_not_er : deg u v (S.erase e0) x = 0 := by
      have hf : (S.erase e0).filter (fun e => u e = x ∨ v e = x) =
          (S.filter (fun e => u e = x ∨ v e = x)).erase e0 := by
        ext e; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      dsimp only [deg] at hx ⊢
      rw [hf]
      have hmem : e0 ∈ S.filter (fun e => u e = x ∨ v e = x) := Finset.mem_filter.mpr he0
      have := Finset.card_erase_add_one hmem; omega
    let y : Fin n := if u e0 = x then v e0 else u e0
    have hy_inc : u e0 = y ∨ v e0 = y := by
      rcases he0.2 with h1 | h2
      · right; simp [y, h1]
      · left; have hu : u e0 ≠ x := fun h => hno_loop e0 (h.trans h2.symm); simp [y, hu]
    have hdeg_y_er : deg u v (S.erase e0) y ≤ 1 := by
      have hf : (S.erase e0).filter (fun e => u e = y ∨ v e = y) =
          (S.filter (fun e => u e = y ∨ v e = y)).erase e0 := by
        ext e; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      have hmem : e0 ∈ S.filter (fun e => u e = y ∨ v e = y) := Finset.mem_filter.mpr ⟨he0.1, hy_inc⟩
      have h1 := Finset.card_erase_add_one hmem
      have h2 := hdeg2 y
      dsimp only [deg] at h2 ⊢; rw [hf]; omega
    have hdeg_split : deg u v M1 y + deg u v M2 y = deg u v (S.erase e0) y := by
      rw [← hunion]
      dsimp only [deg]
      rw [Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have he0_ends : ∀ z, (u e0 = z ∨ v e0 = z) → z = x ∨ z = y := by
      intro z hz
      rcases he0.2 with h1 | h2 <;> rcases hz with h3 | h4
      · left; exact h3.symm.trans h1
      · right; simp [y, h1, h4]
      · right; have hu : u e0 ≠ x := fun h => hno_loop e0 (h.trans h2.symm); rw [← h3]; simp [y, hu]
      · left; exact h4.symm.trans h2
    have he0_notM1 : e0 ∉ M1 := fun h => (Finset.notMem_erase e0 S) (hunion ▸ Finset.mem_union_left M2 h)
    have he0_notM2 : e0 ∉ M2 := fun h => (Finset.notMem_erase e0 S) (hunion ▸ Finset.mem_union_right M1 h)
    by_cases hM1y : deg u v M1 y = 0
    · refine ⟨insert e0 M1, M2, Finset.disjoint_insert_left.mpr ⟨he0_notM2, hdisj⟩, ?_, ?_, hM2⟩
      · rw [Finset.insert_union, hunion, Finset.insert_erase he0.1]
      · intro z
        by_cases hinc : u e0 = z ∨ v e0 = z
        · have hf : (insert e0 M1).filter (fun e => u e = z ∨ v e = z) =
              insert e0 (M1.filter (fun e => u e = z ∨ v e = z)) := by rw [Finset.filter_insert, if_pos hinc]
          dsimp only [deg]; rw [hf]
          have h0 : (M1.filter (fun e => u e = z ∨ v e = z)).card = 0 := by
            rcases he0_ends z hinc with hzx | hzy
            · rw [hzx]; have := deg_mono u v (hunion ▸ Finset.subset_union_left : M1 ⊆ S.erase e0) x; dsimp only [deg] at this hx_not_er; omega
            · rw [hzy]; exact hM1y
          rw [Finset.card_eq_zero.mp h0]; simp
        · have hf : (insert e0 M1).filter (fun e => u e = z ∨ v e = z) =
              M1.filter (fun e => u e = z ∨ v e = z) := by rw [Finset.filter_insert, if_neg hinc]
          dsimp only [deg]; rw [hf]; exact hM1 z
    · have hM2y : deg u v M2 y = 0 := by omega
      refine ⟨M1, insert e0 M2, Finset.disjoint_insert_right.mpr ⟨he0_notM1, hdisj⟩, ?_, hM1, ?_⟩
      · rw [Finset.union_insert, hunion, Finset.insert_erase he0.1]
      · intro z
        by_cases hinc : u e0 = z ∨ v e0 = z
        · have hf : (insert e0 M2).filter (fun e => u e = z ∨ v e = z) =
              insert e0 (M2.filter (fun e => u e = z ∨ v e = z)) := by rw [Finset.filter_insert, if_pos hinc]
          dsimp only [deg]; rw [hf]
          have h0 : (M2.filter (fun e => u e = z ∨ v e = z)).card = 0 := by
            rcases he0_ends z hinc with hzx | hzy
            · rw [hzx]; have := deg_mono u v (hunion ▸ Finset.subset_union_right : M2 ⊆ S.erase e0) x; dsimp only [deg] at this hx_not_er; omega
            · rw [hzy]; exact hM2y
          rw [Finset.card_eq_zero.mp h0]; simp
        · have hf : (insert e0 M2).filter (fun e => u e = z ∨ v e = z) =
              M2.filter (fun e => u e = z ∨ v e = z) := by rw [Finset.filter_insert, if_neg hinc]
          dsimp only [deg]; rw [hf]; exact hM2 z

private lemma part2_fwd {n m h : Nat} {u v : Fin m → Fin n}
    (hno_loop : ∀ e, u e ≠ v e)
    (hforest : ∀ F : Finset (Fin m), F.Nonempty → ∃ x, deg u v F x = 1)
    (P : Fin h → Finset (Fin n))
    (hall : ∀ U : Finset (Fin n), ∀ π ρ : Equiv.Perm (Fin n),
      (∀ i, π i = i ∨ ∃ e, (u e = i ∧ v e = π i) ∨ (v e = i ∧ u e = π i)) →
      (∀ i, ρ i = i ∨ ∃ e, (u e = i ∧ v e = ρ i) ∨ (v e = i ∧ u e = ρ i)) →
      (∀ j, ((U.image π) ∩ P j).card % 2 = ((U.image ρ) ∩ P j).card % 2) →
      U.image π = U.image ρ) :
    ∀ F : Finset (Fin m), (∀ i, deg u v F i ≤ 2) → F.card ≤ h := by
  -- Proper 2-coloring U of the forest via exists_vertex_vec (h = 1, w = 1)!
  obtain ⟨col, hcol⟩ := exists_vertex_vec hno_loop hforest (fun (_ : Fin m) (_ : Fin 1) => (1 : ZMod 2))
  let U : Finset (Fin n) := Finset.univ.filter (fun x => col x 0 = 1)
  have hall_cut : ∀ M : Finset (Fin m), cutOf u v U M = M := by
    intro M
    ext e
    simp only [cutOf, Finset.mem_filter, and_iff_left_iff_imp]
    intro _
    have hc := hcol e 0
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    have h2 : ∀ a b : ZMod 2, a + b = 1 → (a = 1 ∧ b ≠ 1) ∨ (b = 1 ∧ a ≠ 1) := by decide
    exact h2 _ _ hc
  intro F hFdeg
  -- Show map S ↦ ∑ e ∈ S, evec P e is injective on F.powerset into (Fin h → ZMod 2)!
  let psi : F.powerset → (Fin h → ZMod 2) := fun S j => ∑ e ∈ S.1, evec u v P e j
  have hpsi_inj : Function.Injective psi := by
    intro S1 S2 hEq
    by_contra hne
    have hS12 : S1.1 ≠ S2.1 := fun h => hne (Subtype.ext h)
    let D := symmDiff S1.1 S2.1
    have hDne : D.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => hS12 (symmDiff_eq_bot.mp h))
    have hDsub : D ⊆ F := by
      intro e he; rw [Finset.mem_symmDiff] at he
      rcases he with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Finset.mem_powerset.mp S1.2 h1
      · exact Finset.mem_powerset.mp S2.2 h2
    obtain ⟨M1, M2, hdisj, hunion, hM1, hM2⟩ :=
      two_edge_color hno_loop hforest D.card D rfl (fun i => le_trans (deg_mono u v hDsub i) (hFdeg i))
    -- Show ∑ e ∈ M1, evec P e j = ∑ e ∈ M2, evec P e j!
    have hsumD : ∀ j, ∑ e ∈ D, evec u v P e j = 0 := by
      intro j
      have h12 : (∑ e ∈ S1.1, evec u v P e j) + (∑ e ∈ S2.1, evec u v P e j) = 0 := by
        have := congrFun hEq j; dsimp only [psi] at this; rw [this]
        have h2z : ∀ a : ZMod 2, a + a = 0 := by decide
        exact h2z _
      have hsym : (∑ e ∈ S1.1, evec u v P e j) + (∑ e ∈ S2.1, evec u v P e j) =
          ∑ e ∈ D, evec u v P e j := by
        have hpart1 : S1.1 = (S1.1 \ S2.1) ∪ (S1.1 ∩ S2.1) := (Finset.sdiff_union_inter S1.1 S2.1).symm
        have hpart2 : S2.1 = (S2.1 \ S1.1) ∪ (S1.1 ∩ S2.1) := by
          rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter S2.1 S1.1).symm
        have hd1 : Disjoint (S1.1 \ S2.1) (S1.1 ∩ S2.1) := Finset.disjoint_sdiff_inter S1.1 S2.1
        have hd2 : Disjoint (S2.1 \ S1.1) (S1.1 ∩ S2.1) := by
          rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter S2.1 S1.1
        have hd3 : Disjoint (S1.1 \ S2.1) (S2.1 \ S1.1) :=
          Finset.disjoint_left.mpr (fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)
        have hD_eq : D = (S1.1 \ S2.1) ∪ (S2.1 \ S1.1) := Finset.symmDiff_def S1.1 S2.1
        have hsum1 : ∑ e ∈ S1.1, evec u v P e j =
            (∑ e ∈ S1.1 \ S2.1, evec u v P e j) + (∑ e ∈ S1.1 ∩ S2.1, evec u v P e j) := by
          conv_lhs => rw [hpart1]
          exact Finset.sum_union hd1
        have hsum2 : ∑ e ∈ S2.1, evec u v P e j =
            (∑ e ∈ S2.1 \ S1.1, evec u v P e j) + (∑ e ∈ S1.1 ∩ S2.1, evec u v P e j) := by
          conv_lhs => rw [hpart2]
          exact Finset.sum_union hd2
        rw [hsum1, hsum2, hD_eq, Finset.sum_union hd3]
        have h2z : ∀ a : ZMod 2, a + a = 0 := by decide
        have hi : (∑ e ∈ S1.1 ∩ S2.1, evec u v P e j) + (∑ e ∈ S1.1 ∩ S2.1, evec u v P e j) = 0 := h2z _
        calc (∑ e ∈ S1.1 \ S2.1, evec u v P e j) + (∑ e ∈ S1.1 ∩ S2.1, evec u v P e j) +
             ((∑ e ∈ S2.1 \ S1.1, evec u v P e j) + (∑ e ∈ S1.1 ∩ S2.1, evec u v P e j))
            = (∑ e ∈ S1.1 \ S2.1, evec u v P e j) + (∑ e ∈ S2.1 \ S1.1, evec u v P e j) +
              ((∑ e ∈ S1.1 ∩ S2.1, evec u v P e j) + (∑ e ∈ S1.1 ∩ S2.1, evec u v P e j)) := by ring
          _ = _ := by rw [hi, add_zero]
      rw [← hsym]; exact h12
    have hmod : ∀ j, ((U.image (permOfMatching hno_loop hM1) ∩ P j).card) % 2 =
        ((U.image (permOfMatching hno_loop hM2) ∩ P j).card) % 2 := by
      intro j
      rw [card_mod2_eq_iff_zmod2, parity_of_matching hno_loop P U hM1 j, parity_of_matching hno_loop P U hM2 j,
          hall_cut M1, hall_cut M2]
      have h0 := hsumD j
      rw [← hunion, Finset.sum_union hdisj] at h0
      have h2z : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
      rw [h2z _ _ h0]
    have himg := hall U (permOfMatching hno_loop hM1) (permOfMatching hno_loop hM2)
      (permOfMatching_good hno_loop hM1) (permOfMatching_good hno_loop hM2) hmod
    have hcut := (image_eq_iff_cut_eq hno_loop hforest U hM1 hM2).mp himg
    rw [hall_cut M1, hall_cut M2] at hcut
    subst hcut
    have hemp : M1 = ∅ := disjoint_self.mp hdisj
    rw [hemp, Finset.empty_union] at hunion
    exact hDne.ne_empty hunion.symm
  have hle := Fintype.card_le_of_injective psi hpsi_inj
  simp only [Fintype.card_coe, Finset.card_powerset, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hle
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle

-- Core forest lemma for Part 2 (←): any max-deg-3 forest with a deg-3 vertex has a leaf deg-3 vertex!
private lemma exists_leaf_deg3 {n m : Nat} {u v : Fin m → Fin n}
    (hno_loop : ∀ e, u e ≠ v e)
    (hforest : ∀ F : Finset (Fin m), F.Nonempty → ∃ x, deg u v F x = 1)
    (E : Finset (Fin m)) (hdeg3 : ∀ i, deg u v E i ≤ 3)
    (hex3 : ∃ x : Fin n, deg u v E x = 3) :
    ∃ (x : Fin n) (e0 e1 e2 : Fin m) (B1 B2 : Finset (Fin m)),
      e0 ∈ E ∧ e1 ∈ E ∧ e2 ∈ E ∧
      e0 ≠ e1 ∧ e0 ≠ e2 ∧ e1 ≠ e2 ∧
      (u e0 = x ∨ v e0 = x) ∧ (u e1 = x ∨ v e1 = x) ∧ (u e2 = x ∨ v e2 = x) ∧
      B1 ⊆ E ∧ B2 ⊆ E ∧ e1 ∈ B1 ∧ e2 ∈ B2 ∧ e0 ∉ B1 ∧ e0 ∉ B2 ∧ Disjoint B1 B2 ∧
      (∀ e ∈ B1, ∀ e' ∈ (E \ (B1 ∪ B2)).erase e0, ∀ z : Fin n, (u e = z ∨ v e = z) → (u e' = z ∨ v e' = z) → False) ∧
      (∀ e ∈ B2, ∀ e' ∈ (E \ (B1 ∪ B2)).erase e0, ∀ z : Fin n, (u e = z ∨ v e = z) → (u e' = z ∨ v e' = z) → False) ∧
      (∀ e ∈ B1, ∀ e' ∈ B2, ∀ z : Fin n, (u e = z ∨ v e = z) → (u e' = z ∨ v e' = z) → z = x) ∧
      (∀ z : Fin n, z ≠ x → deg u v B1 z ≤ 2 ∧ deg u v B2 z ≤ 2) ∧
      deg u v B1 x = 1 ∧ deg u v B2 x = 1 := by
  let D3 : Finset (Fin n) := Finset.univ.filter (fun z => deg u v E z = 3)
  let Fcore : Finset (Fin m) := E.filter (fun e =>
    (∃ a ∈ D3, Relation.ReflTransGen (adjIn u v (E.erase e)) (u e) a) ∧
    (∃ b ∈ D3, Relation.ReflTransGen (adjIn u v (E.erase e)) (v e) b))
  -- Find a vertex x ∈ D3 with at most ONE incident edge in Fcore!
  have hex_x : ∃ x ∈ D3, ∃ e0 ∈ E, (u e0 = x ∨ v e0 = x) ∧
      ∀ e ∈ E, e ≠ e0 → (u e = x ∨ v e = x) → e ∉ Fcore := by
    by_cases hFc : Fcore.Nonempty
    · obtain ⟨x, hx⟩ := hforest Fcore hFc
      obtain ⟨e0, he0⟩ := Finset.card_pos.mp (by dsimp only [deg] at hx; omega : 0 < (Fcore.filter (fun e => u e = x ∨ v e = x)).card)
      simp only [Finset.mem_filter] at he0
      have he0E : e0 ∈ E := (Finset.mem_filter.mp he0.1).1
      have he0_sep := (Finset.mem_filter.mp he0.1).2
      have huniq_Fc : ∀ e ∈ Fcore, (u e = x ∨ v e = x) → e = e0 := by
        intro e heF hinc
        by_contra hne
        have hsub : ({e, e0} : Finset (Fin m)) ⊆ Fcore.filter (fun f => u f = x ∨ v f = x) := by
          intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨heF, hinc⟩
          · exact Finset.mem_filter.mpr he0
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hc
        dsimp only [deg] at hx; omega
      -- Prove x ∈ D3!
      have hxD3 : x ∈ D3 := by
        by_contra hnx
        -- On x's side of e0, there is some a ∈ D3 reachable from x in E.erase e0!
        have hex_a : ∃ a ∈ D3, Relation.ReflTransGen (adjIn u v (E.erase e0)) x a := by
          rcases he0.2 with rfl | rfl; exact he0_sep.1; exact he0_sep.2
        have hex_b : ∃ b ∈ D3, Relation.ReflTransGen (adjIn u v (E.erase e0)) (if u e0 = x then v e0 else u e0) b := by
          rcases he0.2 with h1 | h2
          · rw [if_pos h1]; exact he0_sep.2
          · rw [if_neg (fun h => hno_loop e0 (h.trans h2.symm))]; exact he0_sep.1
        obtain ⟨a, haD3, hra⟩ := hex_a
        obtain ⟨b, hbD3, hrb⟩ := hex_b
        have hxa : x ≠ a := fun h => hnx (h ▸ haD3)
        -- Take a minimal-edge subset S ⊆ E.erase e0 with reach S x a, OR simply peel the first edge e1 of a simple path from x to a!
        -- Even cleaner: take S ⊆ E.erase e0 minimal with reach S x a!
        let paths : Finset (Finset (Fin m)) :=
          (E.erase e0).powerset.filter (fun S => Relation.ReflTransGen (adjIn u v S) x a)
        obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image paths Finset.card
          ⟨E.erase e0, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, hra⟩⟩
        simp only [paths, Finset.mem_filter, Finset.mem_powerset] at hS_mem
        rcases hS_mem with ⟨hS_sub, hS_reach⟩
        -- Take first step of hS_reach: x —e1— z →* a in S!
        cases hS_reach using Relation.ReflTransGen.head_induction_on with
        | refl => exact hxa rfl
        | @head _ z hstep hrest =>
          obtain ⟨e1, he1S, he1_ends⟩ := hstep
          have he1E : e1 ∈ E := (Finset.mem_erase.mp (hS_sub he1S)).2
          have he1_ne0 : e1 ≠ e0 := (Finset.mem_erase.mp (hS_sub he1S)).1
          -- Show z reaches a in E.erase e1 (if not, S.erase e1 still reaches a from z? Wait: S is minimal for x->a so e1 is NOT used in z->a!)
          -- Wait: since G is a forest, if z reaches a in E, can the path from z to a use e1?
          -- In fact, reach S z a implies reach (E.erase e1) z a OR reach (E.erase e1) x a?
          -- Better: prove reach (E.erase e1) z a using `no_reach_without_edge`!
          have hz_to_a : Relation.ReflTransGen (adjIn u v (E.erase e1)) z a := by
            -- Suppose we take a shortest path from z to a in E; if it uses e1, it visits x, then S.erase e1 would have reach x a, wait:
            -- Simply use strong induction on path length from z to a in S: if it visits x, we have a strictly shorter path from x to a not using e1!
            -- Even simpler: let T = S.erase e1. Since S is minimal, ¬ reach T x a!
            have hnot_T : ¬ Relation.ReflTransGen (adjIn u v (S.erase e1)) x a := by
              intro hrT
              have hTm : S.erase e1 ∈ paths :=
                Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset e1 S).trans hS_sub), hrT⟩
              have hle := hS_min (S.erase e1) hTm
              have hc := Finset.card_erase_add_one he1S; omega
            -- Prove: for EVERY w with reach S w a, either reach (S.erase e1) w a or reach (S.erase e1) w x!
            -- Wait: if reach (S.erase e1) z x, then since e1 connects x and z, reach (E.erase e1) x z, contradicting no_reach_without_edge!
            have hsplit_er : ∀ p q, Relation.ReflTransGen (adjIn u v S) p q →
                Relation.ReflTransGen (adjIn u v (S.erase e1)) p q ∨
                (Relation.ReflTransGen (adjIn u v (S.erase e1)) p x ∧ Relation.ReflTransGen (adjIn u v (S.erase e1)) z q) ∨
                (Relation.ReflTransGen (adjIn u v (S.erase e1)) p z ∧ Relation.ReflTransGen (adjIn u v (S.erase e1)) x q) := by
              intro p q hr
              induction hr with
              | refl => exact Or.inl Relation.ReflTransGen.refl
              | @tail c d _ hcd ihc =>
                obtain ⟨e', he'S, he'_ends⟩ := hcd
                by_cases he'1 : e' = e1
                · subst he'1
                  have hcd_xz : (c = x ∧ d = z) ∨ (c = z ∧ d = x) := by
                    rcases he1_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he'_ends with ⟨h3, h4⟩ | ⟨h3, h4⟩
                    · exact Or.inl ⟨h3.symm.trans h1, h4.symm.trans h2⟩
                    · exact Or.inr ⟨h3.symm.trans h2, h4.symm.trans h1⟩
                    · exact Or.inr ⟨h3.symm.trans h2, h4.symm.trans h1⟩
                    · exact Or.inl ⟨h3.symm.trans h1, h4.symm.trans h2⟩
                  rcases ihc with hpc | ⟨hpx, hzc⟩ | ⟨hpz, hxc⟩
                  · rcases hcd_xz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact Or.inr (Or.inl ⟨hpc, Relation.ReflTransGen.refl⟩)
                    · exact Or.inr (Or.inr ⟨hpc, Relation.ReflTransGen.refl⟩)
                  · rcases hcd_xz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact Or.inr (Or.inl ⟨hpx, Relation.ReflTransGen.refl⟩)
                    · exact Or.inl hpx
                  · rcases hcd_xz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact Or.inl hpz
                    · exact Or.inr (Or.inr ⟨hpz, Relation.ReflTransGen.refl⟩)
                · have hstep_er : adjIn u v (S.erase e1) c d :=
                    ⟨e', Finset.mem_erase.mpr ⟨he'1, he'S⟩, he'_ends⟩
                  rcases ihc with hpc | ⟨hpx, hzc⟩ | ⟨hpz, hxc⟩
                  · exact Or.inl (hpc.tail hstep_er)
                  · exact Or.inr (Or.inl ⟨hpx, hzc.tail hstep_er⟩)
                  · exact Or.inr (Or.inr ⟨hpz, hxc.tail hstep_er⟩)
            rcases hsplit_er z a hrest with hza | ⟨hzx, hza⟩ | ⟨_, hxa'⟩
            · exact reach_mono (Finset.erase_subset_erase e1 (hS_sub.trans (Finset.erase_subset e0 E))) hza
            · exact reach_mono (Finset.erase_subset_erase e1 (hS_sub.trans (Finset.erase_subset e0 E))) hza
            · exact absurd hxa' hnot_T
          -- Also show x reaches b in E.erase e1 (via e0 then hrb, which cannot use e1 since otherwise e0+e1 form a cycle!)
          have hx_to_b : Relation.ReflTransGen (adjIn u v (E.erase e1)) x b := by
            let y0 := if u e0 = x then v e0 else u e0
            have hstep0 : adjIn u v (E.erase e1) x y0 := by
              refine ⟨e0, Finset.mem_erase.mpr ⟨Ne.symm he1_ne0, he0E⟩, ?_⟩
              rcases he0.2 with h1 | h2
              · left; exact ⟨h1, by simp [y0, h1]⟩
              · right; have hu : u e0 ≠ x := fun h => hno_loop e0 (h.trans h2.symm); exact ⟨h2, by simp [y0, hu]⟩
            -- Split hrb (from y0 to b in E.erase e0) across e1!
            have hsplit_b : ∀ p q, Relation.ReflTransGen (adjIn u v (E.erase e0)) p q →
                Relation.ReflTransGen (adjIn u v ((E.erase e0).erase e1)) p q ∨
                (Relation.ReflTransGen (adjIn u v ((E.erase e0).erase e1)) p x ∧ Relation.ReflTransGen (adjIn u v ((E.erase e0).erase e1)) z q) ∨
                (Relation.ReflTransGen (adjIn u v ((E.erase e0).erase e1)) p z ∧ Relation.ReflTransGen (adjIn u v ((E.erase e0).erase e1)) x q) := by
              intro p q hr
              induction hr with
              | refl => exact Or.inl Relation.ReflTransGen.refl
              | @tail c d _ hcd ihc =>
                obtain ⟨e', he'S, he'_ends⟩ := hcd
                by_cases he'1 : e' = e1
                · subst he'1
                  have hcd_xz : (c = x ∧ d = z) ∨ (c = z ∧ d = x) := by
                    rcases he1_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he'_ends with ⟨h3, h4⟩ | ⟨h3, h4⟩
                    · exact Or.inl ⟨h3.symm.trans h1, h4.symm.trans h2⟩
                    · exact Or.inr ⟨h3.symm.trans h2, h4.symm.trans h1⟩
                    · exact Or.inr ⟨h3.symm.trans h2, h4.symm.trans h1⟩
                    · exact Or.inl ⟨h3.symm.trans h1, h4.symm.trans h2⟩
                  rcases ihc with hpc | ⟨hpx, hzc⟩ | ⟨hpz, hxc⟩
                  · rcases hcd_xz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact Or.inr (Or.inl ⟨hpc, Relation.ReflTransGen.refl⟩)
                    · exact Or.inr (Or.inr ⟨hpc, Relation.ReflTransGen.refl⟩)
                  · rcases hcd_xz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact Or.inr (Or.inl ⟨hpx, Relation.ReflTransGen.refl⟩)
                    · exact Or.inl hpx
                  · rcases hcd_xz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact Or.inl hpz
                    · exact Or.inr (Or.inr ⟨hpz, Relation.ReflTransGen.refl⟩)
                · have hstep_er : adjIn u v ((E.erase e0).erase e1) c d :=
                    ⟨e', Finset.mem_erase.mpr ⟨he'1, he'S⟩, he'_ends⟩
                  rcases ihc with hpc | ⟨hpx, hzc⟩ | ⟨hpz, hxc⟩
                  · exact Or.inl (hpc.tail hstep_er)
                  · exact Or.inr (Or.inl ⟨hpx, hzc.tail hstep_er⟩)
                  · exact Or.inr (Or.inr ⟨hpz, hxc.tail hstep_er⟩)
            have hsub_er : (E.erase e0).erase e1 ⊆ E.erase e1 := Finset.erase_subset_erase e1 (Finset.erase_subset e0 E)
            rcases hsplit_b y0 b hrb with hyb | ⟨hyx, _⟩ | ⟨hyz, hxb⟩
            · exact Relation.ReflTransGen.head hstep0 (reach_mono hsub_er hyb)
            · exfalso
              have hcyc : Relation.ReflTransGen (adjIn u v (E.erase e0)) y0 x :=
                reach_mono (Finset.erase_subset e1 _) hyx
              rcases he0.2 with h1 | h2
              · have hy0 : y0 = v e0 := if_pos h1
                rw [hy0, ← h1] at hcyc
                exact no_reach_without_edge hno_loop hforest he0E (reach_symm hcyc)
              · have hy0 : y0 = u e0 := if_neg (fun h => hno_loop e0 (h.trans h2.symm))
                rw [hy0, ← h2] at hcyc
                exact no_reach_without_edge hno_loop hforest he0E hcyc
            · exact reach_mono hsub_er hxb
          have he1_Fc : e1 ∈ Fcore := by
            refine Finset.mem_filter.mpr ⟨he1E, ?_, ?_⟩
            · rcases he1_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1]; exact ⟨b, hbD3, hx_to_b⟩
              · rw [h2]; exact ⟨a, haD3, hz_to_a⟩
            · rcases he1_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h2]; exact ⟨a, haD3, hz_to_a⟩
              · rw [h1]; exact ⟨b, hbD3, hx_to_b⟩
          have he1_inc : u e1 = x ∨ v e1 = x := by
            rcases he1_ends with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inl h1
            · exact Or.inr h1
          exact he1_ne0 (huniq_Fc e1 he1_Fc he1_inc)
      exact ⟨x, hxD3, e0, he0E, he0.2, fun e heE hne hinc hFc' => hne (huniq_Fc e hFc' hinc)⟩
    · -- Fcore is empty: ANY x ∈ D3 works with ANY incident edge e0!
      obtain ⟨x, hx3⟩ := hex3
      have hxD3 : x ∈ D3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx3⟩
      obtain ⟨e0, he0⟩ := Finset.card_pos.mp (by dsimp only [deg] at hx3; omega : 0 < (E.filter (fun e => u e = x ∨ v e = x)).card)
      simp only [Finset.mem_filter] at he0
      exact ⟨x, hxD3, e0, he0.1, he0.2, fun e _ _ _ heFc => hFc ⟨e, heFc⟩⟩
  -- Now extract e1, e2 as the other two edges incident to x!
  obtain ⟨x, hxD3, e0, he0E, he0_inc, hnot_Fc⟩ := hex_x
  have hx3 : deg u v E x = 3 := (Finset.mem_filter.mp hxD3).2
  let incX : Finset (Fin m) := E.filter (fun e => u e = x ∨ v e = x)
  have he0_inX : e0 ∈ incX := Finset.mem_filter.mpr ⟨he0E, he0_inc⟩
  have hcard_er : (incX.erase e0).card = 2 := by
    have := Finset.card_erase_add_one he0_inX; dsimp only [incX] at this ⊢; dsimp only [deg] at hx3; omega
  obtain ⟨e1, e2, hne12, hpair⟩ := Finset.card_eq_two.mp hcard_er
  have he1_in : e1 ∈ incX.erase e0 := hpair ▸ Finset.mem_insert_self e1 {e2}
  have he2_in : e2 ∈ incX.erase e0 := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e2)
  have hne01 : e0 ≠ e1 := Ne.symm (Finset.mem_erase.mp he1_in).1
  have hne02 : e0 ≠ e2 := Ne.symm (Finset.mem_erase.mp he2_in).1
  have he1E : e1 ∈ E := (Finset.mem_filter.mp (Finset.mem_erase.mp he1_in).2).1
  have he1_inc : u e1 = x ∨ v e1 = x := (Finset.mem_filter.mp (Finset.mem_erase.mp he1_in).2).2
  have he2E : e2 ∈ E := (Finset.mem_filter.mp (Finset.mem_erase.mp he2_in).2).1
  have he2_inc : u e2 = x ∨ v e2 = x := (Finset.mem_filter.mp (Finset.mem_erase.mp he2_in).2).2
  have hall_incX : ∀ e ∈ E, (u e = x ∨ v e = x) → e = e0 ∨ e = e1 ∨ e = e2 := by
    intro e heE hinc
    by_cases h0 : e = e0
    · exact Or.inl h0
    · have : e ∈ incX.erase e0 := Finset.mem_erase.mpr ⟨h0, Finset.mem_filter.mpr ⟨heE, hinc⟩⟩
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at this
      exact Or.inr this
  -- Define vertex branches V1, V2 (vertices reachable from y1, y2 in E.erase e1 / E.erase e2)!
  let y1 : Fin n := if u e1 = x then v e1 else u e1
  let y2 : Fin n := if u e2 = x then v e2 else u e2
  have hy1_e1 : (u e1 = x ∧ v e1 = y1) ∨ (v e1 = x ∧ u e1 = y1) := by
    rcases he1_inc with h1 | h2
    · exact Or.inl ⟨h1, by simp [y1, h1]⟩
    · have hu : u e1 ≠ x := fun h => hno_loop e1 (h.trans h2.symm)
      exact Or.inr ⟨h2, by simp [y1, hu]⟩
  have hy2_e2 : (u e2 = x ∧ v e2 = y2) ∨ (v e2 = x ∧ u e2 = y2) := by
    rcases he2_inc with h1 | h2
    · exact Or.inl ⟨h1, by simp [y2, h1]⟩
    · have hu : u e2 ≠ x := fun h => hno_loop e2 (h.trans h2.symm)
      exact Or.inr ⟨h2, by simp [y2, hu]⟩
  let V1 : Finset (Fin n) := Finset.univ.filter (fun z => Relation.ReflTransGen (adjIn u v (E.erase e1)) y1 z)
  let V2 : Finset (Fin n) := Finset.univ.filter (fun z => Relation.ReflTransGen (adjIn u v (E.erase e2)) y2 z)
  have hx_notV1 : x ∉ V1 := by
    simp only [V1, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hr
    rcases hy1_e1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2] at hr; exact no_reach_without_edge hno_loop hforest he1E (reach_symm hr)
    · rw [← h1, ← h2] at hr; exact no_reach_without_edge hno_loop hforest he1E hr
  have hx_notV2 : x ∉ V2 := by
    simp only [V2, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hr
    rcases hy2_e2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2] at hr; exact no_reach_without_edge hno_loop hforest he2E (reach_symm hr)
    · rw [← h1, ← h2] at hr; exact no_reach_without_edge hno_loop hforest he2E hr
  -- No vertex in V1 or V2 belongs to D3 (since e1, e2 ∉ Fcore and x ∈ D3!)
  have hV1_noD3 : ∀ z ∈ V1, z ∉ D3 := by
    intro z hzV1 hzD3
    apply hnot_Fc e1 he1E hne01.symm he1_inc
    refine Finset.mem_filter.mpr ⟨he1E, ?_, ?_⟩
    · rcases hy1_e1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨x, hxD3, h1 ▸ Relation.ReflTransGen.refl⟩
      · exact ⟨z, hzD3, h2 ▸ (Finset.mem_filter.mp hzV1).2⟩
    · rcases hy1_e1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨z, hzD3, h2 ▸ (Finset.mem_filter.mp hzV1).2⟩
      · exact ⟨x, hxD3, h1 ▸ Relation.ReflTransGen.refl⟩
  have hV2_noD3 : ∀ z ∈ V2, z ∉ D3 := by
    intro z hzV2 hzD3
    apply hnot_Fc e2 he2E hne02.symm he2_inc
    refine Finset.mem_filter.mpr ⟨he2E, ?_, ?_⟩
    · rcases hy2_e2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨x, hxD3, h1 ▸ Relation.ReflTransGen.refl⟩
      · exact ⟨z, hzD3, h2 ▸ (Finset.mem_filter.mp hzV2).2⟩
    · rcases hy2_e2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨z, hzD3, h2 ▸ (Finset.mem_filter.mp hzV2).2⟩
      · exact ⟨x, hxD3, h1 ▸ Relation.ReflTransGen.refl⟩
  -- V1 and V2 are disjoint!
  have hdisj_V12 : Disjoint V1 V2 := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    simp only [V1, V2, Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
    -- If z ∈ V1 ∩ V2: either path from y2 to z in E.erase e2 uses e1 (so y2 reaches x in E.erase e2? Wait: y2 reaches y1 in E.erase e2 -> x via e1? No, just check!)
    -- Notice: y2 reaches x via e2, so in E.erase e1, x reaches y2 via e2!
    have hx_y2 : Relation.ReflTransGen (adjIn u v (E.erase e1)) x y2 :=
      Relation.ReflTransGen.single ⟨e2, Finset.mem_erase.mpr ⟨hne12.symm, he2E⟩, hy2_e2⟩
    -- Wait: does hz2 (y2 →* z in E.erase e2) use e1? Split hz2 across e1!
    -- Even simpler: if hz2 uses e1, then y2 reaches x or y1 in (E.erase e2).erase e1; either way x reaches y1 in E.erase e1!
    have hreach_x_y1 : Relation.ReflTransGen (adjIn u v (E.erase e1)) y1 x := by
      have hsplit : ∀ p q, Relation.ReflTransGen (adjIn u v (E.erase e2)) p q →
          Relation.ReflTransGen (adjIn u v ((E.erase e2).erase e1)) p q ∨
          (Relation.ReflTransGen (adjIn u v ((E.erase e2).erase e1)) p x ∧ Relation.ReflTransGen (adjIn u v ((E.erase e2).erase e1)) y1 q) ∨
          (Relation.ReflTransGen (adjIn u v ((E.erase e2).erase e1)) p y1 ∧ Relation.ReflTransGen (adjIn u v ((E.erase e2).erase e1)) x q) := by
        intro p q hr
        induction hr with
        | refl => exact Or.inl Relation.ReflTransGen.refl
        | @tail c d _ hcd ihc =>
          obtain ⟨e', he'S, he'_ends⟩ := hcd
          by_cases he'1 : e' = e1
          · subst he'1
            have hcd_xy : (c = x ∧ d = y1) ∨ (c = y1 ∧ d = x) := by
              rcases hy1_e1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he'_ends with ⟨h3, h4⟩ | ⟨h3, h4⟩
              · exact Or.inl ⟨h3.symm.trans h1, h4.symm.trans h2⟩
              · exact Or.inr ⟨h3.symm.trans h2, h4.symm.trans h1⟩
              · exact Or.inr ⟨h3.symm.trans h2, h4.symm.trans h1⟩
              · exact Or.inl ⟨h3.symm.trans h1, h4.symm.trans h2⟩
            rcases ihc with hpc | ⟨hpx, hyc⟩ | ⟨hpy, hxc⟩
            · rcases hcd_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (Or.inl ⟨hpc, Relation.ReflTransGen.refl⟩)
              · exact Or.inr (Or.inr ⟨hpc, Relation.ReflTransGen.refl⟩)
            · rcases hcd_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (Or.inl ⟨hpx, Relation.ReflTransGen.refl⟩)
              · exact Or.inl hpx
            · rcases hcd_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl hpy
              · exact Or.inr (Or.inr ⟨hpy, Relation.ReflTransGen.refl⟩)
          · have hstep_er : adjIn u v ((E.erase e2).erase e1) c d :=
              ⟨e', Finset.mem_erase.mpr ⟨he'1, he'S⟩, he'_ends⟩
            rcases ihc with hpc | ⟨hpx, hyc⟩ | ⟨hpy, hxc⟩
            · exact Or.inl (hpc.tail hstep_er)
            · exact Or.inr (Or.inl ⟨hpx, hyc.tail hstep_er⟩)
            · exact Or.inr (Or.inr ⟨hpy, hxc.tail hstep_er⟩)
      have hsub1 : (E.erase e2).erase e1 ⊆ E.erase e1 := Finset.erase_subset_erase e1 (Finset.erase_subset e2 E)
      rcases hsplit y2 z hz2 with hy2z | ⟨hy2x, _⟩ | ⟨hy2y1, _⟩
      · exact hz1.trans (reach_symm (hx_y2.trans (reach_mono hsub1 hy2z)))
      · exact absurd (reach_mono (Finset.erase_subset e1 _) hy2x) (fun h => hx_notV2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      · exact reach_symm (hx_y2.trans (reach_mono hsub1 hy2y1))
    exact hx_notV1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach_x_y1⟩)
  -- Define B1 = insert e1 (E.filter (fun e => u e ∈ V1 ∧ v e ∈ V1)), B2 = insert e2 (E.filter (fun e => u e ∈ V2 ∧ v e ∈ V2))!
  let B1 : Finset (Fin m) := insert e1 (E.filter (fun e => u e ∈ V1 ∧ v e ∈ V1))
  let B2 : Finset (Fin m) := insert e2 (E.filter (fun e => u e ∈ V2 ∧ v e ∈ V2))
  -- Key closure property: for any e ∈ E with e ≠ e1, u e ∈ V1 ↔ v e ∈ V1!
  have hV1_closed : ∀ e ∈ E, e ≠ e1 → (u e ∈ V1 ↔ v e ∈ V1) := by
    intro e heE hne
    simp only [V1, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hr => hr.tail ⟨e, Finset.mem_erase.mpr ⟨hne, heE⟩, Or.inl ⟨rfl, rfl⟩⟩,
           fun hr => hr.tail ⟨e, Finset.mem_erase.mpr ⟨hne, heE⟩, Or.inr ⟨rfl, rfl⟩⟩⟩
  have hV2_closed : ∀ e ∈ E, e ≠ e2 → (u e ∈ V2 ↔ v e ∈ V2) := by
    intro e heE hne
    simp only [V2, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hr => hr.tail ⟨e, Finset.mem_erase.mpr ⟨hne, heE⟩, Or.inl ⟨rfl, rfl⟩⟩,
           fun hr => hr.tail ⟨e, Finset.mem_erase.mpr ⟨hne, heE⟩, Or.inr ⟨rfl, rfl⟩⟩⟩
  have he0_notB1 : e0 ∉ B1 := by
    simp only [B1, Finset.mem_insert, Finset.mem_filter, hne01, false_or, not_and]
    intro _ hu1 hv1
    rcases he0_inc with rfl | rfl
    · exact hx_notV1 hu1
    · exact hx_notV1 hv1
  have he0_notB2 : e0 ∉ B2 := by
    simp only [B2, Finset.mem_insert, Finset.mem_filter, hne02, false_or, not_and]
    intro _ hu2 hv2
    rcases he0_inc with rfl | rfl
    · exact hx_notV2 hu2
    · exact hx_notV2 hv2
  have hdisj_B12 : Disjoint B1 B2 := by
    rw [Finset.disjoint_left]; intro e he1' he2'
    simp only [B1, B2, Finset.mem_insert, Finset.mem_filter] at he1' he2'
    rcases he1' with rfl | ⟨_, hu1, hv1⟩
    · rcases he2' with h | ⟨_, hu2, hv2⟩
      · exact hne12 h
      · rcases he1_inc with rfl | rfl; exact hx_notV2 hu2; exact hx_notV2 hv2
    · rcases he2' with rfl | ⟨_, hu2, _⟩
      · rcases he2_inc with rfl | rfl; exact hx_notV1 hu1; exact hx_notV1 hv1
      · exact Finset.disjoint_left.mp hdisj_V12 hu1 hu2
  have hB1_verts : ∀ e ∈ B1, ∀ z, (u e = z ∨ v e = z) → z = x ∨ z ∈ V1 := by
    intro e he z hz
    simp only [B1, Finset.mem_insert, Finset.mem_filter] at he
    rcases he with rfl | ⟨_, hu1, hv1⟩
    · rcases hy1_e1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hz with h3 | h4
      · exact Or.inl (h3.symm.trans h1)
      · exact Or.inr (by rw [← h4, h2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩)
      · exact Or.inr (by rw [← h3, h2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩)
      · exact Or.inl (h4.symm.trans h1)
    · rcases hz with rfl | rfl; exact Or.inr hu1; exact Or.inr hv1
  have hB2_verts : ∀ e ∈ B2, ∀ z, (u e = z ∨ v e = z) → z = x ∨ z ∈ V2 := by
    intro e he z hz
    simp only [B2, Finset.mem_insert, Finset.mem_filter] at he
    rcases he with rfl | ⟨_, hu2, hv2⟩
    · rcases hy2_e2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hz with h3 | h4
      · exact Or.inl (h3.symm.trans h1)
      · exact Or.inr (by rw [← h4, h2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩)
      · exact Or.inr (by rw [← h3, h2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩)
      · exact Or.inl (h4.symm.trans h1)
    · rcases hz with rfl | rfl; exact Or.inr hu2; exact Or.inr hv2
  refine ⟨x, e0, e1, e2, B1, B2, he0E, he1E, he2E, hne01, hne02, hne12, he0_inc, he1_inc, he2_inc,
          Finset.insert_subset he1E (Finset.filter_subset _ _),
          Finset.insert_subset he2E (Finset.filter_subset _ _),
          Finset.mem_insert_self _ _, Finset.mem_insert_self _ _,
          he0_notB1, he0_notB2, hdisj_B12, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- No edge in B1 shares a vertex with any edge in (E \ (B1 ∪ B2)).erase e0!
    intro e heB1 e' he'rem z hz1 hz2
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_union] at he'rem
    rcases he'rem with ⟨hne'0, he'E, hne'B⟩
    have hne'1 : e' ≠ e1 := fun h => hne'B (Or.inl (h ▸ Finset.mem_insert_self _ _))
    have hne'2 : e' ≠ e2 := fun h => hne'B (Or.inr (h ▸ Finset.mem_insert_self _ _))
    rcases hB1_verts e heB1 z hz1 with rfl | hzV1
    · rcases hall_incX e' he'E hz2 with rfl | rfl | rfl
      · exact hne'0 rfl
      · exact hne'1 rfl
      · exact hne'2 rfl
    · have hu1 : u e' ∈ V1 := by rcases hz2 with rfl | rfl; exact hzV1; exact (hV1_closed e' he'E hne'1).mpr hzV1
      have hv1 : v e' ∈ V1 := (hV1_closed e' he'E hne'1).mp hu1
      exact hne'B (Or.inl (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨he'E, hu1, hv1⟩)))
  · -- No edge in B2 shares a vertex with any edge in (E \ (B1 ∪ B2)).erase e0!
    intro e heB2 e' he'rem z hz1 hz2
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_union] at he'rem
    rcases he'rem with ⟨hne'0, he'E, hne'B⟩
    have hne'1 : e' ≠ e1 := fun h => hne'B (Or.inl (h ▸ Finset.mem_insert_self _ _))
    have hne'2 : e' ≠ e2 := fun h => hne'B (Or.inr (h ▸ Finset.mem_insert_self _ _))
    rcases hB2_verts e heB2 z hz1 with rfl | hzV2
    · rcases hall_incX e' he'E hz2 with rfl | rfl | rfl
      · exact hne'0 rfl
      · exact hne'1 rfl
      · exact hne'2 rfl
    · have hu2 : u e' ∈ V2 := by rcases hz2 with rfl | rfl; exact hzV2; exact (hV2_closed e' he'E hne'2).mpr hzV2
      have hv2 : v e' ∈ V2 := (hV2_closed e' he'E hne'2).mp hu2
      exact hne'B (Or.inr (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨he'E, hu2, hv2⟩)))
  · -- Any vertex shared by B1 and B2 equals x!
    intro e heB1 e' heB2 z hz1 hz2
    rcases hB1_verts e heB1 z hz1 with rfl | hzV1
    · rfl
    · rcases hB2_verts e' heB2 z hz2 with rfl | hzV2
      · rfl
      · exact absurd hzV2 (Finset.disjoint_left.mp hdisj_V12 hzV1)
  · -- Every z ≠ x has deg B1 z ≤ 2 ∧ deg B2 z ≤ 2!
    intro z hzx
    constructor
    · by_cases hz1 : z ∈ V1
      · have hnd3 : deg u v E z ≠ 3 := fun h => hV1_noD3 z hz1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hle3 := hdeg3 z
        have hB1_sub : B1 ⊆ E := Finset.insert_subset he1E (Finset.filter_subset _ _)
        have hmono : deg u v B1 z ≤ deg u v E z := deg_mono u v hB1_sub z
        omega
      · have h0 : deg u v B1 z = 0 := by
          rw [deg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he hinc
          rcases hB1_verts e he z hinc with h | h; exact hzx h; exact hz1 h
        omega
    · by_cases hz2 : z ∈ V2
      · have hnd3 : deg u v E z ≠ 3 := fun h => hV2_noD3 z hz2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hle3 := hdeg3 z
        have hB2_sub : B2 ⊆ E := Finset.insert_subset he2E (Finset.filter_subset _ _)
        have hmono : deg u v B2 z ≤ deg u v E z := deg_mono u v hB2_sub z
        omega
      · have h0 : deg u v B2 z = 0 := by
          rw [deg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he hinc
          rcases hB2_verts e he z hinc with h | h; exact hzx h; exact hz2 h
        omega
  · -- deg B1 x = 1!
    have hf : B1.filter (fun e => u e = x ∨ v e = x) = {e1} := by
      ext e; simp only [B1, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | ⟨_, hu1, hv1⟩, hinc⟩
        · rfl
        · exfalso; rcases hinc with rfl | rfl; exact hx_notV1 hu1; exact hx_notV1 hv1
      · rintro rfl; exact ⟨Or.inl rfl, he1_inc⟩
    dsimp only [deg]; rw [hf, Finset.card_singleton]
  · -- deg B2 x = 1!
    have hf : B2.filter (fun e => u e = x ∨ v e = x) = {e2} := by
      ext e; simp only [B2, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | ⟨_, hu2, hv2⟩, hinc⟩
        · rfl
        · exfalso; rcases hinc with rfl | rfl; exact hx_notV2 hu2; exact hx_notV2 hv2
      · rintro rfl; exact ⟨Or.inl rfl, he2_inc⟩
    dsimp only [deg]; rw [hf, Finset.card_singleton]

-- Inductive construction of optimal edge-vector assignment on any max-deg-3 subforest E!
private lemma build_edge_vectors {n m : Nat} {u v : Fin m → Fin n}
    (hno_loop : ∀ e, u e ≠ v e)
    (hforest : ∀ F : Finset (Fin m), F.Nonempty → ∃ x, deg u v F x = 1) :
    ∀ (sz : Nat) (E : Finset (Fin m)), E.card = sz → (∀ i, deg u v E i ≤ 3) →
      ∃ (k : Nat) (w : Fin m → Fin k → ZMod 2),
        (∃ Fstar ⊆ E, (∀ i, deg u v Fstar i ≤ 2) ∧ Fstar.card = k) ∧
        (∀ S ⊆ E, S.Nonempty → (∀ i, deg u v S i ≤ 2) → ∃ j : Fin k, ∑ e ∈ S, w e j ≠ 0) := by
  intro sz
  induction sz using Nat.strong_induction_on with
  | ind sz ih =>
    intro E hEcard hdeg3
    by_cases hex3 : ∃ x : Fin n, deg u v E x = 3
    · obtain ⟨x, e0, e1, e2, B1, B2, he0E, he1E, he2E, hne01, hne02, hne12,
              he0_inc, he1_inc, he2_inc, hB1E, hB2E, he1B1, he2B2, he0nB1, he0nB2, hdisj12,
              hsep1, hsep2, hsep12, hB_deg2, hB1x, hB2x⟩ :=
        exists_leaf_deg3 hno_loop hforest E hdeg3 hex3
      let Erem : Finset (Fin m) := (E \ (B1 ∪ B2)).erase e0
      have hErem_sub : Erem ⊆ E := (Finset.erase_subset e0 _).trans Finset.sdiff_subset
      have hErem_lt : Erem.card < sz := by
        have hlt : Erem.card < E.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          exact ⟨hErem_sub, fun h => (Finset.notMem_erase e0 _) (h ▸ he0E)⟩
        omega
      obtain ⟨krem, wrem, ⟨Frem, hFrem_sub, hFrem_deg2, hFrem_card⟩, hFrem_indep⟩ :=
        ih Erem.card hErem_lt Erem rfl (fun i => le_trans (deg_mono u v hErem_sub i) (hdeg3 i))
      -- Extra edges: B_extra = (B1.erase e1) ∪ (B2.erase e2), size = B1.card + B2.card - 2!
      let Bext : Finset (Fin m) := (B1.erase e1) ∪ (B2.erase e2)
      have hdisj_ext : Disjoint (B1.erase e1) (B2.erase e2) :=
        hdisj12.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
      have hBext_card : Bext.card + 2 = B1.card + B2.card := by
        rw [Finset.card_union_of_disjoint hdisj_ext]
        have h1 := Finset.card_erase_add_one he1B1
        have h2 := Finset.card_erase_add_one he2B2
        omega
      let k := krem + 2 + Bext.card
      let eBext : Bext ≃ Fin Bext.card := Fintype.equivFinOfCardEq (by simp)
      -- Define w : Fin m → Fin k → ZMod 2!
      -- Coords [0..krem-1]: wrem on Erem
      -- Coord krem: 1 on e0 and e2
      -- Coord krem + 1: 1 on e1 and e2
      -- Coords [krem + 2 .. k - 1]: standard basis on Bext!
      let w : Fin m → Fin k → ZMod 2 := fun e j =>
        if h1 : j.1 < krem then
          if e ∈ Erem then wrem e ⟨j.1, h1⟩ else 0
        else if j.1 = krem then
          if e = e0 ∨ e = e2 then 1 else 0
        else if j.1 = krem + 1 then
          if e = e1 ∨ e = e2 then 1 else 0
        else
          if h2 : e ∈ Bext then
            if (eBext ⟨e, h2⟩).1 = j.1 - (krem + 2) then 1 else 0
          else 0
      -- Witness Fstar = Frem ∪ B1 ∪ B2!
      have hdisj_rem_B : Disjoint Frem (B1 ∪ B2) := by
        rw [Finset.disjoint_left]; intro e heF heB
        exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (hFrem_sub heF)).2).2 heB
      refine ⟨k, w, ⟨Frem ∪ (B1 ∪ B2), ?_, ?_, ?_⟩, ?_⟩
      · exact Finset.union_subset (hFrem_sub.trans hErem_sub) (Finset.union_subset hB1E hB2E)
      · intro z
        by_cases hzx : z = x
        · subst z
          have hFrem_x : deg u v Frem x = 0 := by
            rw [deg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro e he hinc
            exact hsep1 e1 he1B1 e (hFrem_sub he) x he1_inc hinc
          dsimp only [deg] at hFrem_x hB1x hB2x ⊢
          rw [Finset.filter_union, Finset.card_union_of_disjoint (hdisj_rem_B.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
              Finset.filter_union, Finset.card_union_of_disjoint (hdisj12.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
          omega
        · -- z ≠ x: at most ONE of Frem, B1, B2 can be incident to z!
          by_cases hinc1 : ∃ e ∈ B1, u e = z ∨ v e = z
          · obtain ⟨eb1, heb1, hzb1⟩ := hinc1
            have h0_rem : deg u v Frem z = 0 := by
              rw [deg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro e he hinc; exact hsep1 eb1 heb1 e (hFrem_sub he) z hzb1 hinc
            have h0_B2 : deg u v B2 z = 0 := by
              rw [deg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro e he hinc; exact hzx (hsep12 eb1 heb1 e he z hzb1 hinc)
            dsimp only [deg] at h0_rem h0_B2 ⊢
            rw [Finset.filter_union, Finset.card_union_of_disjoint (hdisj_rem_B.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
                Finset.filter_union, Finset.card_union_of_disjoint (hdisj12.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
            have := (hB_deg2 z hzx).1; dsimp only [deg] at this; omega
          · have h0_B1 : deg u v B1 z = 0 := by
              rw [deg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro e he hinc; exact hinc1 ⟨e, he, hinc⟩
            by_cases hinc2 : ∃ e ∈ B2, u e = z ∨ v e = z
            · obtain ⟨eb2, heb2, hzb2⟩ := hinc2
              have h0_rem : deg u v Frem z = 0 := by
                rw [deg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro e he hinc; exact hsep2 eb2 heb2 e (hFrem_sub he) z hzb2 hinc
              dsimp only [deg] at h0_rem h0_B1 ⊢
              rw [Finset.filter_union, Finset.card_union_of_disjoint (hdisj_rem_B.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
                  Finset.filter_union, Finset.card_union_of_disjoint (hdisj12.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
              have := (hB_deg2 z hzx).2; dsimp only [deg] at this; omega
            · have h0_B2 : deg u v B2 z = 0 := by
                rw [deg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro e he hinc; exact hinc2 ⟨e, he, hinc⟩
              dsimp only [deg] at h0_B1 h0_B2 ⊢
              rw [Finset.filter_union, Finset.card_union_of_disjoint (hdisj_rem_B.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
                  Finset.filter_union, Finset.card_union_of_disjoint (hdisj12.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
              have := hFrem_deg2 z; dsimp only [deg] at this; omega
      · rw [Finset.card_union_of_disjoint hdisj_rem_B, Finset.card_union_of_disjoint hdisj12, hFrem_card]
        omega
      · -- Independence check: ∀ S ⊆ E, S.Nonempty → (∀ i, deg S i ≤ 2) → ∃ j, ∑ e ∈ S, w e j ≠ 0!
        intro S hSE hSne hSdeg2
        -- First check if S contains any edge of Bext!
        by_cases hSext : ∃ e_ext ∈ S, e_ext ∈ Bext
        · obtain ⟨e_ext, heS, heB⟩ := hSext
          let j : Fin k := ⟨krem + 2 + (eBext ⟨e_ext, heB⟩).1, by have := (eBext ⟨e_ext, heB⟩).2; omega⟩
          refine ⟨j, ?_⟩
          have hsum1 : ∑ e ∈ S, w e j = 1 := by
            rw [Finset.sum_eq_single e_ext]
            · simp only [w, j]
              have h1 : ¬ krem + 2 + (eBext ⟨e_ext, heB⟩).1 < krem := by omega
              have h2 : krem + 2 + (eBext ⟨e_ext, heB⟩).1 ≠ krem := by omega
              have h3 : krem + 2 + (eBext ⟨e_ext, heB⟩).1 ≠ krem + 1 := by omega
              rw [dif_neg h1, if_neg h2, if_neg h3, dif_pos heB, if_pos (by omega)]
            · intro e _ hne
              simp only [w, j]
              have h1 : ¬ krem + 2 + (eBext ⟨e_ext, heB⟩).1 < krem := by omega
              have h2 : krem + 2 + (eBext ⟨e_ext, heB⟩).1 ≠ krem := by omega
              have h3 : krem + 2 + (eBext ⟨e_ext, heB⟩).1 ≠ krem + 1 := by omega
              rw [dif_neg h1, if_neg h2, if_neg h3]
              by_cases heB' : e ∈ Bext
              · rw [dif_pos heB', if_neg]
                intro heq
                have hfin : eBext ⟨e, heB'⟩ = eBext ⟨e_ext, heB⟩ := Fin.ext (by omega)
                exact hne (congrArg Subtype.val (eBext.injective hfin))
              · rw [dif_neg heB']
            · intro h; exact absurd heS h
          rw [hsum1]; decide
        · push_neg at hSext
          -- S contains NO edges of Bext! Check coordinates krem and krem + 1!
          let j0 : Fin k := ⟨krem, by omega⟩
          let j1 : Fin k := ⟨krem + 1, by omega⟩
          have hj0_val : ∑ e ∈ S, w e j0 = (if e0 ∈ S then (1 : ZMod 2) else 0) + (if e2 ∈ S then 1 else 0) := by
            have hrew : ∀ e ∈ S, w e j0 = (if e = e0 then (1 : ZMod 2) else 0) + (if e = e2 then 1 else 0) := by
              intro e _
              simp only [w, j0, lt_irrefl, ↓reduceDIte, ↓reduceIte]
              by_cases h0 : e = e0
              · subst h0; simp [hne02]
              · by_cases h2 : e = e2
                · subst h2; simp [h0]
                · simp [h0, h2]
            rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
          have hj1_val : ∑ e ∈ S, w e j1 = (if e1 ∈ S then (1 : ZMod 2) else 0) + (if e2 ∈ S then 1 else 0) := by
            have hrew : ∀ e ∈ S, w e j1 = (if e = e1 then (1 : ZMod 2) else 0) + (if e = e2 then 1 else 0) := by
              intro e _
              dsimp only [w, j1]
              have hlt : ¬ krem + 1 < krem := by omega
              have hne : krem + 1 ≠ krem := by omega
              rw [dif_neg hlt, if_neg hne, if_pos rfl]
              by_cases h1 : e = e1
              · subst h1; simp [hne12]
              · by_cases h2 : e = e2
                · subst h2; simp [h1]
                · simp [h1, h2]
            rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
          by_cases hs0 : ∑ e ∈ S, w e j0 ≠ 0
          · exact ⟨j0, hs0⟩
          · by_cases hs1 : ∑ e ∈ S, w e j1 ≠ 0
            · exact ⟨j1, hs1⟩
            · push_neg at hs0 hs1
              rw [hj0_val] at hs0; rw [hj1_val] at hs1
              have hnot2 : e2 ∉ S := by
                intro he2S
                have he0S : e0 ∈ S := by
                  by_contra h0; simp [h0, he2S] at hs0
                have he1S : e1 ∈ S := by
                  by_contra h1; simp [h1, he2S] at hs1
                have hsub : ({e0, e1, e2} : Finset (Fin m)) ⊆ S.filter (fun e => u e = x ∨ v e = x) := by
                  intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
                  rcases he with rfl | rfl | rfl
                  · exact Finset.mem_filter.mpr ⟨he0S, he0_inc⟩
                  · exact Finset.mem_filter.mpr ⟨he1S, he1_inc⟩
                  · exact Finset.mem_filter.mpr ⟨he2S, he2_inc⟩
                have hc := Finset.card_le_card hsub
                have h3 : ({e0, e1, e2} : Finset (Fin m)).card = 3 := by
                  rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
                have := hSdeg2 x; dsimp only [deg] at this; omega
              have hnot0 : e0 ∉ S := by intro h0; simp [h0, hnot2] at hs0
              have hnot1 : e1 ∉ S := by intro h1; simp [h1, hnot2] at hs1
              -- Therefore S ⊆ Erem!
              have hSrem : S ⊆ Erem := by
                intro e heS
                refine Finset.mem_erase.mpr ⟨fun h => hnot0 (h ▸ heS), Finset.mem_sdiff.mpr ⟨hSE heS, ?_⟩⟩
                intro heB; rw [Finset.mem_union] at heB
                rcases heB with h1 | h2
                · by_cases h : e = e1
                  · exact hnot1 (h ▸ heS)
                  · exact hSext e heS (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h, h1⟩))
                · by_cases h : e = e2
                  · exact hnot2 (h ▸ heS)
                  · exact hSext e heS (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h, h2⟩))
              obtain ⟨j', hj'⟩ := hFrem_indep S hSrem hSne hSdeg2
              refine ⟨⟨j'.1, by have := j'.2; omega⟩, ?_⟩
              have hrew : ∀ e ∈ S, w e ⟨j'.1, by have := j'.2; omega⟩ = wrem e j' := by
                intro e heS
                simp only [w, j'.2, ↓reduceDIte, hSrem heS, ↓reduceIte]
              rw [Finset.sum_congr rfl hrew]; exact hj'
    · -- Base case: ∀ i, deg E i ≤ 2! Give every edge of E its own standard basis vector!
      have hdeg2 : ∀ i, deg u v E i ≤ 2 := by
        intro i; have h3 := hdeg3 i
        have hne3 : deg u v E i ≠ 3 := fun h => hex3 ⟨i, h⟩
        omega
      let eE : E ≃ Fin E.card := Fintype.equivFinOfCardEq (by simp)
      let w : Fin m → Fin E.card → ZMod 2 := fun e j =>
        if he : e ∈ E then if eE ⟨e, he⟩ = j then 1 else 0 else 0
      refine ⟨E.card, w, ⟨E, Finset.Subset.refl E, hdeg2, rfl⟩, ?_⟩
      intro S hSE hSne _
      obtain ⟨e0, he0S⟩ := hSne
      refine ⟨eE ⟨e0, hSE he0S⟩, ?_⟩
      have hsum1 : ∑ e ∈ S, w e (eE ⟨e0, hSE he0S⟩) = 1 := by
        rw [Finset.sum_eq_single e0]
        · simp [w, hSE he0S]
        · intro e heS hne
          simp only [w, hSE heS, ↓reduceDIte]
          rw [if_neg]; intro heq; exact hne (congrArg Subtype.val (eE.injective heq))
        · intro h; exact absurd he0S h
      rw [hsum1]; decide

private lemma part2_bwd {n m h : Nat} {u v : Fin m → Fin n}
    (hno_loop : ∀ e, u e ≠ v e)
    (hforest : ∀ F : Finset (Fin m), F.Nonempty → ∃ x, deg u v F x = 1)
    (hdeg3 : ∀ i, deg u v Finset.univ i ≤ 3)
    (hmax : ∀ F : Finset (Fin m), (∀ i, deg u v F i ≤ 2) → F.card ≤ h) :
    ∃ P : Fin h → Finset (Fin n), ∀ U : Finset (Fin n), ∀ π ρ : Equiv.Perm (Fin n),
      (∀ i, π i = i ∨ ∃ e, (u e = i ∧ v e = π i) ∨ (v e = i ∧ u e = π i)) →
      (∀ i, ρ i = i ∨ ∃ e, (u e = i ∧ v e = ρ i) ∨ (v e = i ∧ u e = ρ i)) →
      (∀ j, ((U.image π) ∩ P j).card % 2 = ((U.image ρ) ∩ P j).card % 2) →
      U.image π = U.image ρ := by
  obtain ⟨k, w0, ⟨Fstar, _, hFs_deg2, hFs_card⟩, h_indep⟩ :=
    build_edge_vectors hno_loop hforest Finset.univ.card Finset.univ rfl hdeg3
  have hk_le : k ≤ h := by rw [← hFs_card]; exact hmax Fstar hFs_deg2
  let w : Fin m → Fin h → ZMod 2 := fun e j => if hj : j.1 < k then w0 e ⟨j.1, hj⟩ else 0
  obtain ⟨V, hV⟩ := exists_vertex_vec hno_loop hforest w
  let P : Fin h → Finset (Fin n) := fun j => Finset.univ.filter (fun x => V x j = 1)
  have hevec_eq : ∀ e : Fin m, ∀ j : Fin h, evec u v P e j = w e j := by
    intro e j
    simp only [evec, P, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : ∀ a : ZMod 2, (if a = 1 then (1 : ZMod 2) else 0) = a := by decide
    rw [h1, h1, hV]
  refine ⟨P, ?_⟩
  intro U π ρ hπ hρ hmod
  obtain ⟨M1, hM1, rfl⟩ := exists_matching_of_good hno_loop hforest π hπ
  obtain ⟨M2, hM2, rfl⟩ := exists_matching_of_good hno_loop hforest ρ hρ
  rw [image_eq_iff_cut_eq hno_loop hforest U hM1 hM2]
  by_contra hne
  let S := symmDiff (cutOf u v U M1) (cutOf u v U M2)
  have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => hne (symmDiff_eq_bot.mp h))
  have hSdeg2 : ∀ i, deg u v S i ≤ 2 := by
    intro i
    have hsub : S ⊆ M1 ∪ M2 := by
      intro e he; rw [Finset.mem_symmDiff] at he
      rcases he with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Finset.mem_union_left M2 (Finset.mem_filter.mp h1).1
      · exact Finset.mem_union_right M1 (Finset.mem_filter.mp h2).1
    have h1 := deg_mono u v hsub i
    have h2 : deg u v (M1 ∪ M2) i ≤ deg u v M1 i + deg u v M2 i := by
      dsimp only [deg]; rw [Finset.filter_union]; exact Finset.card_union_le _ _
    have hm1 := hM1 i; have hm2 := hM2 i; omega
  obtain ⟨j0, hj0⟩ := h_indep S (Finset.subset_univ S) hSne hSdeg2
  let j : Fin h := ⟨j0.1, by have := j0.2; omega⟩
  have hsum_eq : ∑ e ∈ cutOf u v U M1, evec u v P e j = ∑ e ∈ cutOf u v U M2, evec u v P e j := by
    have h1 := parity_of_matching hno_loop P U hM1 j
    have h2 := parity_of_matching hno_loop P U hM2 j
    have hm := (card_mod2_eq_iff_zmod2 _ _).mp (hmod j)
    rw [h1, h2] at hm
    exact add_left_cancel hm
  have hsumS : ∑ e ∈ S, evec u v P e j = 0 := by
    let A := cutOf u v U M1
    let B := cutOf u v U M2
    have h12 : (∑ e ∈ A, evec u v P e j) + (∑ e ∈ B, evec u v P e j) = 0 := by
      dsimp only [A, B]; rw [hsum_eq]
      have h2z : ∀ a : ZMod 2, a + a = 0 := by decide
      exact h2z _
    have hpart1 : A = (A \ B) ∪ (A ∩ B) := (Finset.sdiff_union_inter A B).symm
    have hpart2 : B = (B \ A) ∪ (A ∩ B) := by rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter B A).symm
    have hS_eq : S = (A \ B) ∪ (B \ A) := Finset.symmDiff_def A B
    have hsum1 : ∑ e ∈ A, evec u v P e j =
        (∑ e ∈ A \ B, evec u v P e j) + (∑ e ∈ A ∩ B, evec u v P e j) := by
      conv_lhs => rw [hpart1]
      exact Finset.sum_union (Finset.disjoint_sdiff_inter A B)
    have hsum2 : ∑ e ∈ B, evec u v P e j =
        (∑ e ∈ B \ A, evec u v P e j) + (∑ e ∈ A ∩ B, evec u v P e j) := by
      conv_lhs => rw [hpart2]
      exact Finset.sum_union (by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter B A)
    rw [hsum1, hsum2] at h12
    have hdisj_sd : Disjoint (A \ B) (B \ A) :=
      Finset.disjoint_left.mpr (fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)
    rw [hS_eq, Finset.sum_union hdisj_sd]
    have h2z : ∀ a : ZMod 2, a + a = 0 := by decide
    have hi : (∑ e ∈ A ∩ B, evec u v P e j) + (∑ e ∈ A ∩ B, evec u v P e j) = 0 := h2z _
    calc (∑ e ∈ A \ B, evec u v P e j) + (∑ e ∈ B \ A, evec u v P e j)
        = (∑ e ∈ A \ B, evec u v P e j) + (∑ e ∈ B \ A, evec u v P e j) +
          ((∑ e ∈ A ∩ B, evec u v P e j) + (∑ e ∈ A ∩ B, evec u v P e j)) := by rw [hi, add_zero]
      _ = (∑ e ∈ A \ B, evec u v P e j) + (∑ e ∈ A ∩ B, evec u v P e j) +
          ((∑ e ∈ B \ A, evec u v P e j) + (∑ e ∈ A ∩ B, evec u v P e j)) := by ring
      _ = 0 := h12
  have hrew : ∑ e ∈ S, evec u v P e j = ∑ e ∈ S, w0 e j0 :=
    Finset.sum_congr rfl (fun e _ => by rw [hevec_eq]; simp only [w, j, j0.2, ↓reduceDIte])
  rw [hrew] at hsumS
  exact hj0 hsumS

end PEqualNP.Outside.L_lib_1683_aux

theorem PEqualNP.Outside.L_lib_1683 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (n m : Nat) (u v : Fin m → Fin n), 0 < n →
      let deg := fun (F : Finset (Fin m)) (x : Fin n) =>
        (F.filter (fun e => u e = x ∨ v e = x)).card
      (∀ e, u e ≠ v e) → (∀ F, F.Nonempty → ∃ x, deg F x = 1) →
      let good := fun π : Equiv.Perm (Fin n) => ∀ i, π i = i ∨
        ∃ e, (u e = i ∧ v e = π i) ∨ (v e = i ∧ u e = π i)
      let RowSet := Finset (Fin n)
      let image := fun (U : RowSet) (π : Equiv.Perm (Fin n)) => U.image (fun i => π i)
      ∀ h : Nat,
        let reads := fun (P : Fin h → RowSet) (U : RowSet) =>
          ∀ π ρ, good π → good ρ →
            (∀ j, ((image U π) ∩ P j).card % 2 = ((image U ρ) ∩ P j).card % 2) →
            image U π = image U ρ
        ((∃ (P : Fin h → RowSet) (T : Finset RowSet), Finset.univ ∈ T ∧
          (∀ U ∈ T, U.Nonempty ∧ reads P U) ∧
          ∀ U ∈ T, 2 ≤ U.card → ∃ L ∈ T, ∃ R ∈ T, Disjoint L R ∧ L ∪ R = U) ↔
          ∀ i, deg Finset.univ i + 1 ≤ 2^h) ∧
        ((∀ i, deg Finset.univ i ≤ 3) →
          ((∃ P : Fin h → RowSet, ∀ U, reads P U) ↔
            ∀ F : Finset (Fin m), (∀ i, deg F i ≤ 2) → F.card ≤ h)) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n m u v hn
  dsimp only
  intro hno_loop hforest h
  have hdeg_eq : ∀ (F : Finset (Fin m)) (x : Fin n),
      (F.filter (fun e => u e = x ∨ v e = x)).card =
        PEqualNP.Outside.L_lib_1683_aux.deg u v F x := by
    intro F x
    unfold PEqualNP.Outside.L_lib_1683_aux.deg
    congr 1; ext e; simp
  have hforest' : ∀ F : Finset (Fin m), F.Nonempty →
      ∃ x, PEqualNP.Outside.L_lib_1683_aux.deg u v F x = 1 := by
    intro F hF
    obtain ⟨x, hx⟩ := hforest F hF
    exact ⟨x, by rw [← hdeg_eq]; exact hx⟩
  have hreads_iff : ∀ (P : Fin h → Finset (Fin n)) (U : Finset (Fin n)),
      (∀ π ρ : Equiv.Perm (Fin n),
        (∀ i, π i = i ∨ ∃ e, (u e = i ∧ v e = π i) ∨ (v e = i ∧ u e = π i)) →
        (∀ i, ρ i = i ∨ ∃ e, (u e = i ∧ v e = ρ i) ∨ (v e = i ∧ u e = ρ i)) →
        (∀ j, ((U.image (fun i => π i)) ∩ P j).card % 2 =
          ((U.image (fun i => ρ i)) ∩ P j).card % 2) →
        U.image (fun i => π i) = U.image (fun i => ρ i)) ↔
      (∀ π ρ : Equiv.Perm (Fin n),
        (∀ i, π i = i ∨ ∃ e, (u e = i ∧ v e = π i) ∨ (v e = i ∧ u e = π i)) →
        (∀ i, ρ i = i ∨ ∃ e, (u e = i ∧ v e = ρ i) ∨ (v e = i ∧ u e = ρ i)) →
        (∀ j, ((@Finset.image _ _ (instDecidableEqFin n) π U) ∩ P j).card % 2 =
          ((@Finset.image _ _ (instDecidableEqFin n) ρ U) ∩ P j).card % 2) →
        @Finset.image _ _ (instDecidableEqFin n) π U = @Finset.image _ _ (instDecidableEqFin n) ρ U) := by
    intro P U
    have himg : ∀ π : Equiv.Perm (Fin n),
        U.image (fun i => π i) = @Finset.image _ _ (instDecidableEqFin n) π U := by
      intro π; ext x; simp
    simp only [himg]
  constructor
  · constructor
    · rintro ⟨P, T, huniv, hT, hsplit⟩
      intro i
      rw [hdeg_eq]
      refine PEqualNP.Outside.L_lib_1683_aux.part1_fwd hno_loop hforest' P T huniv ?_ ?_ i
      · intro U hU
        refine ⟨(hT U hU).1, ?_⟩
        intro π ρ hπ hρ hmod
        apply (hreads_iff P U).mp (hT U hU).2 π ρ hπ hρ
        intro j; convert hmod j using 2 <;> congr 1 <;> ext x <;> simp
      · intro U hU hcard
        obtain ⟨L, hL, R, hR, hdisj, hunion⟩ := hsplit U hU hcard
        exact ⟨L, hL, R, hR, hdisj, by convert hunion using 1; ext x; simp⟩
    · intro hdeg_le
      have hdeg_le' : ∀ i : Fin n, PEqualNP.Outside.L_lib_1683_aux.deg u v Finset.univ i + 1 ≤ 2 ^ h := by
        intro i; rw [← hdeg_eq]; exact hdeg_le i
      obtain ⟨P, T, huniv, hT, hsplit⟩ :=
        PEqualNP.Outside.L_lib_1683_aux.part1_bwd hn hno_loop hforest' hdeg_le'
      refine ⟨P, T, huniv, ?_, ?_⟩
      · intro U hU
        refine ⟨(hT U hU).1, (hreads_iff P U).mpr ?_⟩
        intro π ρ hπ hρ hmod
        apply (hT U hU).2 π ρ hπ hρ
        intro j; convert hmod j using 2 <;> congr 1 <;> ext x <;> simp
      · intro U hU hcard
        obtain ⟨L, hL, R, hR, hdisj, hunion⟩ := hsplit U hU hcard
        exact ⟨L, hL, R, hR, hdisj, by convert hunion using 1; ext x; simp⟩
  · intro hdeg3
    have hdeg3' : ∀ i : Fin n, PEqualNP.Outside.L_lib_1683_aux.deg u v Finset.univ i ≤ 3 := by
      intro i; rw [← hdeg_eq]; exact hdeg3 i
    constructor
    · rintro ⟨P, hall⟩ F hF
      have hF' : ∀ i, PEqualNP.Outside.L_lib_1683_aux.deg u v F i ≤ 2 := by
        intro i; rw [← hdeg_eq]; exact hF i
      refine PEqualNP.Outside.L_lib_1683_aux.part2_fwd hno_loop hforest' P ?_ F hF'
      intro U π ρ hπ hρ hmod
      apply (hreads_iff P U).mp (hall U) π ρ hπ hρ
      intro j; convert hmod j using 2 <;> congr 1 <;> ext x <;> simp
    · intro hmax
      have hmax' : ∀ F : Finset (Fin m),
          (∀ i, PEqualNP.Outside.L_lib_1683_aux.deg u v F i ≤ 2) → F.card ≤ h := by
        intro F hF
        exact hmax F (fun i => by rw [hdeg_eq]; exact hF i)
      obtain ⟨P, hall⟩ := PEqualNP.Outside.L_lib_1683_aux.part2_bwd hno_loop hforest' hdeg3' hmax'
      refine ⟨P, fun U => (hreads_iff P U).mpr ?_⟩
      intro π ρ hπ hρ hmod
      apply hall U π ρ hπ hρ
      intro j; convert hmod j using 2 <;> congr 1 <;> ext x <;> simp
