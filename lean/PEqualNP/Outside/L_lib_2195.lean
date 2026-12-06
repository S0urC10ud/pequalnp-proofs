import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_2195

-- =========================================================================
-- SECTION 1: Generic Exact Integer Circulation Splitting
-- =========================================================================

private def isCirc {V E : Type*} [DecidableEq V] [Fintype E]
    (src dst : E → V) (c : E → Int) : Prop :=
  ∀ v : V,
    (∑ e : E, if src e = v then c e else 0) =
    (∑ e : E, if dst e = v then c e else 0)

private def eTail {V E : Type*} (src dst : E → V) (p : E × Bool) : V :=
  if p.2 then src p.1 else dst p.1

private def eHead {V E : Type*} (src dst : E → V) (p : E × Bool) : V :=
  if p.2 then dst p.1 else src p.1

private def trailFlow {E : Type*} [DecidableEq E] : List (E × Bool) → E → Int
  | [], _ => 0
  | (e0, dir) :: rest, e =>
    (if e = e0 then (if dir then 1 else -1) else 0) + trailFlow rest e

private lemma trailFlow_zero_of_not_mem {E : Type*} [DecidableEq E]
    (L : List (E × Bool)) (e : E) (h : e ∉ L.map Prod.fst) :
    trailFlow L e = 0 := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨e0, dir⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [trailFlow, ite_eq_right_iff]
    rw [show (if e = e0 then (if dir then (1 : Int) else -1) else 0) = 0 from if_neg h.1, zero_add]
    exact ih h.2

private lemma trailFlow_val {E : Type*} [DecidableEq E]
    (L : List (E × Bool)) (hnd : (L.map Prod.fst).Nodup) (e : E) :
    trailFlow L e = -1 ∨ trailFlow L e = 0 ∨ trailFlow L e = 1 := by
  induction L with
  | nil => exact Or.inr (Or.inl rfl)
  | cons p rest ih =>
    rcases p with ⟨e0, dir⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    by_cases he : e = e0
    · subst he
      simp only [trailFlow, ↓reduceIte, trailFlow_zero_of_not_mem rest e hnd.1, add_zero]
      cases dir
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
    · simp only [trailFlow, if_neg he, zero_add]
      exact ih hnd.2

private lemma trailFlow_head_ne_zero {E : Type*} [DecidableEq E]
    (e0 : E) (dir : Bool) (rest : List (E × Bool))
    (hnd : (((e0, dir) :: rest).map Prod.fst).Nodup) :
    trailFlow ((e0, dir) :: rest) e0 ≠ 0 := by
  simp only [List.map_cons, List.nodup_cons] at hnd
  simp only [trailFlow, ↓reduceIte, trailFlow_zero_of_not_mem rest e0 hnd.1, add_zero]
  cases dir <;> decide

private lemma trailFlow_div {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (src dst : E → V) (L : List (E × Bool)) (hLne : L ≠ [])
    (hchain : List.IsChain (fun a b => eHead src dst a = eTail src dst b) L)
    (v : V) :
    (∑ e : E, if src e = v then trailFlow L e else 0) -
    (∑ e : E, if dst e = v then trailFlow L e else 0) =
    (if eTail src dst (L.head hLne) = v then (1 : Int) else 0) -
    (if eHead src dst (L.getLast hLne) = v then (1 : Int) else 0) := by
  induction L with
  | nil => exact absurd rfl hLne
  | cons p rest ih =>
    rcases p with ⟨e0, dir⟩
    have hsplit_src :
        (∑ e : E, if src e = v then trailFlow ((e0, dir) :: rest) e else 0) =
        (if src e0 = v then (if dir then (1 : Int) else -1) else 0) +
        (∑ e : E, if src e = v then trailFlow rest e else 0) := by
      have h1 : ∀ e : E,
          (if src e = v then trailFlow ((e0, dir) :: rest) e else 0) =
          (if e = e0 then (if src e = v then (if dir then (1 : Int) else -1) else 0) else 0) +
          (if src e = v then trailFlow rest e else 0) := by
        intro e; dsimp only [trailFlow]; split_ifs <;> omega
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    have hsplit_dst :
        (∑ e : E, if dst e = v then trailFlow ((e0, dir) :: rest) e else 0) =
        (if dst e0 = v then (if dir then (1 : Int) else -1) else 0) +
        (∑ e : E, if dst e = v then trailFlow rest e else 0) := by
      have h1 : ∀ e : E,
          (if dst e = v then trailFlow ((e0, dir) :: rest) e else 0) =
          (if e = e0 then (if dst e = v then (if dir then (1 : Int) else -1) else 0) else 0) +
          (if dst e = v then trailFlow rest e else 0) := by
        intro e; dsimp only [trailFlow]; split_ifs <;> omega
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    have hstep :
        (if src e0 = v then (if dir then (1 : Int) else -1) else 0) -
        (if dst e0 = v then (if dir then (1 : Int) else -1) else 0) =
        (if eTail src dst (e0, dir) = v then (1 : Int) else 0) -
        (if eHead src dst (e0, dir) = v then (1 : Int) else 0) := by
      cases dir <;> simp only [eTail, eHead, Bool.true_eq_false, ↓reduceIte] <;> split_ifs <;> omega
    cases rest with
    | nil =>
      rw [hsplit_src, hsplit_dst]
      simp only [trailFlow, ite_self, Finset.sum_const_zero, add_zero,
        List.head_cons, List.getLast_singleton]
      exact hstep
    | cons q rest' =>
      have hne' : (q :: rest') ≠ [] := List.cons_ne_nil _ _
      rw [List.isChain_cons_cons] at hchain
      have ih' := ih hne' hchain.2
      rw [hsplit_src, hsplit_dst, List.head_cons, List.getLast_cons hne']
      rw [List.head_cons] at ih'
      rw [hchain.1] at hstep
      linarith

private lemma extend_trail {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (src dst : E → V) (S : Finset E)
    (hdeg : ∀ v : V,
      (S.filter (fun e => src e = v)).card + (S.filter (fun e => dst e = v)).card ≠ 1)
    (n : Nat) :
    ∀ (L : List (E × Bool)) (hLne : L ≠ []),
      S.card - L.length ≤ n →
      (∀ p ∈ L, p.1 ∈ S) →
      (L.map Prod.fst).Nodup →
      List.IsChain (fun a b => eHead src dst a = eTail src dst b) L →
      ∃ (C : List (E × Bool)) (hCne : C ≠ []),
        (∀ p ∈ C, p.1 ∈ S) ∧ (C.map Prod.fst).Nodup ∧
        List.IsChain (fun a b => eHead src dst a = eTail src dst b) C ∧
        eHead src dst (C.getLast hCne) = eTail src dst (C.head hCne) := by
  induction n with
  | zero =>
    intro L hLne hlen hsub hnd hchain
    let v_end := eHead src dst (L.getLast hLne)
    by_cases hhit : ∃ k : Fin L.length, eTail src dst L[k] = v_end
    · rcases hhit with ⟨k, hk⟩
      refine ⟨L.drop k.val, ?_, ?_, ?_, ?_, ?_⟩
      · intro hemp; have := congrArg List.length hemp; simp at this; omega
      · intro p hp; exact hsub p (List.mem_of_mem_drop hp)
      · rw [List.map_drop]; exact hnd.drop
      · exact hchain.drop k.val
      · rw [List.getLast_drop, List.head_drop]
        exact hk.symm
    · exfalso
      push Not at hhit
      have hcard_le : L.length ≤ S.card := by
        have h1 : (L.map Prod.fst).toFinset ⊆ S := by
          intro e he
          rw [List.mem_toFinset, List.mem_map] at he
          rcases he with ⟨p, hp, rfl⟩
          exact hsub p hp
        have h2 := Finset.card_le_card h1
        rw [List.toFinset_card_of_nodup hnd, List.length_map] at h2
        exact h2
      have hlast_mem : L.getLast hLne ∈ L := List.getLast_mem hLne
      have hlast_S : (L.getLast hLne).1 ∈ S := hsub _ hlast_mem
      have hlast_ne_tail : eTail src dst (L.getLast hLne) ≠ v_end := by
        have hk := hhit ⟨L.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hLne) Nat.one_pos⟩
        rw [List.getLast_eq_getElem hLne]
        exact hk
      have hlast_inc : (src (L.getLast hLne).1 = v_end ∧ dst (L.getLast hLne).1 ≠ v_end) ∨
          (dst (L.getLast hLne).1 = v_end ∧ src (L.getLast hLne).1 ≠ v_end) := by
        cases hdir : (L.getLast hLne).2
        · left
          refine ⟨by dsimp only [v_end, eHead]; simp [hdir], ?_⟩
          intro h; apply hlast_ne_tail; dsimp only [eTail]; simp [hdir, h]
        · right
          refine ⟨by dsimp only [v_end, eHead]; simp [hdir], ?_⟩
          intro h; apply hlast_ne_tail; dsimp only [eTail]; simp [hdir, h]
      have hpos : 1 ≤ (S.filter (fun e => src e = v_end)).card + (S.filter (fun e => dst e = v_end)).card := by
        rcases hlast_inc with ⟨hs, _⟩ | ⟨hd, _⟩
        · have : (L.getLast hLne).1 ∈ S.filter (fun e => src e = v_end) := Finset.mem_filter.mpr ⟨hlast_S, hs⟩
          have := Finset.card_pos.mpr ⟨_, this⟩; omega
        · have : (L.getLast hLne).1 ∈ S.filter (fun e => dst e = v_end) := Finset.mem_filter.mpr ⟨hlast_S, hd⟩
          have := Finset.card_pos.mpr ⟨_, this⟩; omega
      have hge2 : 2 ≤ (S.filter (fun e => src e = v_end)).card + (S.filter (fun e => dst e = v_end)).card := by
        have := hdeg v_end; omega
      have hex_other : ∃ e_new ∈ S, e_new ≠ (L.getLast hLne).1 ∧ (src e_new = v_end ∨ dst e_new = v_end) := by
        by_contra hno; push_neg at hno
        have hsub1 : S.filter (fun e => src e = v_end) ⊆
            if src (L.getLast hLne).1 = v_end then {(L.getLast hLne).1} else ∅ := by
          intro e he
          rw [Finset.mem_filter] at he
          have heq : e = (L.getLast hLne).1 := by
            by_contra hne; exact (hno e he.1 hne).1 he.2
          subst heq; simp [he.2]
        have hsub2 : S.filter (fun e => dst e = v_end) ⊆
            if dst (L.getLast hLne).1 = v_end then {(L.getLast hLne).1} else ∅ := by
          intro e he
          rw [Finset.mem_filter] at he
          have heq : e = (L.getLast hLne).1 := by
            by_contra hne; exact (hno e he.1 hne).2 he.2
          subst heq; simp [he.2]
        have hc1 := Finset.card_le_card hsub1
        have hc2 := Finset.card_le_card hsub2
        rcases hlast_inc with ⟨hs, hd⟩ | ⟨hd, hs⟩ <;> simp only [hs, hd, ↓reduceIte, Finset.card_singleton, Finset.card_empty] at hc1 hc2 <;> omega
      rcases hex_other with ⟨e_new, heS, hne_last, hinc⟩
      have hnot_in_L : e_new ∉ L.map Prod.fst := by
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨p, hp, rfl⟩
        rw [List.mem_iff_getElem] at hp
        rcases hp with ⟨j, hj, rfl⟩
        have htail_ne : eTail src dst L[j] ≠ v_end := hhit ⟨j, hj⟩
        have hhead_ne : eHead src dst L[j] ≠ v_end := by
          by_cases hjlast : j + 1 < L.length
          · have hrel : eHead src dst L[j] = eTail src dst L[j + 1] :=
              List.isChain_iff_getElem.mp hchain j hjlast
            rw [hrel]; exact hhit ⟨j + 1, hjlast⟩
          · have hj_eq : j = L.length - 1 := by omega
            have heq : L[j] = L.getLast hLne := by
              rw [List.getLast_eq_getElem hLne]; congr 1
            exact absurd (congrArg Prod.fst heq) hne_last
        cases hdir : L[j].2 <;> rcases hinc with hs | hd
        · exact hhead_ne (by dsimp only [eHead]; simp [hdir, hs])
        · exact htail_ne (by dsimp only [eTail]; simp [hdir, hd])
        · exact htail_ne (by dsimp only [eTail]; simp [hdir, hs])
        · exact hhead_ne (by dsimp only [eHead]; simp [hdir, hd])
      have hsub' : insert e_new (L.map Prod.fst).toFinset ⊆ S := by
        intro e he
        rw [Finset.mem_insert] at he
        rcases he with rfl | he
        · exact heS
        · rw [List.mem_toFinset, List.mem_map] at he
          rcases he with ⟨p, hp, rfl⟩; exact hsub p hp
      have hcard' := Finset.card_le_card hsub'
      rw [Finset.card_insert_of_notMem (by rwa [List.mem_toFinset]),
          List.toFinset_card_of_nodup hnd, List.length_map] at hcard'
      omega
  | succ n ih =>
    intro L hLne hlen hsub hnd hchain
    let v_end := eHead src dst (L.getLast hLne)
    by_cases hhit : ∃ k : Fin L.length, eTail src dst L[k] = v_end
    · rcases hhit with ⟨k, hk⟩
      refine ⟨L.drop k.val, ?_, ?_, ?_, ?_, ?_⟩
      · intro hemp; have := congrArg List.length hemp; simp at this; omega
      · intro p hp; exact hsub p (List.mem_of_mem_drop hp)
      · rw [List.map_drop]; exact hnd.drop
      · exact hchain.drop k.val
      · rw [List.getLast_drop, List.head_drop]
        exact hk.symm
    · push Not at hhit
      have hlast_mem : L.getLast hLne ∈ L := List.getLast_mem hLne
      have hlast_S : (L.getLast hLne).1 ∈ S := hsub _ hlast_mem
      have hlast_ne_tail : eTail src dst (L.getLast hLne) ≠ v_end := by
        have hk := hhit ⟨L.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hLne) Nat.one_pos⟩
        rw [List.getLast_eq_getElem hLne]
        exact hk
      have hlast_inc : (src (L.getLast hLne).1 = v_end ∧ dst (L.getLast hLne).1 ≠ v_end) ∨
          (dst (L.getLast hLne).1 = v_end ∧ src (L.getLast hLne).1 ≠ v_end) := by
        cases hdir : (L.getLast hLne).2
        · left
          refine ⟨by dsimp only [v_end, eHead]; simp [hdir], ?_⟩
          intro h; apply hlast_ne_tail; dsimp only [eTail]; simp [hdir, h]
        · right
          refine ⟨by dsimp only [v_end, eHead]; simp [hdir], ?_⟩
          intro h; apply hlast_ne_tail; dsimp only [eTail]; simp [hdir, h]
      have hpos : 1 ≤ (S.filter (fun e => src e = v_end)).card + (S.filter (fun e => dst e = v_end)).card := by
        rcases hlast_inc with ⟨hs, _⟩ | ⟨hd, _⟩
        · have : (L.getLast hLne).1 ∈ S.filter (fun e => src e = v_end) := Finset.mem_filter.mpr ⟨hlast_S, hs⟩
          have := Finset.card_pos.mpr ⟨_, this⟩; omega
        · have : (L.getLast hLne).1 ∈ S.filter (fun e => dst e = v_end) := Finset.mem_filter.mpr ⟨hlast_S, hd⟩
          have := Finset.card_pos.mpr ⟨_, this⟩; omega
      have hge2 : 2 ≤ (S.filter (fun e => src e = v_end)).card + (S.filter (fun e => dst e = v_end)).card := by
        have := hdeg v_end; omega
      have hex_other : ∃ e_new ∈ S, e_new ≠ (L.getLast hLne).1 ∧ (src e_new = v_end ∨ dst e_new = v_end) := by
        by_contra hno; push_neg at hno
        have hsub1 : S.filter (fun e => src e = v_end) ⊆
            if src (L.getLast hLne).1 = v_end then {(L.getLast hLne).1} else ∅ := by
          intro e he
          rw [Finset.mem_filter] at he
          have heq : e = (L.getLast hLne).1 := by
            by_contra hne; exact (hno e he.1 hne).1 he.2
          subst heq; simp [he.2]
        have hsub2 : S.filter (fun e => dst e = v_end) ⊆
            if dst (L.getLast hLne).1 = v_end then {(L.getLast hLne).1} else ∅ := by
          intro e he
          rw [Finset.mem_filter] at he
          have heq : e = (L.getLast hLne).1 := by
            by_contra hne; exact (hno e he.1 hne).2 he.2
          subst heq; simp [he.2]
        have hc1 := Finset.card_le_card hsub1
        have hc2 := Finset.card_le_card hsub2
        rcases hlast_inc with ⟨hs, hd⟩ | ⟨hd, hs⟩ <;> simp only [hs, hd, ↓reduceIte, Finset.card_singleton, Finset.card_empty] at hc1 hc2 <;> omega
      rcases hex_other with ⟨e_new, heS, hne_last, hinc⟩
      have hnot_in_L : e_new ∉ L.map Prod.fst := by
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨p, hp, rfl⟩
        rw [List.mem_iff_getElem] at hp
        rcases hp with ⟨j, hj, rfl⟩
        have htail_ne : eTail src dst L[j] ≠ v_end := hhit ⟨j, hj⟩
        have hhead_ne : eHead src dst L[j] ≠ v_end := by
          by_cases hjlast : j + 1 < L.length
          · have hrel : eHead src dst L[j] = eTail src dst L[j + 1] :=
              List.isChain_iff_getElem.mp hchain j hjlast
            rw [hrel]; exact hhit ⟨j + 1, hjlast⟩
          · have hj_eq : j = L.length - 1 := by omega
            have heq : L[j] = L.getLast hLne := by
              rw [List.getLast_eq_getElem hLne]; congr 1
            exact absurd (congrArg Prod.fst heq) hne_last
        cases hdir : L[j].2 <;> rcases hinc with hs | hd
        · exact hhead_ne (by dsimp only [eHead]; simp [hdir, hs])
        · exact htail_ne (by dsimp only [eTail]; simp [hdir, hd])
        · exact htail_ne (by dsimp only [eTail]; simp [hdir, hs])
        · exact hhead_ne (by dsimp only [eHead]; simp [hdir, hd])
      let dir_new : Bool := decide (src e_new = v_end)
      have htail_new : eTail src dst (e_new, dir_new) = v_end := by
        by_cases hs : src e_new = v_end
        · simp [eTail, dir_new, hs]
        · have hd : dst e_new = v_end := hinc.resolve_left hs
          simp [eTail, dir_new, hs, hd]
      let L' := L ++ [(e_new, dir_new)]
      have hL'ne : L' ≠ [] := by simp [L']
      have hL'sub : ∀ p ∈ L', p.1 ∈ S := by
        intro p hp
        simp only [L', List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact hsub p hp
        · exact heS
      have hL'nd : (L'.map Prod.fst).Nodup := by
        simp only [L', List.map_append, List.map_singleton]
        exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton e_new, by
          intro a ha b hb; simp only [List.mem_singleton] at hb; subst hb; intro heq; subst heq; exact hnot_in_L ha⟩
      have hL'chain : List.IsChain (fun a b => eHead src dst a = eTail src dst b) L' := by
        rw [List.isChain_append]
        refine ⟨hchain, List.isChain_singleton _, ?_⟩
        intro x hx y hy
        simp only [List.getLast?_eq_some_getLast hLne, Option.mem_def, Option.some.injEq] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hx; subst hy
        exact htail_new.symm
      exact ih L' hL'ne (by simp [L']; omega) hL'sub hL'nd hL'chain

private lemma circ_cycle_exists {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (src dst : E → V) (S : Finset E) (hSne : S.Nonempty)
    (hdeg : ∀ v : V,
      (S.filter (fun e => src e = v)).card + (S.filter (fun e => dst e = v)).card ≠ 1) :
    ∃ δ : E → Int, isCirc src dst δ ∧ (∀ e, e ∉ S → δ e = 0) ∧
      (∀ e, δ e = -1 ∨ δ e = 0 ∨ δ e = 1) ∧ ∃ e ∈ S, δ e ≠ 0 := by
  rcases hSne with ⟨e0, he0⟩
  have h1 := extend_trail src dst S hdeg S.card [(e0, true)] (List.cons_ne_nil _ _)
    (by simp) (by intro p hp; simp at hp; subst hp; exact he0)
    (by simp) (List.isChain_singleton _)
  rcases h1 with ⟨C, hCne, hCsub, hCnd, hCchain, hCclosed⟩
  refine ⟨trailFlow C, ?_, ?_, ?_, ?_⟩
  · intro v
    have hdiv := trailFlow_div src dst C hCne hCchain v
    rw [hCclosed] at hdiv
    omega
  · intro e he
    apply trailFlow_zero_of_not_mem
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨p, hp, rfl⟩
    exact he (hCsub p hp)
  · exact trailFlow_val C hCnd
  · cases C with
    | nil => exact absurd rfl hCne
    | cons p rest =>
      rcases p with ⟨e1, dir1⟩
      exact ⟨e1, hCsub (e1, dir1) List.mem_cons_self, trailFlow_head_ne_zero e1 dir1 rest hCnd⟩

private lemma circ_split_aux {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (src dst : E → V) (l u : E → Int) (d : Nat) (hd : 0 < d) :
    ∀ (m : Nat) (c : E → Int),
      (Finset.univ.filter (fun e => c e % (d : Int) ≠ 0)).card ≤ m →
      isCirc src dst c →
      (∀ e, (d : Int) * l e ≤ c e ∧ c e ≤ (d : Int) * u e) →
      ∃ g : E → Int, isCirc src dst g ∧ ∀ e, l e ≤ g e ∧ g e ≤ u e := by
  intro m
  induction m with
  | zero =>
    intro c hcard hc hlu
    have hall : ∀ e : E, c e % (d : Int) = 0 := by
      intro e
      by_contra hne
      have : e ∈ Finset.univ.filter (fun e => c e % (d : Int) ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, hne⟩
      have := Finset.card_pos.mpr ⟨e, this⟩
      omega
    refine ⟨fun e => c e / (d : Int), ?_, ?_⟩
    · intro v
      have hcv := hc v
      have hscale : ∀ (P : E → Prop) [DecidablePred P],
          (d : Int) * (∑ e : E, if P e then c e / (d : Int) else 0) =
          (∑ e : E, if P e then c e else 0) := by
        intro P _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        split_ifs
        · have h1 := Int.mul_ediv_add_emod (c e) (d : Int)
          rw [hall e, add_zero] at h1; exact h1
        · ring
      have hs := hscale (fun e => src e = v)
      have ht := hscale (fun e => dst e = v)
      have hdpos : (0 : Int) < (d : Int) := by omega
      nlinarith
    · intro e
      have h1 := Int.mul_ediv_add_emod (c e) (d : Int)
      rw [hall e, add_zero] at h1
      have h2 := hlu e
      have hdpos : (0 : Int) < (d : Int) := by omega
      constructor <;> nlinarith
  | succ m ih =>
    intro c hcard hc hlu
    let S := Finset.univ.filter (fun e : E => c e % (d : Int) ≠ 0)
    by_cases hSne : S.Nonempty
    · have hdeg : ∀ v : V,
          (S.filter (fun e => src e = v)).card + (S.filter (fun e => dst e = v)).card ≠ 1 := by
        intro v h1
        have hcv := hc v
        have hmod0 : ((∑ e : E, if src e = v then c e else 0) -
            (∑ e : E, if dst e = v then c e else 0)) % (d : Int) = 0 := by
          rw [hcv, sub_self, Int.zero_emod]
        have hsum_mod : ∀ (P : E → Prop) [DecidablePred P],
            (∑ e : E, if P e then c e else 0) % (d : Int) =
            (∑ e ∈ S.filter P, c e) % (d : Int) := by
          intro P _
          have hsub : (∑ e : E, if P e then c e else 0) - (∑ e ∈ S.filter P, c e) =
              ∑ e ∈ Finset.univ.filter (fun e => P e ∧ e ∉ S), c e := by
            rw [← Finset.sum_filter]
            have hdisj : Disjoint (S.filter P) (Finset.univ.filter (fun e => P e ∧ e ∉ S)) := by
              rw [Finset.disjoint_left]
              intro e he1 he2
              rw [Finset.mem_filter] at he1 he2
              exact he2.2.2 he1.1
            have hunion : Finset.univ.filter P =
                (S.filter P) ∪ (Finset.univ.filter (fun e => P e ∧ e ∉ S)) := by
              ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
              tauto
            rw [hunion, Finset.sum_union hdisj]; omega
          have hdvd : ((d : Int) : Int) ∣ ∑ e ∈ Finset.univ.filter (fun e => P e ∧ e ∉ S), c e := by
            refine Finset.dvd_sum (fun e he => ?_)
            rw [Finset.mem_filter] at he
            have h0 : c e % (d : Int) = 0 := by
              by_contra hne; exact he.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hne⟩)
            exact Int.dvd_of_emod_eq_zero h0
          rcases hdvd with ⟨q, hq⟩
          have heq : (∑ e : E, if P e then c e else 0) = (∑ e ∈ S.filter P, c e) + (d : Int) * q := by linarith
          rw [heq, Int.add_mul_emod_self_left]
        have hdiff_mod :
            ((∑ e ∈ S.filter (fun e => src e = v), c e) -
             (∑ e ∈ S.filter (fun e => dst e = v), c e)) % (d : Int) = 0 := by
          have hs := hsum_mod (fun e => src e = v)
          have ht := hsum_mod (fun e => dst e = v)
          have h1' := Int.sub_emod (∑ e : E, if src e = v then c e else 0) (∑ e : E, if dst e = v then c e else 0) (d : Int)
          have h2' := Int.sub_emod (∑ e ∈ S.filter (fun e => src e = v), c e) (∑ e ∈ S.filter (fun e => dst e = v), c e) (d : Int)
          rw [hs, ht] at h1'
          rw [← h1', hmod0] at h2'
          exact h2'
        have hcase : ((S.filter (fun e => src e = v)).card = 1 ∧ (S.filter (fun e => dst e = v)).card = 0) ∨
            ((S.filter (fun e => src e = v)).card = 0 ∧ (S.filter (fun e => dst e = v)).card = 1) := by omega
        rcases hcase with ⟨hc1, hc0⟩ | ⟨hc0, hc1⟩
        · rw [Finset.card_eq_one] at hc1
          rw [Finset.card_eq_zero] at hc0
          rcases hc1 with ⟨e1, he1⟩
          rw [he1, hc0, Finset.sum_singleton, Finset.sum_empty, sub_zero] at hdiff_mod
          have he1S : e1 ∈ S := (Finset.mem_filter.mp (he1 ▸ Finset.mem_singleton_self e1)).1
          exact (Finset.mem_filter.mp he1S).2 hdiff_mod
        · rw [Finset.card_eq_one] at hc1
          rw [Finset.card_eq_zero] at hc0
          rcases hc1 with ⟨e1, he1⟩
          rw [hc0, he1, Finset.sum_empty, Finset.sum_singleton, zero_sub] at hdiff_mod
          have h0 : c e1 % (d : Int) = 0 := by
            have hdvd : (d : Int) ∣ -c e1 := Int.dvd_of_emod_eq_zero hdiff_mod
            exact Int.emod_eq_zero_of_dvd (dvd_neg.mp hdvd)
          have he1S : e1 ∈ S := (Finset.mem_filter.mp (he1 ▸ Finset.mem_singleton_self e1)).1
          exact (Finset.mem_filter.mp he1S).2 h0
      rcases circ_cycle_exists src dst S hSne hdeg with ⟨δ, hδcirc, hδsupp, hδval, e_act, he_actS, hδ_act⟩
      let A := S.filter (fun e => δ e ≠ 0)
      have hAne : A.Nonempty := ⟨e_act, Finset.mem_filter.mpr ⟨he_actS, hδ_act⟩⟩
      let dist : E → Int := fun e => if δ e = 1 then (d : Int) - c e % (d : Int) else c e % (d : Int)
      rcases Finset.exists_min_image A dist hAne with ⟨e_star, he_starA, he_star_min⟩
      let t := dist e_star
      have hdist_pos : ∀ e ∈ A, 1 ≤ dist e ∧ dist e < (d : Int) := by
        intro e he
        have heS : e ∈ S := (Finset.mem_filter.mp he).1
        have hmod_ne : c e % (d : Int) ≠ 0 := (Finset.mem_filter.mp heS).2
        have hmod_nonneg : 0 ≤ c e % (d : Int) := Int.emod_nonneg (c e) (by omega)
        have hmod_lt : c e % (d : Int) < (d : Int) := Int.emod_lt_of_pos (c e) (by omega)
        dsimp only [dist]; split_ifs <;> omega
      have ht_pos : 1 ≤ t := (hdist_pos e_star he_starA).1
      let c' : E → Int := fun e => c e + t * δ e
      have hc' : isCirc src dst c' := by
        intro v
        have h1 := hc v
        have h2 := hδcirc v
        have hrew : ∀ (P : E → Prop) [DecidablePred P],
            (∑ e : E, if P e then c' e else 0) =
            (∑ e : E, if P e then c e else 0) + t * (∑ e : E, if P e then δ e else 0) := by
          intro P _
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun e _ => ?_)
          dsimp only [c']; split_ifs <;> ring
        rw [hrew (fun e => src e = v), hrew (fun e => dst e = v), h1, h2]
      have hlu' : ∀ e, (d : Int) * l e ≤ c' e ∧ c' e ≤ (d : Int) * u e := by
        intro e
        by_cases heA : e ∈ A
        · have ht_le : t ≤ dist e := he_star_min e heA
          have heS : e ∈ S := (Finset.mem_filter.mp heA).1
          have hδne : δ e ≠ 0 := (Finset.mem_filter.mp heA).2
          have hmod_ne : c e % (d : Int) ≠ 0 := (Finset.mem_filter.mp heS).2
          have hmod_nn : 0 ≤ c e % (d : Int) := Int.emod_nonneg (c e) (by omega)
          have hmod_lt : c e % (d : Int) < (d : Int) := Int.emod_lt_of_pos (c e) (by omega)
          have hdiv := Int.mul_ediv_add_emod (c e) (d : Int)
          have hbounds := hlu e
          have hdpos : (0 : Int) < (d : Int) := by omega
          have hq_lo : l e ≤ c e / (d : Int) := by
            by_contra hlt; push Not at hlt
            have : (d : Int) * (c e / (d : Int) + 1) ≤ (d : Int) * l e := by nlinarith
            linarith
          have hmod_pos : 1 ≤ c e % (d : Int) := by omega
          have hq_hi : c e / (d : Int) + 1 ≤ u e := by
            by_contra hlt; push Not at hlt
            have : (d : Int) * u e ≤ (d : Int) * (c e / (d : Int)) := by nlinarith
            linarith
          rcases hδval e with hneg | hzero | hpos
          · dsimp only [c', dist] at ht_le ⊢
            rw [hneg] at ht_le ⊢
            simp only [show (-1 : Int) ≠ 1 by decide, ↓reduceIte] at ht_le
            constructor <;> nlinarith
          · exact absurd hzero hδne
          · dsimp only [c', dist] at ht_le ⊢
            rw [hpos] at ht_le ⊢
            simp only [↓reduceIte] at ht_le
            constructor <;> nlinarith
        · have hδ0 : δ e = 0 := by
            by_cases heS : e ∈ S
            · by_contra hne; exact heA (Finset.mem_filter.mpr ⟨heS, hne⟩)
            · exact hδsupp e heS
          dsimp only [c']; rw [hδ0, mul_zero, add_zero]; exact hlu e
      have he_star_div : c' e_star % (d : Int) = 0 := by
        have hδne : δ e_star ≠ 0 := (Finset.mem_filter.mp he_starA).2
        have hdiv := Int.mul_ediv_add_emod (c e_star) (d : Int)
        rcases hδval e_star with hneg | hzero | hpos
        · dsimp only [c', t, dist]
          rw [hneg]; simp only [show (-1 : Int) ≠ 1 by decide, ↓reduceIte]
          have : c e_star + c e_star % (d : Int) * -1 = (d : Int) * (c e_star / (d : Int)) := by linarith
          rw [this, Int.mul_emod_right]
        · exact absurd hzero hδne
        · dsimp only [c', t, dist]
          rw [hpos]; simp only [↓reduceIte]
          have : c e_star + ((d : Int) - c e_star % (d : Int)) * 1 = (d : Int) * (c e_star / (d : Int) + 1) := by linarith
          rw [this, Int.mul_emod_right]
      have hsub_S' : Finset.univ.filter (fun e : E => c' e % (d : Int) ≠ 0) ⊆ S.erase e_star := by
        intro e he
        rw [Finset.mem_filter] at he
        rw [Finset.mem_erase]
        refine ⟨?_, ?_⟩
        · intro heq; subst heq; exact he.2 he_star_div
        · by_contra hnotS
          have hδ0 : δ e = 0 := hδsupp e hnotS
          have hc'e : c' e = c e := by dsimp only [c']; rw [hδ0, mul_zero, add_zero]
          rw [hc'e] at he
          exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he.2⟩)
      have hcard' : (Finset.univ.filter (fun e : E => c' e % (d : Int) ≠ 0)).card ≤ m := by
        have h1 := Finset.card_le_card hsub_S'
        have h2 : e_star ∈ S := (Finset.mem_filter.mp he_starA).1
        rw [Finset.card_erase_of_mem h2] at h1
        have hposS : 0 < S.card := Finset.card_pos.mpr hSne
        have hScard : S.card ≤ m + 1 := hcard
        omega
      exact ih c' hcard' hc' hlu'
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      have hcard0 : (Finset.univ.filter (fun e : E => c e % (d : Int) ≠ 0)).card = 0 := by
        change S.card = 0; rw [hSne, Finset.card_empty]
      exact ih c (by omega) hc hlu

private lemma circ_split {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (src dst : E → V) (c l u : E → Int) (d : Nat) (hd : 0 < d)
    (hc : isCirc src dst c)
    (hlu : ∀ e, (d : Int) * l e ≤ c e ∧ c e ≤ (d : Int) * u e) :
    ∃ g : E → Int, isCirc src dst g ∧ ∀ e, l e ≤ g e ∧ g e ≤ u e :=
  circ_split_aux src dst l u d hd _ c le_rfl hc hlu

-- =========================================================================
-- SECTION 2: Scale-1 Grid Forms & Dual Circulation Correspondence
-- =========================================================================

private def bBot (word : Nat → Bool) (x : Nat) : Int :=
  if word x then 1 else 0

private def bRight (d : Nat) (word : Nat → Bool) (y : Nat) : Int :=
  if word (d + y) then 1 else 0

private def bTop (d : Nat) (word : Nat → Bool) (x : Nat) : Int :=
  if word (2 * d + (d - 1 - x)) then 0 else 1

private def bLeft (d : Nat) (word : Nat → Bool) (y : Nat) : Int :=
  if word (3 * d + (d - 1 - y)) then 0 else 1

private def ValidForm (s b l : Nat) (word : Nat → Bool)
    (m : Nat) (circ : Fin s × Fin s → Int) : Prop :=
  let p := b + l
  let d := s * p + b
  ∃ BE BN : Nat → Nat → Int,
    (∀ x < d, ∀ y ≤ d, (x % p < b ∨ y % p ≤ b) → 0 ≤ BE x y ∧ BE x y ≤ (m : Int)) ∧
    (∀ x ≤ d, ∀ y < d, (y % p < b ∨ x % p ≤ b) → 0 ≤ BN x y ∧ BN x y ≤ (m : Int)) ∧
    (∀ x < d, BE x 0 = (m : Int) * bBot word x ∧ BE x d = (m : Int) * bTop d word x) ∧
    (∀ y < d, BN d y = (m : Int) * bRight d word y ∧ BN 0 y = (m : Int) * bLeft d word y) ∧
    (∀ x < d, ∀ y < d, (x % p < b ∨ y % p < b) →
      BE x y + BN (x + 1) y - BE x (y + 1) - BN x y = 0) ∧
    (∀ q : Fin s × Fin s,
      let x := q.1.val * p + b
      let y := q.2.val * p + b
      (∑ i ∈ Finset.range l,
        (BE (x + i) y + BN (x + l) (y + i) - BE (x + i) (y + l) - BN x (y + i))) = circ q)

private lemma validForm_add {s b l : Nat} {word : Nat → Bool}
    {m1 m2 : Nat} {c1 c2 : Fin s × Fin s → Int}
    (h1 : ValidForm s b l word m1 c1) (h2 : ValidForm s b l word m2 c2) :
    ValidForm s b l word (m1 + m2) (fun q => c1 q + c2 q) := by
  rcases h1 with ⟨BE1, BN1, hE1, hN1, hbt1, hrl1, hcurl1, hcirc1⟩
  rcases h2 with ⟨BE2, BN2, hE2, hN2, hbt2, hrl2, hcurl2, hcirc2⟩
  refine ⟨fun x y => BE1 x y + BE2 x y, fun x y => BN1 x y + BN2 x y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hm; have := hE1 x hx y hy hm; have := hE2 x hx y hy hm; push_cast; constructor <;> linarith
  · intro x hx y hy hm; have := hN1 x hx y hy hm; have := hN2 x hx y hy hm; push_cast; constructor <;> linarith
  · intro x hx; have := hbt1 x hx; have := hbt2 x hx; push_cast; constructor <;> linarith
  · intro y hy; have := hrl1 y hy; have := hrl2 y hy; push_cast; constructor <;> linarith
  · intro x hx y hy hs; have := hcurl1 x hx y hy hs; have := hcurl2 x hx y hy hs; linarith
  · intro q
    have hq1 := hcirc1 q; have hq2 := hcirc2 q
    dsimp only at hq1 hq2 ⊢
    rw [← hq1, ← hq2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => by ring)

private lemma validForm_mul {s b l : Nat} {word : Nat → Bool}
    (r m : Nat) {circ : Fin s × Fin s → Int}
    (h : ValidForm s b l word m circ) :
    ValidForm s b l word (r * m) (fun q => (r : Int) * circ q) := by
  rcases h with ⟨BE, BN, hE, hN, hbt, hrl, hcurl, hcirc⟩
  refine ⟨fun x y => (r : Int) * BE x y, fun x y => (r : Int) * BN x y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hm; have := hE x hx y hy hm; push_cast; constructor <;> nlinarith
  · intro x hx y hy hm; have := hN x hx y hy hm; push_cast; constructor <;> nlinarith
  · intro x hx; have := hbt x hx; push_cast; constructor <;> nlinarith
  · intro y hy; have := hrl y hy; push_cast; constructor <;> nlinarith
  · intro x hx y hy hs
    have h0 := hcurl x hx y hy hs
    calc (r : Int) * BE x y + (r : Int) * BN (x + 1) y - (r : Int) * BE x (y + 1) - (r : Int) * BN x y
        = (r : Int) * (BE x y + BN (x + 1) y - BE x (y + 1) - BN x y) := by ring
      _ = 0 := by rw [h0, mul_zero]
  · intro q
    have hq := hcirc q; dsimp only at hq ⊢
    rw [← hq, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by ring)

-- Dual graph of the scale-1 perforated grid M_1:
-- Vertices V := Option (Fin d × Fin d):
--   none = exterior face
--   some (x, y) for solid (x, y)
--   some (q1*p + b, q2*p + b) for hole (q1, q2)
-- Edges E := (Fin d × Fin (d + 1)) ⊕ (Fin (d + 1) × Fin d) ⊕ (Fin s × Fin s)

private def faceOf (s b l : Nat) (x y : Nat) : Option (Nat × Nat) :=
  let p := b + l
  let d := s * p + b
  if x < d ∧ y < d then
    if x % p < b ∨ y % p < b then some (x, y)
    else some ((x / p) * p + b, (y / p) * p + b)
  else none

private def dualSrc (s b l : Nat) :
    (Fin (s * (b + l) + b) × Fin (s * (b + l) + b + 1)) ⊕
    (Fin (s * (b + l) + b + 1) × Fin (s * (b + l) + b)) ⊕
    (Fin s × Fin s) → Option (Nat × Nat)
  | Sum.inl (x, y) =>
    let p := b + l
    if x.val % p < b ∨ y.val % p ≤ b then faceOf s b l x.val y.val else none
  | Sum.inr (Sum.inl (x, y)) =>
    let p := b + l
    if y.val % p < b ∨ x.val % p ≤ b then
      if 0 < x.val then faceOf s b l (x.val - 1) y.val else none
    else none
  | Sum.inr (Sum.inr _) => none

private def dualDst (s b l : Nat) :
    (Fin (s * (b + l) + b) × Fin (s * (b + l) + b + 1)) ⊕
    (Fin (s * (b + l) + b + 1) × Fin (s * (b + l) + b)) ⊕
    (Fin s × Fin s) → Option (Nat × Nat)
  | Sum.inl (x, y) =>
    let p := b + l
    if x.val % p < b ∨ y.val % p ≤ b then
      if 0 < y.val then faceOf s b l x.val (y.val - 1) else none
    else none
  | Sum.inr (Sum.inl (x, y)) =>
    let p := b + l
    if y.val % p < b ∨ x.val % p ≤ b then faceOf s b l x.val y.val else none
  | Sum.inr (Sum.inr q) =>
    let p := b + l
    some (q.1.val * p + b, q.2.val * p + b)

private lemma isCirc_of_ne_none {E : Type*} [Fintype E]
    (src dst : E → Option (Nat × Nat)) (c : E → Int)
    (h : ∀ v : Option (Nat × Nat), v ≠ none →
      (∑ e : E, if src e = v then c e else 0) = (∑ e : E, if dst e = v then c e else 0)) :
    isCirc src dst c := by
  intro v
  by_cases hv : v = none
  · subst hv
    let U : Finset (Option (Nat × Nat)) :=
      insert none (Finset.univ.image src ∪ Finset.univ.image dst)
    have hnone_mem : none ∈ U := Finset.mem_insert_self _ _
    have hsrc_sum : (∑ u ∈ U, ∑ e : E, if src e = u then c e else 0) = ∑ e : E, c e := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      have hmem : src e ∈ U := Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem src (Finset.mem_univ e)))
      rw [Finset.sum_ite_eq, if_pos hmem]
    have hdst_sum : (∑ u ∈ U, ∑ e : E, if dst e = u then c e else 0) = ∑ e : E, c e := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      have hmem : dst e ∈ U := Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem dst (Finset.mem_univ e)))
      rw [Finset.sum_ite_eq, if_pos hmem]
    have htot : (∑ u ∈ U, ((∑ e : E, if src e = u then c e else 0) -
        (∑ e : E, if dst e = u then c e else 0))) = 0 := by
      rw [Finset.sum_sub_distrib, hsrc_sum, hdst_sum, sub_self]
    rw [← Finset.add_sum_erase _ _ hnone_mem] at htot
    have hrest : (∑ u ∈ U.erase none, ((∑ e : E, if src e = u then c e else 0) -
        (∑ e : E, if dst e = u then c e else 0))) = 0 := by
      refine Finset.sum_eq_zero (fun u hu => ?_)
      have hne : u ≠ none := (Finset.mem_erase.mp hu).1
      rw [h u hne, sub_self]
    omega
  · exact h v hv

private lemma hole_le_d {s b l : Nat} (q : Fin s) (i : Nat) (hi : i ≤ l) :
    q.val * (b + l) + b + i ≤ s * (b + l) + b := by
  have h1 : (q.val + 1) * (b + l) ≤ s * (b + l) := Nat.mul_le_mul_right (b + l) q.isLt
  have h2 : (q.val + 1) * (b + l) = q.val * (b + l) + (b + l) := by ring
  omega

private lemma hole_lt_d {s b l : Nat} (hb : 0 < b) (q : Fin s) (i : Nat) (hi : i ≤ l) :
    q.val * (b + l) + b + i < s * (b + l) + b := by
  have h1 : (q.val + 1) * (b + l) ≤ s * (b + l) := Nat.mul_le_mul_right (b + l) q.isLt
  have h2 : (q.val + 1) * (b + l) = q.val * (b + l) + (b + l) := by ring
  omega

private lemma faceOf_eq_solid_iff {s b l x y a c : Nat} (hb : 0 < b) (hl : 0 < l)
    (hx : x < s * (b + l) + b) (hy : y < s * (b + l) + b)
    (hs : x % (b + l) < b ∨ y % (b + l) < b) :
    faceOf s b l a c = some (x, y) ↔ a = x ∧ c = y := by
  dsimp only [faceOf]
  constructor
  · intro h
    split_ifs at h with h1 h2
    · injection h with hpair
      exact Prod.mk.inj hpair
    · injection h with hpair
      rcases Prod.mk.inj hpair with ⟨hx_eq, hy_eq⟩
      have hxp : ((a / (b + l)) * (b + l) + b) % (b + l) = b := by
        rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
      have hyp : ((c / (b + l)) * (b + l) + b) % (b + l) = b := by
        rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
      rw [← hx_eq, ← hy_eq] at hs
      omega
  · rintro ⟨rfl, rfl⟩
    simp [hx, hy, hs]

private lemma faceOf_eq_hole_iff {s b l a c : Nat} (hb : 0 < b) (hl : 0 < l)
    (q : Fin s × Fin s) :
    faceOf s b l a c = some (q.1.val * (b + l) + b, q.2.val * (b + l) + b) ↔
    q.1.val * (b + l) + b ≤ a ∧ a < (q.1.val + 1) * (b + l) ∧
    q.2.val * (b + l) + b ≤ c ∧ c < (q.2.val + 1) * (b + l) := by
  dsimp only [faceOf]
  set p := b + l
  have hp : 0 < p := by omega
  have hxp : (q.1.val * p + b) % p = b := by
    rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
  have hyp : (q.2.val * p + b) % p = b := by
    rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro h
    split_ifs at h with h1 h2
    · injection h with hpair
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      omega
    · injection h with hpair
      rcases Prod.mk.inj hpair with ⟨ha_eq, hc_eq⟩
      have ha_div : a / p = q.1.val := by
        have h' : (a / p) * p = q.1.val * p := by omega
        exact Nat.eq_of_mul_eq_mul_right hp h'
      have hc_div : c / p = q.2.val := by
        have h' : (c / p) * p = q.2.val * p := by omega
        exact Nat.eq_of_mul_eq_mul_right hp h'
      have ha_mod := Nat.div_add_mod a p
      have hc_mod := Nat.div_add_mod c p
      have ha_lt := Nat.mod_lt a hp
      have hc_lt := Nat.mod_lt c hp
      push Not at h2
      have hmul1 : (q.1.val + 1) * p = q.1.val * p + p := by ring
      have hmul2 : (q.2.val + 1) * p = q.2.val * p + p := by ring
      have hcomm1 : p * (a / p) = (a / p) * p := Nat.mul_comm _ _
      have hcomm2 : p * (c / p) = (c / p) * p := Nat.mul_comm _ _
      omega
  · rintro ⟨ha1, ha2, hc1, hc2⟩
    have ha_d : a < s * p + b := by
      have : (q.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q.1.isLt
      omega
    have hc_d : c < s * p + b := by
      have : (q.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p q.2.isLt
      omega
    have ha_div : a / p = q.1.val := by
      have h1 : q.1.val * p ≤ a := by omega
      have h2 : a < (q.1.val + 1) * p := ha2
      have hdiv := Nat.div_add_mod a p
      have hlt := Nat.mod_lt a hp
      have hmul1 : (q.1.val + 1) * p = q.1.val * p + p := by ring
      have hcomm : p * (a / p) = (a / p) * p := Nat.mul_comm _ _
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
      · have : (a / p + 1) * p ≤ q.1.val * p := Nat.mul_le_mul_right p hlt'
        have : (a / p + 1) * p = (a / p) * p + p := by ring
        omega
      · have : (q.1.val + 1) * p ≤ (a / p) * p := Nat.mul_le_mul_right p hgt'
        omega
    have hc_div : c / p = q.2.val := by
      have h1 : q.2.val * p ≤ c := by omega
      have h2 : c < (q.2.val + 1) * p := hc2
      have hdiv := Nat.div_add_mod c p
      have hlt := Nat.mod_lt c hp
      have hmul1 : (q.2.val + 1) * p = q.2.val * p + p := by ring
      have hcomm : p * (c / p) = (c / p) * p := Nat.mul_comm _ _
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
      · have : (c / p + 1) * p ≤ q.2.val * p := Nat.mul_le_mul_right p hlt'
        have : (c / p + 1) * p = (c / p) * p + p := by ring
        omega
      · have : (q.2.val + 1) * p ≤ (c / p) * p := Nat.mul_le_mul_right p hgt'
        omega
    have ha_mod : b ≤ a % p := by
      have hdiv := Nat.div_add_mod a p
      have hcomm : p * (a / p) = (a / p) * p := Nat.mul_comm _ _
      rw [ha_div] at hdiv hcomm; omega
    have hc_mod : b ≤ c % p := by
      have hdiv := Nat.div_add_mod c p
      have hcomm : p * (c / p) = (c / p) * p := Nat.mul_comm _ _
      rw [hc_div] at hdiv hcomm; omega
    have hnot : ¬ (a % p < b ∨ c % p < b) := by omega
    rw [if_pos ⟨ha_d, hc_d⟩, if_neg hnot, ha_div, hc_div]

private lemma dual_div_solid {s b l : Nat} (hb : 0 < b) (hl : 0 < l)
    (c : (Fin (s * (b + l) + b) × Fin (s * (b + l) + b + 1)) ⊕
         (Fin (s * (b + l) + b + 1) × Fin (s * (b + l) + b)) ⊕
         (Fin s × Fin s) → Int)
    (x y : Nat) (hx : x < s * (b + l) + b) (hy : y < s * (b + l) + b)
    (hs : x % (b + l) < b ∨ y % (b + l) < b) :
    (∑ e, if dualSrc s b l e = some (x, y) then c e else 0) =
      c (Sum.inl (⟨x, hx⟩, ⟨y, by omega⟩)) +
      c (Sum.inr (Sum.inl (⟨x + 1, by omega⟩, ⟨y, hy⟩))) ∧
    (∑ e, if dualDst s b l e = some (x, y) then c e else 0) =
      c (Sum.inl (⟨x, hx⟩, ⟨y + 1, by omega⟩)) +
      c (Sum.inr (Sum.inl (⟨x, by omega⟩, ⟨y, hy⟩))) := by
  have hisH_xy : x % (b + l) < b ∨ y % (b + l) ≤ b := by omega
  have hisH_xy1 : x % (b + l) < b ∨ (y + 1) % (b + l) ≤ b := by
    rcases hs with h1 | h2
    · exact Or.inl h1
    · right
      have hdiv := Nat.div_add_mod y (b + l)
      have : (y + 1) % (b + l) = y % (b + l) + 1 := by
        rw [show y + 1 = (b + l) * (y / (b + l)) + (y % (b + l) + 1) by omega,
            Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
  have hisV_xy : y % (b + l) < b ∨ x % (b + l) ≤ b := by omega
  have hisV_x1y : y % (b + l) < b ∨ (x + 1) % (b + l) ≤ b := by
    rcases hs with h1 | h2
    · right
      have hdiv := Nat.div_add_mod x (b + l)
      have : (x + 1) % (b + l) = x % (b + l) + 1 := by
        rw [show x + 1 = (b + l) * (x / (b + l)) + (x % (b + l) + 1) by omega,
            Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    · exact Or.inl h2
  constructor
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : (∑ e : Fin (s * (b + l) + b) × Fin (s * (b + l) + b + 1),
        if dualSrc s b l (Sum.inl e) = some (x, y) then c (Sum.inl e) else 0) =
        c (Sum.inl (⟨x, hx⟩, ⟨y, by omega⟩)) := by
      have hiff : ∀ e : Fin (s * (b + l) + b) × Fin (s * (b + l) + b + 1),
          (dualSrc s b l (Sum.inl e) = some (x, y)) ↔ e = (⟨x, hx⟩, ⟨y, by omega⟩) := by
        intro ⟨a, g⟩
        dsimp only [dualSrc]
        constructor
        · intro h
          split_ifs at h with hm
          rw [faceOf_eq_solid_iff hb hl hx hy hs] at h
          exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
        · intro h
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          rw [if_pos hisH_xy, faceOf_eq_solid_iff hb hl hx hy hs]
          exact ⟨rfl, rfl⟩
      simp_rw [hiff, Finset.sum_ite_eq']
      simp
    have h2 : (∑ e : Fin (s * (b + l) + b + 1) × Fin (s * (b + l) + b),
        if dualSrc s b l (Sum.inr (Sum.inl e)) = some (x, y) then c (Sum.inr (Sum.inl e)) else 0) =
        c (Sum.inr (Sum.inl (⟨x + 1, by omega⟩, ⟨y, hy⟩))) := by
      have hiff : ∀ e : Fin (s * (b + l) + b + 1) × Fin (s * (b + l) + b),
          (dualSrc s b l (Sum.inr (Sum.inl e)) = some (x, y)) ↔ e = (⟨x + 1, by omega⟩, ⟨y, hy⟩) := by
        intro ⟨a, g⟩
        dsimp only [dualSrc]
        constructor
        · intro h
          split_ifs at h with hm ha0
          rw [faceOf_eq_solid_iff hb hl hx hy hs] at h
          rcases h with ⟨h1, h2⟩
          exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext h2)
        · intro h
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          rw [if_pos hisV_x1y, if_pos (by omega : 0 < x + 1)]
          simp only [Nat.add_sub_cancel]
          rw [faceOf_eq_solid_iff hb hl hx hy hs]
          exact ⟨rfl, rfl⟩
      simp_rw [hiff, Finset.sum_ite_eq']
      simp
    have h3 : (∑ q : Fin s × Fin s,
        if dualSrc s b l (Sum.inr (Sum.inr q)) = some (x, y) then c (Sum.inr (Sum.inr q)) else 0) = 0 := by
      simp [dualSrc]
    rw [h1, h2, h3, add_zero]
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : (∑ e : Fin (s * (b + l) + b) × Fin (s * (b + l) + b + 1),
        if dualDst s b l (Sum.inl e) = some (x, y) then c (Sum.inl e) else 0) =
        c (Sum.inl (⟨x, hx⟩, ⟨y + 1, by omega⟩)) := by
      have hiff : ∀ e : Fin (s * (b + l) + b) × Fin (s * (b + l) + b + 1),
          (dualDst s b l (Sum.inl e) = some (x, y)) ↔ e = (⟨x, hx⟩, ⟨y + 1, by omega⟩) := by
        intro ⟨a, g⟩
        dsimp only [dualDst]
        constructor
        · intro h
          split_ifs at h with hm hg0
          rw [faceOf_eq_solid_iff hb hl hx hy hs] at h
          rcases h with ⟨h1, h2⟩
          exact Prod.ext (Fin.ext h1) (Fin.ext (by dsimp only; omega))
        · intro h
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          rw [if_pos hisH_xy1, if_pos (by omega : 0 < y + 1)]
          simp only [Nat.add_sub_cancel]
          rw [faceOf_eq_solid_iff hb hl hx hy hs]
          exact ⟨rfl, rfl⟩
      simp_rw [hiff, Finset.sum_ite_eq']
      simp
    have h2 : (∑ e : Fin (s * (b + l) + b + 1) × Fin (s * (b + l) + b),
        if dualDst s b l (Sum.inr (Sum.inl e)) = some (x, y) then c (Sum.inr (Sum.inl e)) else 0) =
        c (Sum.inr (Sum.inl (⟨x, by omega⟩, ⟨y, hy⟩))) := by
      have hiff : ∀ e : Fin (s * (b + l) + b + 1) × Fin (s * (b + l) + b),
          (dualDst s b l (Sum.inr (Sum.inl e)) = some (x, y)) ↔ e = (⟨x, by omega⟩, ⟨y, hy⟩) := by
        intro ⟨a, g⟩
        dsimp only [dualDst]
        constructor
        · intro h
          split_ifs at h with hm
          rw [faceOf_eq_solid_iff hb hl hx hy hs] at h
          exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
        · intro h
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          rw [if_pos hisV_xy, faceOf_eq_solid_iff hb hl hx hy hs]
          exact ⟨rfl, rfl⟩
      simp_rw [hiff, Finset.sum_ite_eq']
      simp
    have h3 : (∑ q : Fin s × Fin s,
        if dualDst s b l (Sum.inr (Sum.inr q)) = some (x, y) then c (Sum.inr (Sum.inr q)) else 0) = 0 := by
      refine Finset.sum_eq_zero (fun q _ => ?_)
      dsimp only [dualDst]
      have hne : some (q.1.val * (b + l) + b, q.2.val * (b + l) + b) ≠ some (x, y) := by
        intro heq
        injection heq with hpair
        rcases Prod.mk.inj hpair with ⟨hx_eq, hy_eq⟩
        have hxp : (q.1.val * (b + l) + b) % (b + l) = b := by
          rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
        have hyp : (q.2.val * (b + l) + b) % (b + l) = b := by
          rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
        rw [← hx_eq, ← hy_eq] at hs
        omega
      simp [hne]
    rw [h1, h2, h3, add_zero]

private lemma sum_fin_interval {N : Nat} (f : Fin N → Int) (a l : Nat) (hN : a + l ≤ N) :
    (∑ i : Fin N, if a ≤ i.val ∧ i.val < a + l then f i else 0) =
    ∑ k : Fin l, f ⟨a + k.val, by omega⟩ := by
  have h1 : (∑ i : Fin N, if a ≤ i.val ∧ i.val < a + l then f i else 0) =
      ∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i => a ≤ i.val ∧ i.val < a + l), f i := by
    rw [Finset.sum_filter]
  rw [h1]
  refine (Finset.sum_nbij (fun k : Fin l => (⟨a + k.val, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_).symm
  · intro k _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
  · intro k1 _ k2 _ heq
    have := congrArg Fin.val heq; dsimp only at this; exact Fin.ext (by omega)
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_filter] at hi
    refine ⟨⟨i.val - a, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
  · intro k _; rfl

private lemma dual_div_hole {s b l : Nat} (hb : 0 < b) (hl : 0 < l)
    (c : (Fin (s * (b + l) + b) × Fin (s * (b + l) + b + 1)) ⊕
         (Fin (s * (b + l) + b + 1) × Fin (s * (b + l) + b)) ⊕
         (Fin s × Fin s) → Int)
    (q : Fin s × Fin s) :
    let x0 := q.1.val * (b + l) + b
    let y0 := q.2.val * (b + l) + b
    (∑ e, if dualSrc s b l e = some (x0, y0) then c e else 0) =
      (∑ i : Fin l,
        c (Sum.inl (⟨x0 + i.val, hole_lt_d hb q.1 i.val (Nat.le_of_lt i.isLt)⟩,
                    ⟨y0, Nat.lt_succ_of_lt (hole_lt_d hb q.2 0 (Nat.zero_le l))⟩))) +
      (∑ i : Fin l,
        c (Sum.inr (Sum.inl (⟨x0 + l, Nat.lt_succ_of_le (hole_le_d q.1 l le_rfl)⟩,
                             ⟨y0 + i.val, hole_lt_d hb q.2 i.val (Nat.le_of_lt i.isLt)⟩)))) ∧
    (∑ e, if dualDst s b l e = some (x0, y0) then c e else 0) =
      (∑ i : Fin l,
        c (Sum.inl (⟨x0 + i.val, hole_lt_d hb q.1 i.val (Nat.le_of_lt i.isLt)⟩,
                    ⟨y0 + l, Nat.lt_succ_of_le (hole_le_d q.2 l le_rfl)⟩))) +
      (∑ i : Fin l,
        c (Sum.inr (Sum.inl (⟨x0, Nat.lt_succ_of_lt (hole_lt_d hb q.1 0 (Nat.zero_le l))⟩,
                             ⟨y0 + i.val, hole_lt_d hb q.2 i.val (Nat.le_of_lt i.isLt)⟩)))) +
      c (Sum.inr (Sum.inr q)) := by
  have hx0_lim : q.1.val * (b + l) + b + l ≤ s * (b + l) + b := hole_le_d q.1 l le_rfl
  have hy0_lim : q.2.val * (b + l) + b + l ≤ s * (b + l) + b := hole_le_d q.2 l le_rfl
  have hx0_eq : q.1.val * (b + l) + b + l = (q.1.val + 1) * (b + l) := by ring
  have hy0_eq : q.2.val * (b + l) + b + l = (q.2.val + 1) * (b + l) := by ring
  have hmod_ge_b : ∀ a, q.1.val * (b + l) + b ≤ a → a < q.1.val * (b + l) + b + l → b ≤ a % (b + l) := by
    intro a ha1 ha2
    have : a = q.1.val * (b + l) + (a - q.1.val * (b + l)) := by omega
    rw [this, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]; omega
  have hmod_ge_b_y : ∀ g, q.2.val * (b + l) + b ≤ g → g < q.2.val * (b + l) + b + l → b ≤ g % (b + l) := by
    intro g hg1 hg2
    have : g = q.2.val * (b + l) + (g - q.2.val * (b + l)) := by omega
    rw [this, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]; omega
  have hmod_le_b_iff_y0 : ∀ g, q.2.val * (b + l) + b ≤ g → g < q.2.val * (b + l) + b + l →
      (g % (b + l) ≤ b ↔ g = q.2.val * (b + l) + b) := by
    intro g hg1 hg2
    have : g = q.2.val * (b + l) + (g - q.2.val * (b + l)) := by omega
    rw [this, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]; omega
  have hmod_le_b_iff_x0 : ∀ a, q.1.val * (b + l) + b ≤ a → a < q.1.val * (b + l) + b + l →
      (a % (b + l) ≤ b ↔ a = q.1.val * (b + l) + b) := by
    intro a ha1 ha2
    have : a = q.1.val * (b + l) + (a - q.1.val * (b + l)) := by omega
    rw [this, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]; omega
  have hmod_le_b_iff_x0l : ∀ a, 0 < a → q.1.val * (b + l) + b ≤ a - 1 → a - 1 < q.1.val * (b + l) + b + l →
      (a % (b + l) ≤ b ↔ a = q.1.val * (b + l) + b + l) := by
    intro a ha0 ha1 ha2
    by_cases heq : a = q.1.val * (b + l) + b + l
    · subst heq; rw [hx0_eq, Nat.mul_mod_left]; simp
    · have : a = q.1.val * (b + l) + (a - q.1.val * (b + l)) := by omega
      rw [this, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]; omega
  have hmod_le_b_iff_y0l : ∀ g, 0 < g → q.2.val * (b + l) + b ≤ g - 1 → g - 1 < q.2.val * (b + l) + b + l →
      (g % (b + l) ≤ b ↔ g = q.2.val * (b + l) + b + l) := by
    intro g hg0 hg1 hg2
    by_cases heq : g = q.2.val * (b + l) + b + l
    · subst heq; rw [hy0_eq, Nat.mul_mod_left]; simp
    · have : g = q.2.val * (b + l) + (g - q.2.val * (b + l)) := by omega
      rw [this, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]; omega
  constructor
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : (∑ e : Fin (s * (b + l) + b) × Fin (s * (b + l) + b + 1),
        if dualSrc s b l (Sum.inl e) = some (q.1.val * (b + l) + b, q.2.val * (b + l) + b) then c (Sum.inl e) else 0) =
        ∑ i : Fin l, c (Sum.inl (⟨q.1.val * (b + l) + b + i.val, hole_lt_d hb q.1 i.val (Nat.le_of_lt i.isLt)⟩,
                                 ⟨q.2.val * (b + l) + b, Nat.lt_succ_of_lt (hole_lt_d hb q.2 0 (Nat.zero_le l))⟩)) := by
      have hiff : ∀ a : Fin (s * (b + l) + b), ∀ g : Fin (s * (b + l) + b + 1),
          (dualSrc s b l (Sum.inl (a, g)) = some (q.1.val * (b + l) + b, q.2.val * (b + l) + b)) ↔
          (q.1.val * (b + l) + b ≤ a.val ∧ a.val < q.1.val * (b + l) + b + l) ∧
          g = ⟨q.2.val * (b + l) + b, Nat.lt_succ_of_lt (hole_lt_d hb q.2 0 (Nat.zero_le l))⟩ := by
        intro a g
        dsimp only [dualSrc]
        constructor
        · intro h
          split_ifs at h with hm
          rw [faceOf_eq_hole_iff hb hl q] at h
          rcases h with ⟨ha1, ha2, hg1, hg2⟩
          have ha_ge := hmod_ge_b a.val ha1 (by omega)
          have hg_le : g.val % (b + l) ≤ b := by omega
          have hg_eq := (hmod_le_b_iff_y0 g.val hg1 (by omega)).mp hg_le
          exact ⟨⟨ha1, by omega⟩, Fin.ext hg_eq⟩
        · rintro ⟨⟨ha1, ha2⟩, rfl⟩
          have hm : a.val % (b + l) < b ∨ (q.2.val * (b + l) + b) % (b + l) ≤ b :=
            Or.inr ((hmod_le_b_iff_y0 (q.2.val * (b + l) + b) le_rfl (by omega)).mpr rfl)
          rw [if_pos hm, faceOf_eq_hole_iff hb hl q]
          exact ⟨ha1, by rw [← hx0_eq]; omega, le_rfl, by dsimp only; rw [← hy0_eq]; omega⟩
      rw [Fintype.sum_prod_type]
      have hrow : ∀ a : Fin (s * (b + l) + b),
          (∑ g : Fin (s * (b + l) + b + 1),
            if dualSrc s b l (Sum.inl (a, g)) = some (q.1.val * (b + l) + b, q.2.val * (b + l) + b) then c (Sum.inl (a, g)) else 0) =
          if q.1.val * (b + l) + b ≤ a.val ∧ a.val < q.1.val * (b + l) + b + l then
            c (Sum.inl (a, ⟨q.2.val * (b + l) + b, Nat.lt_succ_of_lt (hole_lt_d hb q.2 0 (Nat.zero_le l))⟩))
          else 0 := by
        intro a; simp_rw [hiff a]
        by_cases ha : q.1.val * (b + l) + b ≤ a.val ∧ a.val < q.1.val * (b + l) + b + l <;> simp [ha]
      simp_rw [hrow]
      exact sum_fin_interval (fun a => c (Sum.inl (a, ⟨q.2.val * (b + l) + b, Nat.lt_succ_of_lt (hole_lt_d hb q.2 0 (Nat.zero_le l))⟩))) (q.1.val * (b + l) + b) l hx0_lim
    have h2 : (∑ e : Fin (s * (b + l) + b + 1) × Fin (s * (b + l) + b),
        if dualSrc s b l (Sum.inr (Sum.inl e)) = some (q.1.val * (b + l) + b, q.2.val * (b + l) + b) then c (Sum.inr (Sum.inl e)) else 0) =
        ∑ i : Fin l, c (Sum.inr (Sum.inl (⟨q.1.val * (b + l) + b + l, Nat.lt_succ_of_le (hole_le_d q.1 l le_rfl)⟩,
                                          ⟨q.2.val * (b + l) + b + i.val, hole_lt_d hb q.2 i.val (Nat.le_of_lt i.isLt)⟩))) := by
      have hiff : ∀ a : Fin (s * (b + l) + b + 1), ∀ g : Fin (s * (b + l) + b),
          (dualSrc s b l (Sum.inr (Sum.inl (a, g))) = some (q.1.val * (b + l) + b, q.2.val * (b + l) + b)) ↔
          a = ⟨q.1.val * (b + l) + b + l, Nat.lt_succ_of_le (hole_le_d q.1 l le_rfl)⟩ ∧
          (q.2.val * (b + l) + b ≤ g.val ∧ g.val < q.2.val * (b + l) + b + l) := by
        intro a g
        dsimp only [dualSrc]
        constructor
        · intro h
          split_ifs at h with hm ha0
          rw [faceOf_eq_hole_iff hb hl q] at h
          rcases h with ⟨ha1, ha2, hg1, hg2⟩
          have hg_ge := hmod_ge_b_y g.val hg1 (by omega)
          have ha_le : a.val % (b + l) ≤ b := by omega
          have ha_eq := (hmod_le_b_iff_x0l a.val ha0 ha1 (by omega)).mp ha_le
          exact ⟨Fin.ext ha_eq, ⟨hg1, by omega⟩⟩
        · rintro ⟨rfl, ⟨hg1, hg2⟩⟩
          have hm : g.val % (b + l) < b ∨ (q.1.val * (b + l) + b + l) % (b + l) ≤ b :=
            Or.inr ((hmod_le_b_iff_x0l (q.1.val * (b + l) + b + l) (by omega) (by omega) (by omega)).mpr rfl)
          rw [if_pos hm, if_pos (by omega : 0 < q.1.val * (b + l) + b + l), faceOf_eq_hole_iff hb hl q]
          exact ⟨by dsimp only; omega, by dsimp only; rw [← hx0_eq]; omega, hg1, by rw [← hy0_eq]; omega⟩
      rw [Fintype.sum_prod_type_right]
      have hcol : ∀ g : Fin (s * (b + l) + b),
          (∑ a : Fin (s * (b + l) + b + 1),
            if dualSrc s b l (Sum.inr (Sum.inl (a, g))) = some (q.1.val * (b + l) + b, q.2.val * (b + l) + b) then c (Sum.inr (Sum.inl (a, g))) else 0) =
          if q.2.val * (b + l) + b ≤ g.val ∧ g.val < q.2.val * (b + l) + b + l then
            c (Sum.inr (Sum.inl (⟨q.1.val * (b + l) + b + l, Nat.lt_succ_of_le (hole_le_d q.1 l le_rfl)⟩, g)))
          else 0 := by
        intro g; simp_rw [hiff _ g]
        by_cases hg : q.2.val * (b + l) + b ≤ g.val ∧ g.val < q.2.val * (b + l) + b + l <;> simp [hg]
      simp_rw [hcol]
      exact sum_fin_interval (fun g => c (Sum.inr (Sum.inl (⟨q.1.val * (b + l) + b + l, Nat.lt_succ_of_le (hole_le_d q.1 l le_rfl)⟩, g)))) (q.2.val * (b + l) + b) l hy0_lim
    have h3 : (∑ q' : Fin s × Fin s,
        if dualSrc s b l (Sum.inr (Sum.inr q')) = some (q.1.val * (b + l) + b, q.2.val * (b + l) + b) then c (Sum.inr (Sum.inr q')) else 0) = 0 := by
      simp [dualSrc]
    rw [h1, h2, h3, add_zero]
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : (∑ e : Fin (s * (b + l) + b) × Fin (s * (b + l) + b + 1),
        if dualDst s b l (Sum.inl e) = some (q.1.val * (b + l) + b, q.2.val * (b + l) + b) then c (Sum.inl e) else 0) =
        ∑ i : Fin l, c (Sum.inl (⟨q.1.val * (b + l) + b + i.val, hole_lt_d hb q.1 i.val (Nat.le_of_lt i.isLt)⟩,
                                 ⟨q.2.val * (b + l) + b + l, Nat.lt_succ_of_le (hole_le_d q.2 l le_rfl)⟩)) := by
      have hiff : ∀ a : Fin (s * (b + l) + b), ∀ g : Fin (s * (b + l) + b + 1),
          (dualDst s b l (Sum.inl (a, g)) = some (q.1.val * (b + l) + b, q.2.val * (b + l) + b)) ↔
          (q.1.val * (b + l) + b ≤ a.val ∧ a.val < q.1.val * (b + l) + b + l) ∧
          g = ⟨q.2.val * (b + l) + b + l, Nat.lt_succ_of_le (hole_le_d q.2 l le_rfl)⟩ := by
        intro a g
        dsimp only [dualDst]
        constructor
        · intro h
          split_ifs at h with hm hg0
          rw [faceOf_eq_hole_iff hb hl q] at h
          rcases h with ⟨ha1, ha2, hg1, hg2⟩
          have ha_ge := hmod_ge_b a.val ha1 (by omega)
          have hg_le : g.val % (b + l) ≤ b := by omega
          have hg_eq := (hmod_le_b_iff_y0l g.val hg0 hg1 (by omega)).mp hg_le
          exact ⟨⟨ha1, by omega⟩, Fin.ext hg_eq⟩
        · rintro ⟨⟨ha1, ha2⟩, rfl⟩
          have hm : a.val % (b + l) < b ∨ (q.2.val * (b + l) + b + l) % (b + l) ≤ b :=
            Or.inr ((hmod_le_b_iff_y0l (q.2.val * (b + l) + b + l) (by omega) (by omega) (by omega)).mpr rfl)
          rw [if_pos hm, if_pos (by omega : 0 < q.2.val * (b + l) + b + l), faceOf_eq_hole_iff hb hl q]
          exact ⟨ha1, by rw [← hx0_eq]; omega, by dsimp only; omega, by dsimp only; rw [← hy0_eq]; omega⟩
      rw [Fintype.sum_prod_type]
      have hrow : ∀ a : Fin (s * (b + l) + b),
          (∑ g : Fin (s * (b + l) + b + 1),
            if dualDst s b l (Sum.inl (a, g)) = some (q.1.val * (b + l) + b, q.2.val * (b + l) + b) then c (Sum.inl (a, g)) else 0) =
          if q.1.val * (b + l) + b ≤ a.val ∧ a.val < q.1.val * (b + l) + b + l then
            c (Sum.inl (a, ⟨q.2.val * (b + l) + b + l, Nat.lt_succ_of_le (hole_le_d q.2 l le_rfl)⟩))
          else 0 := by
        intro a; simp_rw [hiff a]
        by_cases ha : q.1.val * (b + l) + b ≤ a.val ∧ a.val < q.1.val * (b + l) + b + l <;> simp [ha]
      simp_rw [hrow]
      exact sum_fin_interval (fun a => c (Sum.inl (a, ⟨q.2.val * (b + l) + b + l, Nat.lt_succ_of_le (hole_le_d q.2 l le_rfl)⟩))) (q.1.val * (b + l) + b) l hx0_lim
    have h2 : (∑ e : Fin (s * (b + l) + b + 1) × Fin (s * (b + l) + b),
        if dualDst s b l (Sum.inr (Sum.inl e)) = some (q.1.val * (b + l) + b, q.2.val * (b + l) + b) then c (Sum.inr (Sum.inl e)) else 0) =
        ∑ i : Fin l, c (Sum.inr (Sum.inl (⟨q.1.val * (b + l) + b, Nat.lt_succ_of_lt (hole_lt_d hb q.1 0 (Nat.zero_le l))⟩,
                                          ⟨q.2.val * (b + l) + b + i.val, hole_lt_d hb q.2 i.val (Nat.le_of_lt i.isLt)⟩))) := by
      have hiff : ∀ a : Fin (s * (b + l) + b + 1), ∀ g : Fin (s * (b + l) + b),
          (dualDst s b l (Sum.inr (Sum.inl (a, g))) = some (q.1.val * (b + l) + b, q.2.val * (b + l) + b)) ↔
          a = ⟨q.1.val * (b + l) + b, Nat.lt_succ_of_lt (hole_lt_d hb q.1 0 (Nat.zero_le l))⟩ ∧
          (q.2.val * (b + l) + b ≤ g.val ∧ g.val < q.2.val * (b + l) + b + l) := by
        intro a g
        dsimp only [dualDst]
        constructor
        · intro h
          split_ifs at h with hm
          rw [faceOf_eq_hole_iff hb hl q] at h
          rcases h with ⟨ha1, ha2, hg1, hg2⟩
          have hg_ge := hmod_ge_b_y g.val hg1 (by omega)
          have ha_le : a.val % (b + l) ≤ b := by omega
          have ha_eq := (hmod_le_b_iff_x0 a.val ha1 (by omega)).mp ha_le
          exact ⟨Fin.ext ha_eq, ⟨hg1, by omega⟩⟩
        · rintro ⟨rfl, ⟨hg1, hg2⟩⟩
          have hm : g.val % (b + l) < b ∨ (q.1.val * (b + l) + b) % (b + l) ≤ b :=
            Or.inr ((hmod_le_b_iff_x0 (q.1.val * (b + l) + b) le_rfl (by omega)).mpr rfl)
          rw [if_pos hm, faceOf_eq_hole_iff hb hl q]
          exact ⟨le_rfl, by dsimp only; rw [← hx0_eq]; omega, hg1, by rw [← hy0_eq]; omega⟩
      rw [Fintype.sum_prod_type_right]
      have hcol : ∀ g : Fin (s * (b + l) + b),
          (∑ a : Fin (s * (b + l) + b + 1),
            if dualDst s b l (Sum.inr (Sum.inl (a, g))) = some (q.1.val * (b + l) + b, q.2.val * (b + l) + b) then c (Sum.inr (Sum.inl (a, g))) else 0) =
          if q.2.val * (b + l) + b ≤ g.val ∧ g.val < q.2.val * (b + l) + b + l then
            c (Sum.inr (Sum.inl (⟨q.1.val * (b + l) + b, Nat.lt_succ_of_lt (hole_lt_d hb q.1 0 (Nat.zero_le l))⟩, g)))
          else 0 := by
        intro g; simp_rw [hiff _ g]
        by_cases hg : q.2.val * (b + l) + b ≤ g.val ∧ g.val < q.2.val * (b + l) + b + l <;> simp [hg]
      simp_rw [hcol]
      exact sum_fin_interval (fun g => c (Sum.inr (Sum.inl (⟨q.1.val * (b + l) + b, Nat.lt_succ_of_lt (hole_lt_d hb q.1 0 (Nat.zero_le l))⟩, g)))) (q.2.val * (b + l) + b) l hy0_lim
    have h3 : (∑ q' : Fin s × Fin s,
        if dualDst s b l (Sum.inr (Sum.inr q')) = some (q.1.val * (b + l) + b, q.2.val * (b + l) + b) then c (Sum.inr (Sum.inr q')) else 0) =
        c (Sum.inr (Sum.inr q)) := by
      have hiff : ∀ q' : Fin s × Fin s,
          (dualDst s b l (Sum.inr (Sum.inr q')) = some (q.1.val * (b + l) + b, q.2.val * (b + l) + b)) ↔ q' = q := by
        intro q'
        dsimp only [dualDst]
        constructor
        · intro h
          injection h with hpair
          rcases Prod.mk.inj hpair with ⟨h1, h2⟩
          have hp : 0 < b + l := by omega
          have h1' : q'.1.val = q.1.val := Nat.eq_of_mul_eq_mul_right hp (by omega)
          have h2' : q'.2.val = q.2.val := Nat.eq_of_mul_eq_mul_right hp (by omega)
          exact Prod.ext (Fin.ext h1') (Fin.ext h2')
        · rintro rfl; rfl
      simp_rw [hiff, Finset.sum_ite_eq']
      simp
    rw [h1, h2, h3]; ring

private lemma faceOf_range {s b l a c x y : Nat} (hb : 0 < b) (hl : 0 < l)
    (h : faceOf s b l a c = some (x, y)) :
    (x < s * (b + l) + b ∧ y < s * (b + l) + b ∧ (x % (b + l) < b ∨ y % (b + l) < b)) ∨
    (∃ q : Fin s × Fin s, x = q.1.val * (b + l) + b ∧ y = q.2.val * (b + l) + b) := by
  dsimp only [faceOf] at h
  split_ifs at h with h1 h2
  · injection h with hpair
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    exact Or.inl ⟨h1.1, h1.2, h2⟩
  · injection h with hpair
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    right
    have hp : 0 < b + l := by omega
    push Not at h2
    have ha_div : a / (b + l) < s := by
      by_contra hge; push Not at hge
      have hdiv := Nat.div_add_mod a (b + l)
      have hmul : s * (b + l) ≤ (a / (b + l)) * (b + l) := Nat.mul_le_mul_right (b + l) hge
      have hcomm : (b + l) * (a / (b + l)) = (a / (b + l)) * (b + l) := Nat.mul_comm _ _
      omega
    have hc_div : c / (b + l) < s := by
      by_contra hge; push Not at hge
      have hdiv := Nat.div_add_mod c (b + l)
      have hmul : s * (b + l) ≤ (c / (b + l)) * (b + l) := Nat.mul_le_mul_right (b + l) hge
      have hcomm : (b + l) * (c / (b + l)) = (c / (b + l)) * (b + l) := Nat.mul_comm _ _
      omega
    exact ⟨(⟨a / (b + l), ha_div⟩, ⟨c / (b + l), hc_div⟩), rfl, rfl⟩

private lemma validForm_to_dualCirc {s b l : Nat} (hb : 0 < b) (hl : 0 < l)
    (word : Nat → Bool) (m : Nat) (circ : Fin s × Fin s → Int)
    (h : ValidForm s b l word m circ) :
    let p := b + l
    let d := s * p + b
    ∃ c : (Fin d × Fin (d + 1)) ⊕ (Fin (d + 1) × Fin d) ⊕ (Fin s × Fin s) → Int,
      isCirc (dualSrc s b l) (dualDst s b l) c ∧
      (∀ x : Fin d, ∀ y : Fin (d + 1),
        (x.val % p < b ∨ y.val % p ≤ b) → 0 ≤ c (Sum.inl (x, y)) ∧ c (Sum.inl (x, y)) ≤ (m : Int)) ∧
      (∀ x : Fin d, ∀ y : Fin (d + 1),
        ¬ (x.val % p < b ∨ y.val % p ≤ b) → c (Sum.inl (x, y)) = 0) ∧
      (∀ x : Fin (d + 1), ∀ y : Fin d,
        (y.val % p < b ∨ x.val % p ≤ b) → 0 ≤ c (Sum.inr (Sum.inl (x, y))) ∧ c (Sum.inr (Sum.inl (x, y))) ≤ (m : Int)) ∧
      (∀ x : Fin (d + 1), ∀ y : Fin d,
        ¬ (y.val % p < b ∨ x.val % p ≤ b) → c (Sum.inr (Sum.inl (x, y))) = 0) ∧
      (∀ x : Fin d, c (Sum.inl (x, ⟨0, Nat.succ_pos _⟩)) = (m : Int) * bBot word x.val ∧
                    c (Sum.inl (x, ⟨d, Nat.lt_succ_self d⟩)) = (m : Int) * bTop d word x.val) ∧
      (∀ y : Fin d, c (Sum.inr (Sum.inl (⟨d, Nat.lt_succ_self d⟩, y))) = (m : Int) * bRight d word y.val ∧
                    c (Sum.inr (Sum.inl (⟨0, Nat.succ_pos d⟩, y))) = (m : Int) * bLeft d word y.val) ∧
      (∀ q : Fin s × Fin s, c (Sum.inr (Sum.inr q)) = circ q) := by
  let p := b + l
  let d := s * p + b
  rcases h with ⟨BE, BN, hE, hN, hbt, hrl, hcurl, hcirc⟩
  let c : (Fin d × Fin (d + 1)) ⊕ (Fin (d + 1) × Fin d) ⊕ (Fin s × Fin s) → Int := fun e =>
    match e with
    | Sum.inl (x, y) => if x.val % p < b ∨ y.val % p ≤ b then BE x.val y.val else 0
    | Sum.inr (Sum.inl (x, y)) => if y.val % p < b ∨ x.val % p ≤ b then BN x.val y.val else 0
    | Sum.inr (Sum.inr q) => circ q
  refine ⟨c, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply isCirc_of_ne_none
    intro v hv
    cases v with
    | none => exact absurd rfl hv
    | some xy =>
      rcases xy with ⟨x, y⟩
      by_cases hsol : x < s * (b + l) + b ∧ y < s * (b + l) + b ∧ (x % (b + l) < b ∨ y % (b + l) < b)
      · rcases dual_div_solid hb hl c x y hsol.1 hsol.2.1 hsol.2.2 with ⟨hsrc, hdst⟩
        rw [hsrc, hdst]
        have h0 := hcurl x hsol.1 y hsol.2.1 hsol.2.2
        have hm1 : x % (b + l) < b ∨ y % (b + l) ≤ b := by omega
        have hm2 : y % (b + l) < b ∨ (x + 1) % (b + l) ≤ b := by
          rcases hsol.2.2 with h1 | h2
          · right
            have hdiv := Nat.div_add_mod x (b + l)
            rw [show x + 1 = (b + l) * (x / (b + l)) + (x % (b + l) + 1) by omega, Nat.mul_add_mod,
                Nat.mod_eq_of_lt (by omega)]; omega
          · exact Or.inl h2
        have hm3 : x % (b + l) < b ∨ (y + 1) % (b + l) ≤ b := by
          rcases hsol.2.2 with h1 | h2
          · exact Or.inl h1
          · right
            have hdiv := Nat.div_add_mod y (b + l)
            rw [show y + 1 = (b + l) * (y / (b + l)) + (y % (b + l) + 1) by omega, Nat.mul_add_mod,
                Nat.mod_eq_of_lt (by omega)]; omega
        have hm4 : y % (b + l) < b ∨ x % (b + l) ≤ b := by omega
        dsimp only [c, p]
        rw [if_pos hm1, if_pos hm2, if_pos hm3, if_pos hm4]
        linarith
      · by_cases hhole : ∃ q : Fin s × Fin s, x = q.1.val * (b + l) + b ∧ y = q.2.val * (b + l) + b
        · rcases hhole with ⟨q, rfl, rfl⟩
          rcases dual_div_hole hb hl c q with ⟨hsrc, hdst⟩
          rw [hsrc, hdst]
          have hq := hcirc q
          dsimp only at hq
          rw [← Fin.sum_univ_eq_sum_range] at hq
          have h1 : ∀ i : Fin l,
              c (Sum.inl (⟨q.1.val * (b + l) + b + i.val, hole_lt_d hb q.1 i.val (Nat.le_of_lt i.isLt)⟩,
                          ⟨q.2.val * (b + l) + b, Nat.lt_succ_of_lt (hole_lt_d hb q.2 0 (Nat.zero_le l))⟩)) =
              BE (q.1.val * (b + l) + b + i.val) (q.2.val * (b + l) + b) := by
            intro i; dsimp only [c, p]
            rw [if_pos (Or.inr (by rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]))]
          have h2 : ∀ i : Fin l,
              c (Sum.inr (Sum.inl (⟨q.1.val * (b + l) + b + l, Nat.lt_succ_of_le (hole_le_d q.1 l le_rfl)⟩,
                                   ⟨q.2.val * (b + l) + b + i.val, hole_lt_d hb q.2 i.val (Nat.le_of_lt i.isLt)⟩))) =
              BN (q.1.val * (b + l) + b + l) (q.2.val * (b + l) + b + i.val) := by
            intro i; dsimp only [c, p]
            have hmod0 : (q.1.val * (b + l) + b + l) % (b + l) = 0 := by
              rw [show q.1.val * (b + l) + b + l = (q.1.val + 1) * (b + l) by ring, Nat.mul_mod_left]
            rw [if_pos (Or.inr (by omega))]
          have h3 : ∀ i : Fin l,
              c (Sum.inl (⟨q.1.val * (b + l) + b + i.val, hole_lt_d hb q.1 i.val (Nat.le_of_lt i.isLt)⟩,
                          ⟨q.2.val * (b + l) + b + l, Nat.lt_succ_of_le (hole_le_d q.2 l le_rfl)⟩)) =
              BE (q.1.val * (b + l) + b + i.val) (q.2.val * (b + l) + b + l) := by
            intro i; dsimp only [c, p]
            have hmod0 : (q.2.val * (b + l) + b + l) % (b + l) = 0 := by
              rw [show q.2.val * (b + l) + b + l = (q.2.val + 1) * (b + l) by ring, Nat.mul_mod_left]
            rw [if_pos (Or.inr (by omega))]
          have h4 : ∀ i : Fin l,
              c (Sum.inr (Sum.inl (⟨q.1.val * (b + l) + b, Nat.lt_succ_of_lt (hole_lt_d hb q.1 0 (Nat.zero_le l))⟩,
                                   ⟨q.2.val * (b + l) + b + i.val, hole_lt_d hb q.2 i.val (Nat.le_of_lt i.isLt)⟩))) =
              BN (q.1.val * (b + l) + b) (q.2.val * (b + l) + b + i.val) := by
            intro i; dsimp only [c, p]
            rw [if_pos (Or.inr (by rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]))]
          simp_rw [h1, h2, h3, h4]
          have hcomb :
              (∑ i : Fin l, BE (q.1.val * (b + l) + b + i.val) (q.2.val * (b + l) + b)) +
              (∑ i : Fin l, BN (q.1.val * (b + l) + b + l) (q.2.val * (b + l) + b + i.val)) -
              (∑ i : Fin l, BE (q.1.val * (b + l) + b + i.val) (q.2.val * (b + l) + b + l)) -
              (∑ i : Fin l, BN (q.1.val * (b + l) + b) (q.2.val * (b + l) + b + i.val)) =
              ∑ i : Fin l,
                (BE (q.1.val * (b + l) + b + i.val) (q.2.val * (b + l) + b) + BN (q.1.val * (b + l) + b + l) (q.2.val * (b + l) + b + i.val) -
                 BE (q.1.val * (b + l) + b + i.val) (q.2.val * (b + l) + b + l) - BN (q.1.val * (b + l) + b) (q.2.val * (b + l) + b + i.val)) := by
            simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          dsimp only [c]
          linarith
        · have hsrc0 : ∀ e, dualSrc s b l e ≠ some (x, y) := by
            intro e he
            cases e with
            | inl e1 =>
              dsimp only [dualSrc] at he
              split_ifs at he with hm
              rcases faceOf_range hb hl he with h1 | h2
              · exact hsol h1
              · exact hhole h2
            | inr e2 =>
              cases e2 with
              | inl e3 =>
                dsimp only [dualSrc] at he
                split_ifs at he with hm h0
                rcases faceOf_range hb hl he with h1 | h2
                · exact hsol h1
                · exact hhole h2
              | inr q => dsimp only [dualSrc] at he; cases he
          have hdst0 : ∀ e, dualDst s b l e ≠ some (x, y) := by
            intro e he
            cases e with
            | inl e1 =>
              dsimp only [dualDst] at he
              split_ifs at he with hm h0
              rcases faceOf_range hb hl he with h1 | h2
              · exact hsol h1
              · exact hhole h2
            | inr e2 =>
              cases e2 with
              | inl e3 =>
                dsimp only [dualDst] at he
                split_ifs at he with hm
                rcases faceOf_range hb hl he with h1 | h2
                · exact hsol h1
                · exact hhole h2
              | inr q =>
                dsimp only [dualDst] at he
                injection he with hpair
                rcases Prod.mk.inj hpair with ⟨hx_eq, hy_eq⟩
                exact hhole ⟨q, hx_eq.symm, hy_eq.symm⟩
          simp [hsrc0, hdst0]
  · intro x y hm; dsimp only [c]; rw [if_pos hm]; exact hE x.val x.isLt y.val (Nat.le_of_lt_succ y.isLt) hm
  · intro x y hm; dsimp only [c]; rw [if_neg hm]
  · intro x y hm; dsimp only [c]; rw [if_pos hm]; exact hN x.val (Nat.le_of_lt_succ x.isLt) y.val y.isLt hm
  · intro x y hm; dsimp only [c]; rw [if_neg hm]
  · intro x
    have hm0 : x.val % p < b ∨ 0 % p ≤ b := Or.inr (by simp)
    have hmd : x.val % p < b ∨ d % p ≤ b := Or.inr (by
      dsimp only [d, p]; rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)])
    dsimp only [c]; rw [if_pos hm0, if_pos hmd]; exact hbt x.val x.isLt
  · intro y
    have hm0 : y.val % p < b ∨ 0 % p ≤ b := Or.inr (by simp)
    have hmd : y.val % p < b ∨ d % p ≤ b := Or.inr (by
      dsimp only [d, p]; rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)])
    dsimp only [c]; rw [if_pos hmd, if_pos hm0]; exact hrl y.val y.isLt
  · intro q; rfl

private lemma dualCirc_to_validForm {s b l : Nat} (hb : 0 < b) (hl : 0 < l)
    (word : Nat → Bool) (m : Nat) (circ : Fin s × Fin s → Int)
    (c : (Fin (s * (b + l) + b) × Fin (s * (b + l) + b + 1)) ⊕
         (Fin (s * (b + l) + b + 1) × Fin (s * (b + l) + b)) ⊕
         (Fin s × Fin s) → Int)
    (hcirc : isCirc (dualSrc s b l) (dualDst s b l) c)
    (hE : ∀ x : Fin (s * (b + l) + b), ∀ y : Fin (s * (b + l) + b + 1),
      (x.val % (b + l) < b ∨ y.val % (b + l) ≤ b) → 0 ≤ c (Sum.inl (x, y)) ∧ c (Sum.inl (x, y)) ≤ (m : Int))
    (hN : ∀ x : Fin (s * (b + l) + b + 1), ∀ y : Fin (s * (b + l) + b),
      (y.val % (b + l) < b ∨ x.val % (b + l) ≤ b) → 0 ≤ c (Sum.inr (Sum.inl (x, y))) ∧ c (Sum.inr (Sum.inl (x, y))) ≤ (m : Int))
    (hbt : ∀ x : Fin (s * (b + l) + b),
      c (Sum.inl (x, ⟨0, Nat.succ_pos _⟩)) = (m : Int) * bBot word x.val ∧
      c (Sum.inl (x, ⟨s * (b + l) + b, by omega⟩)) = (m : Int) * bTop (s * (b + l) + b) word x.val)
    (hrl : ∀ y : Fin (s * (b + l) + b),
      c (Sum.inr (Sum.inl (⟨s * (b + l) + b, by omega⟩, y))) = (m : Int) * bRight (s * (b + l) + b) word y.val ∧
      c (Sum.inr (Sum.inl (⟨0, Nat.succ_pos _⟩, y))) = (m : Int) * bLeft (s * (b + l) + b) word y.val)
    (hq : ∀ q : Fin s × Fin s, c (Sum.inr (Sum.inr q)) = circ q) :
    ValidForm s b l word m circ := by
  let BE : Nat → Nat → Int := fun x y =>
    if h : x < s * (b + l) + b ∧ y ≤ s * (b + l) + b then
      c (Sum.inl (⟨x, h.1⟩, ⟨y, Nat.lt_succ_of_le h.2⟩))
    else 0
  let BN : Nat → Nat → Int := fun x y =>
    if h : x ≤ s * (b + l) + b ∧ y < s * (b + l) + b then
      c (Sum.inr (Sum.inl (⟨x, Nat.lt_succ_of_le h.1⟩, ⟨y, h.2⟩)))
    else 0
  refine ⟨BE, BN, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hm; dsimp only [BE]; rw [dif_pos ⟨hx, hy⟩]; exact hE ⟨x, hx⟩ ⟨y, by omega⟩ hm
  · intro x hx y hy hm; dsimp only [BN]; rw [dif_pos ⟨hx, hy⟩]; exact hN ⟨x, by omega⟩ ⟨y, hy⟩ hm
  · intro x hx
    dsimp only [BE]
    rw [dif_pos ⟨hx, Nat.zero_le _⟩, dif_pos ⟨hx, le_rfl⟩]
    exact hbt ⟨x, hx⟩
  · intro y hy
    dsimp only [BN]
    rw [dif_pos ⟨le_rfl, hy⟩, dif_pos ⟨Nat.zero_le _, hy⟩]
    exact hrl ⟨y, hy⟩
  · intro x hx y hy hs
    have hcv := hcirc (some (x, y))
    rcases dual_div_solid hb hl c x y hx hy hs with ⟨hsrc, hdst⟩
    rw [hsrc, hdst] at hcv
    dsimp only [BE, BN]
    rw [dif_pos ⟨hx, by omega⟩, dif_pos ⟨by omega, hy⟩, dif_pos ⟨hx, by omega⟩, dif_pos ⟨by omega, hy⟩]
    linarith
  · intro q
    have hcv := hcirc (some (q.1.val * (b + l) + b, q.2.val * (b + l) + b))
    rcases dual_div_hole hb hl c q with ⟨hsrc, hdst⟩
    rw [hsrc, hdst, hq q] at hcv
    dsimp only
    rw [← Fin.sum_univ_eq_sum_range]
    have hsum_eq :
        (∑ i : Fin l,
          (BE (q.1.val * (b + l) + b + i.val) (q.2.val * (b + l) + b) + BN (q.1.val * (b + l) + b + l) (q.2.val * (b + l) + b + i.val) -
           BE (q.1.val * (b + l) + b + i.val) (q.2.val * (b + l) + b + l) - BN (q.1.val * (b + l) + b) (q.2.val * (b + l) + b + i.val))) =
        (∑ i : Fin l, c (Sum.inl (⟨q.1.val * (b + l) + b + i.val, hole_lt_d hb q.1 i.val (Nat.le_of_lt i.isLt)⟩,
                                  ⟨q.2.val * (b + l) + b, Nat.lt_succ_of_lt (hole_lt_d hb q.2 0 (Nat.zero_le l))⟩))) +
        (∑ i : Fin l, c (Sum.inr (Sum.inl (⟨q.1.val * (b + l) + b + l, Nat.lt_succ_of_le (hole_le_d q.1 l le_rfl)⟩,
                                           ⟨q.2.val * (b + l) + b + i.val, hole_lt_d hb q.2 i.val (Nat.le_of_lt i.isLt)⟩)))) -
        (∑ i : Fin l, c (Sum.inl (⟨q.1.val * (b + l) + b + i.val, hole_lt_d hb q.1 i.val (Nat.le_of_lt i.isLt)⟩,
                                  ⟨q.2.val * (b + l) + b + l, Nat.lt_succ_of_le (hole_le_d q.2 l le_rfl)⟩))) -
        (∑ i : Fin l, c (Sum.inr (Sum.inl (⟨q.1.val * (b + l) + b, Nat.lt_succ_of_lt (hole_lt_d hb q.1 0 (Nat.zero_le l))⟩,
                                           ⟨q.2.val * (b + l) + b + i.val, hole_lt_d hb q.2 i.val (Nat.le_of_lt i.isLt)⟩)))) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      congr 1; congr 1; congr 1
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        dsimp only [BE]; rw [dif_pos ⟨hole_lt_d hb q.1 i.val (Nat.le_of_lt i.isLt), hole_le_d q.2 0 (Nat.zero_le l)⟩]
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        dsimp only [BN]; rw [dif_pos ⟨hole_le_d q.1 l le_rfl, hole_lt_d hb q.2 i.val (Nat.le_of_lt i.isLt)⟩]
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        dsimp only [BE]; rw [dif_pos ⟨hole_lt_d hb q.1 i.val (Nat.le_of_lt i.isLt), hole_le_d q.2 l le_rfl⟩]
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        dsimp only [BN]; rw [dif_pos ⟨hole_le_d q.1 0 (Nat.zero_le l), hole_lt_d hb q.2 i.val (Nat.le_of_lt i.isLt)⟩]
    linarith

private lemma validForm_scale_down {s b l : Nat} (hb : 0 < b) (hl : 0 < l)
    (word : Nat → Bool) (r m : Nat) (hr : 0 < r) (circ : Fin s × Fin s → Int)
    (h : ValidForm s b l word (r * m) (fun q => (r : Int) * circ q)) :
    ValidForm s b l word m circ := by
  let p := b + l
  let d := s * p + b
  rcases validForm_to_dualCirc hb hl word (r * m) (fun q => (r : Int) * circ q) h with
    ⟨c, hcirc, hE, hE0, hN, hN0, hbt, hrl, hq⟩
  let lo : (Fin d × Fin (d + 1)) ⊕ (Fin (d + 1) × Fin d) ⊕ (Fin s × Fin s) → Int := fun e =>
    match e with
    | Sum.inl (x, y) =>
      if y.val = 0 then (m : Int) * bBot word x.val
      else if y.val = d then (m : Int) * bTop d word x.val
      else 0
    | Sum.inr (Sum.inl (x, y)) =>
      if x.val = d then (m : Int) * bRight d word y.val
      else if x.val = 0 then (m : Int) * bLeft d word y.val
      else 0
    | Sum.inr (Sum.inr q) => circ q
  let hi : (Fin d × Fin (d + 1)) ⊕ (Fin (d + 1) × Fin d) ⊕ (Fin s × Fin s) → Int := fun e =>
    match e with
    | Sum.inl (x, y) =>
      if y.val = 0 then (m : Int) * bBot word x.val
      else if y.val = d then (m : Int) * bTop d word x.val
      else if x.val % p < b ∨ y.val % p ≤ b then (m : Int) else 0
    | Sum.inr (Sum.inl (x, y)) =>
      if x.val = d then (m : Int) * bRight d word y.val
      else if x.val = 0 then (m : Int) * bLeft d word y.val
      else if y.val % p < b ∨ x.val % p ≤ b then (m : Int) else 0
    | Sum.inr (Sum.inr q) => circ q
  have hlu : ∀ e, (r : Int) * lo e ≤ c e ∧ c e ≤ (r : Int) * hi e := by
    intro e
    cases e with
    | inl xy =>
      rcases xy with ⟨x, y⟩
      dsimp only [lo, hi]
      by_cases hy0 : y.val = 0
      · have hy_eq : y = ⟨0, Nat.succ_pos d⟩ := Fin.ext hy0
        rw [hy_eq]; simp only [↓reduceIte]
        have := (hbt x).1; push_cast at this; constructor <;> nlinarith
      · by_cases hyd : y.val = d
        · have hy_eq : y = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hyd
          have hdne : d ≠ 0 := by dsimp only [d]; omega
          rw [hy_eq]; simp only [hdne, ↓reduceIte]
          have := (hbt x).2; push_cast at this; constructor <;> nlinarith
        · simp only [hy0, hyd, ↓reduceIte]
          by_cases hm : x.val % p < b ∨ y.val % p ≤ b
          · rw [if_pos hm]; have := hE x y hm; push_cast at this; constructor <;> nlinarith
          · rw [if_neg hm]; have := hE0 x y hm; omega
    | inr e2 =>
      cases e2 with
      | inl xy =>
        rcases xy with ⟨x, y⟩
        dsimp only [lo, hi]
        by_cases hxd : x.val = d
        · have hx_eq : x = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hxd
          rw [hx_eq]; simp only [↓reduceIte]
          have := (hrl y).1; push_cast at this; constructor <;> nlinarith
        · by_cases hx0 : x.val = 0
          · have hx_eq : x = ⟨0, Nat.succ_pos d⟩ := Fin.ext hx0
            have hdne : (0 : Nat) ≠ d := by dsimp only [d]; omega
            rw [hx_eq]; simp only [hdne, ↓reduceIte]
            have := (hrl y).2; push_cast at this; constructor <;> nlinarith
          · simp only [hxd, hx0, ↓reduceIte]
            by_cases hm : y.val % p < b ∨ x.val % p ≤ b
            · rw [if_pos hm]; have := hN x y hm; push_cast at this; constructor <;> nlinarith
            · rw [if_neg hm]; have := hN0 x y hm; omega
      | inr q =>
        dsimp only [lo, hi]; rw [hq q]; exact ⟨le_rfl, le_rfl⟩
  rcases circ_split (dualSrc s b l) (dualDst s b l) c lo hi r hr hcirc hlu with ⟨g, hgcirc, hglu⟩
  refine dualCirc_to_validForm hb hl word m circ g hgcirc ?_ ?_ ?_ ?_ ?_
  · intro x y hm
    have h1 := hglu (Sum.inl (x, y)); dsimp only [lo, hi] at h1
    by_cases hy0 : y.val = 0
    · simp only [hy0, ↓reduceIte] at h1
      have hb01 : bBot word x.val = 0 ∨ bBot word x.val = 1 := by dsimp only [bBot]; split_ifs <;> omega
      have hm0 : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
      rcases hb01 with h0 | h0 <;> rw [h0] at h1 <;> constructor <;> linarith
    · by_cases hyd : y.val = d
      · rw [if_neg hy0, if_pos hyd, if_neg hy0, if_pos hyd] at h1
        have hb01 : bTop d word x.val = 0 ∨ bTop d word x.val = 1 := by dsimp only [bTop]; split_ifs <;> omega
        have hm0 : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
        rcases hb01 with h0 | h0 <;> rw [h0] at h1 <;> constructor <;> linarith
      · simp only [hy0, hyd, ↓reduceIte] at h1; dsimp only [p] at h1; rw [if_pos hm] at h1; exact h1
  · intro x y hm
    have h1 := hglu (Sum.inr (Sum.inl (x, y))); dsimp only [lo, hi] at h1
    by_cases hxd : x.val = d
    · simp only [hxd, ↓reduceIte] at h1
      have hb01 : bRight d word y.val = 0 ∨ bRight d word y.val = 1 := by dsimp only [bRight]; split_ifs <;> omega
      have hm0 : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
      rcases hb01 with h0 | h0 <;> rw [h0] at h1 <;> constructor <;> linarith
    · by_cases hx0 : x.val = 0
      · rw [if_neg hxd, if_pos hx0, if_neg hxd, if_pos hx0] at h1
        have hb01 : bLeft d word y.val = 0 ∨ bLeft d word y.val = 1 := by dsimp only [bLeft]; split_ifs <;> omega
        have hm0 : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
        rcases hb01 with h0 | h0 <;> rw [h0] at h1 <;> constructor <;> linarith
      · simp only [hxd, hx0, ↓reduceIte] at h1; dsimp only [p] at h1; rw [if_pos hm] at h1; exact h1
  · intro x
    have h1 := hglu (Sum.inl (x, ⟨0, Nat.succ_pos d⟩)); dsimp only [lo, hi] at h1; simp only [↓reduceIte] at h1
    have h2 := hglu (Sum.inl (x, ⟨d, Nat.lt_succ_self d⟩)); dsimp only [lo, hi] at h2
    have hdne : d ≠ 0 := by dsimp only [d]; omega
    simp only [hdne, ↓reduceIte] at h2
    exact ⟨by linarith, by linarith⟩
  · intro y
    have h1 := hglu (Sum.inr (Sum.inl (⟨d, Nat.lt_succ_self d⟩, y))); dsimp only [lo, hi] at h1; simp only [↓reduceIte] at h1
    have h2 := hglu (Sum.inr (Sum.inl (⟨0, Nat.succ_pos d⟩, y))); dsimp only [lo, hi] at h2
    have hdne : (0 : Nat) ≠ d := by dsimp only [d]; omega
    simp only [hdne, ↓reduceIte] at h2
    exact ⟨by linarith, by linarith⟩
  · intro q
    have h1 := hglu (Sum.inr (Sum.inr q)); dsimp only [lo, hi] at h1; linarith

private lemma validForm_split_one {s b l : Nat} (hb : 0 < b) (hl : 0 < l)
    (word : Nat → Bool) (k : Nat) (hk : 0 < k) (circ : Fin s × Fin s → Int)
    (h : ValidForm s b l word (k + 1) circ) :
    ∃ v : Fin s × Fin s → Int,
      ValidForm s b l word 1 v ∧ ValidForm s b l word k (fun q => circ q - v q) := by
  let p := b + l
  let d := s * p + b
  rcases validForm_to_dualCirc hb hl word (k + 1) circ h with
    ⟨c, hcirc, hE, hE0, hN, hN0, hbt, hrl, hq⟩
  let lo : (Fin d × Fin (d + 1)) ⊕ (Fin (d + 1) × Fin d) ⊕ (Fin s × Fin s) → Int := fun e =>
    match e with
    | Sum.inl (x, y) =>
      if y.val = 0 then bBot word x.val
      else if y.val = d then bTop d word x.val
      else max 0 (c (Sum.inl (x, y)) - (k : Int))
    | Sum.inr (Sum.inl (x, y)) =>
      if x.val = d then bRight d word y.val
      else if x.val = 0 then bLeft d word y.val
      else max 0 (c (Sum.inr (Sum.inl (x, y))) - (k : Int))
    | Sum.inr (Sum.inr q) => circ q / ((k + 1 : Nat) : Int)
  let hi : (Fin d × Fin (d + 1)) ⊕ (Fin (d + 1) × Fin d) ⊕ (Fin s × Fin s) → Int := fun e =>
    match e with
    | Sum.inl (x, y) =>
      if y.val = 0 then bBot word x.val
      else if y.val = d then bTop d word x.val
      else min 1 (c (Sum.inl (x, y)))
    | Sum.inr (Sum.inl (x, y)) =>
      if x.val = d then bRight d word y.val
      else if x.val = 0 then bLeft d word y.val
      else min 1 (c (Sum.inr (Sum.inl (x, y))))
    | Sum.inr (Sum.inr q) => (circ q + (k : Int)) / ((k + 1 : Nat) : Int)
  have hlu : ∀ e, ((k + 1 : Nat) : Int) * lo e ≤ c e ∧ c e ≤ ((k + 1 : Nat) : Int) * hi e := by
    intro e
    cases e with
    | inl xy =>
      rcases xy with ⟨x, y⟩
      dsimp only [lo, hi]
      by_cases hy0 : y.val = 0
      · have hy_eq : y = ⟨0, Nat.succ_pos d⟩ := Fin.ext hy0; rw [hy_eq]; simp only [↓reduceIte]
        have := (hbt x).1; constructor <;> linarith
      · by_cases hyd : y.val = d
        · have hy_eq : y = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hyd; have hdne : d ≠ 0 := by dsimp only [d]; omega
          rw [hy_eq]; simp only [hdne, ↓reduceIte]
          have := (hbt x).2; constructor <;> linarith
        · simp only [hy0, hyd, ↓reduceIte]
          have hbd : 0 ≤ c (Sum.inl (x, y)) ∧ c (Sum.inl (x, y)) ≤ ((k + 1 : Nat) : Int) := by
            by_cases hm : x.val % p < b ∨ y.val % p ≤ b
            · exact hE x y hm
            · rw [hE0 x y hm]; omega
          have h1 : lo (Sum.inl (x, y)) = max 0 (c (Sum.inl (x, y)) - (k : Int)) := by
            dsimp only [lo]; simp [hy0, hyd]
          constructor
          · rcases max_cases (0 : Int) (c (Sum.inl (x, y)) - (k : Int)) with ⟨hmax, _⟩ | ⟨hmax, _⟩
            · rw [hmax]; linarith
            · rw [hmax]; push_cast at hbd ⊢; nlinarith
          · rcases min_cases (1 : Int) (c (Sum.inl (x, y))) with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · rw [hmin]; linarith
            · rw [hmin]; push_cast at hbd ⊢; nlinarith
    | inr e2 =>
      cases e2 with
      | inl xy =>
        rcases xy with ⟨x, y⟩
        dsimp only [lo, hi]
        by_cases hxd : x.val = d
        · have hx_eq : x = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hxd; rw [hx_eq]; simp only [↓reduceIte]
          have := (hrl y).1; constructor <;> linarith
        · by_cases hx0 : x.val = 0
          · have hx_eq : x = ⟨0, Nat.succ_pos d⟩ := Fin.ext hx0; have hdne : (0 : Nat) ≠ d := by dsimp only [d]; omega
            rw [hx_eq]; simp only [hdne, ↓reduceIte]
            have := (hrl y).2; constructor <;> linarith
          · simp only [hxd, hx0, ↓reduceIte]
            have hbd : 0 ≤ c (Sum.inr (Sum.inl (x, y))) ∧ c (Sum.inr (Sum.inl (x, y))) ≤ ((k + 1 : Nat) : Int) := by
              by_cases hm : y.val % p < b ∨ x.val % p ≤ b
              · exact hN x y hm
              · rw [hN0 x y hm]; omega
            constructor
            · rcases max_cases (0 : Int) (c (Sum.inr (Sum.inl (x, y))) - (k : Int)) with ⟨hmax, _⟩ | ⟨hmax, _⟩
              · rw [hmax]; linarith
              · rw [hmax]; push_cast at hbd ⊢; nlinarith
            · rcases min_cases (1 : Int) (c (Sum.inr (Sum.inl (x, y)))) with ⟨hmin, _⟩ | ⟨hmin, _⟩
              · rw [hmin]; linarith
              · rw [hmin]; push_cast at hbd ⊢; nlinarith
      | inr q =>
        dsimp only [lo, hi]; rw [hq q]
        have hd1 := Int.mul_ediv_add_emod (circ q) ((k + 1 : Nat) : Int)
        have hm1 : 0 ≤ circ q % ((k + 1 : Nat) : Int) := Int.emod_nonneg _ (by omega)
        have hd2 := Int.mul_ediv_add_emod (circ q + (k : Int)) ((k + 1 : Nat) : Int)
        have hm2 : (circ q + (k : Int)) % ((k + 1 : Nat) : Int) < ((k + 1 : Nat) : Int) :=
          Int.emod_lt_of_pos _ (by omega)
        constructor <;> omega
  rcases circ_split (dualSrc s b l) (dualDst s b l) c lo hi (k + 1) (Nat.succ_pos k) hcirc hlu with
    ⟨g, hgcirc, hglu⟩
  let v : Fin s × Fin s → Int := fun q => g (Sum.inr (Sum.inr q))
  have hdiff_circ : isCirc (dualSrc s b l) (dualDst s b l) (fun e => c e - g e) := by
    intro u
    have h1 := hcirc u; have h2 := hgcirc u
    have hrew : ∀ (P : _ → Prop) [DecidablePred P],
        (∑ e, if P e then c e - g e else 0) =
        (∑ e, if P e then c e else 0) - (∑ e, if P e then g e else 0) := by
      intro P _; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun e _ => by split_ifs <;> omega)
    rw [hrew, hrew, h1, h2]
  refine ⟨v, ?_, ?_⟩
  · refine dualCirc_to_validForm hb hl word 1 v g hgcirc ?_ ?_ ?_ ?_ (fun _ => rfl)
    · intro x y hm
      have h1 := hglu (Sum.inl (x, y)); dsimp only [lo, hi] at h1
      by_cases hy0 : y.val = 0
      · simp only [hy0, ↓reduceIte] at h1
        have : bBot word x.val = 0 ∨ bBot word x.val = 1 := by dsimp only [bBot]; split_ifs <;> omega
        omega
      · by_cases hyd : y.val = d
        · simp only [hy0, hyd, ↓reduceIte] at h1
          have : bTop d word x.val = 0 ∨ bTop d word x.val = 1 := by dsimp only [bTop]; split_ifs <;> omega
          omega
        · simp only [hy0, hyd, ↓reduceIte] at h1
          have := le_max_left (0 : Int) (c (Sum.inl (x, y)) - (k : Int))
          have := min_le_left (1 : Int) (c (Sum.inl (x, y)))
          push_cast; constructor <;> linarith
    · intro x y hm
      have h1 := hglu (Sum.inr (Sum.inl (x, y))); dsimp only [lo, hi] at h1
      by_cases hxd : x.val = d
      · simp only [hxd, ↓reduceIte] at h1
        have : bRight d word y.val = 0 ∨ bRight d word y.val = 1 := by dsimp only [bRight]; split_ifs <;> omega
        omega
      · by_cases hx0 : x.val = 0
        · simp only [hxd, hx0, ↓reduceIte] at h1
          have : bLeft d word y.val = 0 ∨ bLeft d word y.val = 1 := by dsimp only [bLeft]; split_ifs <;> omega
          omega
        · simp only [hxd, hx0, ↓reduceIte] at h1
          have := le_max_left (0 : Int) (c (Sum.inr (Sum.inl (x, y))) - (k : Int))
          have := min_le_left (1 : Int) (c (Sum.inr (Sum.inl (x, y))))
          push_cast; constructor <;> linarith
    · intro x
      have h1 := hglu (Sum.inl (x, ⟨0, Nat.succ_pos d⟩)); dsimp only [lo, hi] at h1; simp only [↓reduceIte] at h1
      have h2 := hglu (Sum.inl (x, ⟨d, Nat.lt_succ_self d⟩)); dsimp only [lo, hi] at h2
      have hdne : d ≠ 0 := by dsimp only [d]; omega
      simp only [hdne, ↓reduceIte] at h2
      push_cast; exact ⟨by linarith, by linarith⟩
    · intro y
      have h1 := hglu (Sum.inr (Sum.inl (⟨d, Nat.lt_succ_self d⟩, y))); dsimp only [lo, hi] at h1; simp only [↓reduceIte] at h1
      have h2 := hglu (Sum.inr (Sum.inl (⟨0, Nat.succ_pos d⟩, y))); dsimp only [lo, hi] at h2
      have hdne : (0 : Nat) ≠ d := by dsimp only [d]; omega
      simp only [hdne, ↓reduceIte] at h2
      push_cast; exact ⟨by linarith, by linarith⟩
  · refine dualCirc_to_validForm hb hl word k (fun q => circ q - v q) (fun e => c e - g e) hdiff_circ ?_ ?_ ?_ ?_ ?_
    · intro x y hm
      have h1 := hglu (Sum.inl (x, y)); dsimp only [lo, hi] at h1
      by_cases hy0 : y.val = 0
      · have hy_eq : y = ⟨0, Nat.succ_pos d⟩ := Fin.ext hy0; subst hy_eq
        simp only [↓reduceIte] at h1
        have hcx := (hbt x).1
        have : bBot word x.val = 0 ∨ bBot word x.val = 1 := by dsimp only [bBot]; split_ifs <;> omega
        have hk0 : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k; push_cast at hcx; rcases this with h0 | h0 <;> rw [h0] at h1 hcx <;> constructor <;> linarith
      · by_cases hyd : y.val = d
        · have hy_eq : y = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hyd; subst hy_eq
          simp only [hy0, ↓reduceIte] at h1
          have hcx := (hbt x).2
          have : bTop d word x.val = 0 ∨ bTop d word x.val = 1 := by dsimp only [bTop]; split_ifs <;> omega
          have hk0 : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k; push_cast at hcx; rcases this with h0 | h0 <;> rw [h0] at h1 hcx <;> constructor <;> linarith
        · simp only [hy0, hyd, ↓reduceIte] at h1
          have := le_max_right (0 : Int) (c (Sum.inl (x, y)) - (k : Int))
          have := min_le_right (1 : Int) (c (Sum.inl (x, y)))
          constructor <;> linarith
    · intro x y hm
      have h1 := hglu (Sum.inr (Sum.inl (x, y))); dsimp only [lo, hi] at h1
      by_cases hxd : x.val = d
      · have hx_eq : x = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hxd; subst hx_eq
        simp only [↓reduceIte] at h1
        have hcy := (hrl y).1
        have : bRight d word y.val = 0 ∨ bRight d word y.val = 1 := by dsimp only [bRight]; split_ifs <;> omega
        have hk0 : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k; push_cast at hcy; rcases this with h0 | h0 <;> rw [h0] at h1 hcy <;> constructor <;> linarith
      · by_cases hx0 : x.val = 0
        · have hx_eq : x = ⟨0, Nat.succ_pos d⟩ := Fin.ext hx0; subst hx_eq
          simp only [hxd, ↓reduceIte] at h1
          have hcy := (hrl y).2
          have : bLeft d word y.val = 0 ∨ bLeft d word y.val = 1 := by dsimp only [bLeft]; split_ifs <;> omega
          have hk0 : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k; push_cast at hcy; rcases this with h0 | h0 <;> rw [h0] at h1 hcy <;> constructor <;> linarith
        · simp only [hxd, hx0, ↓reduceIte] at h1
          have := le_max_right (0 : Int) (c (Sum.inr (Sum.inl (x, y))) - (k : Int))
          have := min_le_right (1 : Int) (c (Sum.inr (Sum.inl (x, y))))
          constructor <;> linarith
    · intro x
      have h1 := hglu (Sum.inl (x, ⟨0, Nat.succ_pos d⟩)); dsimp only [lo, hi] at h1; simp only [↓reduceIte] at h1
      have h2 := hglu (Sum.inl (x, ⟨d, Nat.lt_succ_self d⟩)); dsimp only [lo, hi] at h2
      have hdne : d ≠ 0 := by dsimp only [d]; omega
      simp only [hdne, ↓reduceIte] at h2
      have hcx := hbt x; push_cast at hcx
      exact ⟨by linarith, by linarith⟩
    · intro y
      have h1 := hglu (Sum.inr (Sum.inl (⟨d, Nat.lt_succ_self d⟩, y))); dsimp only [lo, hi] at h1; simp only [↓reduceIte] at h1
      have h2 := hglu (Sum.inr (Sum.inl (⟨0, Nat.succ_pos d⟩, y))); dsimp only [lo, hi] at h2
      have hdne : (0 : Nat) ≠ d := by dsimp only [d]; omega
      simp only [hdne, ↓reduceIte] at h2
      have hcy := hrl y; push_cast at hcy
      exact ⟨by linarith, by linarith⟩
    · intro q; dsimp only [v]; rw [hq q]

private lemma validForm_decomp {s b l : Nat} (hb : 0 < b) (hl : 0 < l)
    (word : Nat → Bool) :
    ∀ (k : Nat), 0 < k → ∀ (circ : Fin s × Fin s → Int),
      ValidForm s b l word k circ →
      ∃ v : Fin k → Fin s × Fin s → Int,
        (∀ i, ValidForm s b l word 1 (v i)) ∧ ∀ q, circ q = ∑ i : Fin k, v i q := by
  intro k
  induction k with
  | zero => intro hk; exact absurd hk (Nat.not_lt_zero 0)
  | succ k ih =>
    intro _ circ h
    cases k with
    | zero =>
      refine ⟨fun _ => circ, fun _ => h, fun q => by simp⟩
    | succ k' =>
      rcases validForm_split_one hb hl word (k' + 1) (Nat.succ_pos k') circ h with ⟨v0, hv0, hrest⟩
      rcases ih (Nat.succ_pos k') (fun q => circ q - v0 q) hrest with ⟨vrest, hvrest, hsum⟩
      let v : Fin (k' + 2) → Fin s × Fin s → Int :=
        fun i => if h0 : i.val = 0 then v0 else vrest ⟨i.val - 1, by omega⟩
      refine ⟨v, ?_, ?_⟩
      · intro i
        dsimp only [v]
        split_ifs with h0
        · exact hv0
        · exact hvrest ⟨i.val - 1, by omega⟩
      · intro q
        rw [Fin.sum_univ_succ]
        have hv0_eq : v 0 q = v0 q := by simp [v]
        have htail : (∑ i : Fin (k' + 1), v i.succ q) = ∑ i : Fin (k' + 1), vrest i q := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp [v]
        rw [hv0_eq, htail]
        have hq := hsum q
        linarith

-- =========================================================================
-- SECTION 3: Coarse-Grid Equivalence (attainable m w <-> ValidForm m (3*w))
-- =========================================================================

private def step (u v : Fin 3) : Int :=
  if (u.val + 1) % 3 = v.val then 1 else -1

private lemma step_antisymm {u v : Fin 3} (h : u ≠ v) : step u v + step v u = 0 := by
  fin_cases u <;> fin_cases v <;> simp_all [step]

private lemma step_beta_rel {u v : Fin 3} (h : u ≠ v) :
    step u v = 2 * ((step u v + 1) / 2) - 1 ∧
    0 ≤ (step u v + 1) / 2 ∧ (step u v + 1) / 2 ≤ 1 := by
  fin_cases u <;> fin_cases v <;> simp_all [step]

private lemma unit_square_zero {a b c d : Fin 3}
    (hab : a ≠ b) (hbc : b ≠ c) (hdc : d ≠ c) (had : a ≠ d) :
    step a b + step b c - step d c - step a d = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all [step]

private lemma step_of_mod3 {a b : Int} (h : b - a = 1 ∨ b - a = -1) :
    let u : Fin 3 := ⟨(a % 3).toNat, by omega⟩
    let v : Fin 3 := ⟨(b % 3).toNat, by omega⟩
    u ≠ v ∧ step u v = b - a := by
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases h with h1 | h1
  · have hb_eq : b = a + 1 := by omega
    subst hb_eq
    rcases ha with h0 | h0 | h0 <;>
    · have hb : (a + 1) % 3 = (a % 3 + 1) % 3 := by omega
      simp [step, h0, hb]
  · have hb_eq : b = a - 1 := by omega
    subst hb_eq
    rcases ha with h0 | h0 | h0 <;>
    · have hb : (a - 1) % 3 = (a % 3 + 2) % 3 := by omega
      simp [step, h0, hb]

private def formRect (fE fN : Nat → Nat → Int) (x0 y0 dx dy : Nat) : Int :=
  (∑ i ∈ Finset.range dx, (fE (x0 + i) y0 - fE (x0 + i) (y0 + dy))) +
  (∑ j ∈ Finset.range dy, (fN (x0 + dx) (y0 + j) - fN x0 (y0 + j)))

private lemma formRect_add_x (fE fN : Nat → Nat → Int) (x0 y0 dx1 dx2 dy : Nat) :
    formRect fE fN x0 y0 (dx1 + dx2) dy =
    formRect fE fN x0 y0 dx1 dy + formRect fE fN (x0 + dx1) y0 dx2 dy := by
  dsimp only [formRect]
  rw [Finset.sum_range_add]
  have hrew : ∀ i, fE (x0 + (dx1 + i)) y0 - fE (x0 + (dx1 + i)) (y0 + dy) =
      fE (x0 + dx1 + i) y0 - fE (x0 + dx1 + i) (y0 + dy) := by
    intro i; simp only [Nat.add_assoc]
  rw [Finset.sum_congr rfl (fun i _ => hrew i)]
  have hcancel :
      (∑ j ∈ Finset.range dy, (fN (x0 + dx1) (y0 + j) - fN x0 (y0 + j))) +
      (∑ j ∈ Finset.range dy, (fN (x0 + dx1 + dx2) (y0 + j) - fN (x0 + dx1) (y0 + j))) =
      ∑ j ∈ Finset.range dy, (fN (x0 + (dx1 + dx2)) (y0 + j) - fN x0 (y0 + j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => by simp only [Nat.add_assoc]; omega)
  linarith

private lemma formRect_add_y (fE fN : Nat → Nat → Int) (x0 y0 dx dy1 dy2 : Nat) :
    formRect fE fN x0 y0 dx (dy1 + dy2) =
    formRect fE fN x0 y0 dx dy1 + formRect fE fN x0 (y0 + dy1) dx dy2 := by
  dsimp only [formRect]
  rw [Finset.sum_range_add]
  have hrew : ∀ j, fN (x0 + dx) (y0 + (dy1 + j)) - fN x0 (y0 + (dy1 + j)) =
      fN (x0 + dx) (y0 + dy1 + j) - fN x0 (y0 + dy1 + j) := by
    intro j; simp only [Nat.add_assoc]
  rw [Finset.sum_congr rfl (fun j _ => hrew j)]
  have hcancel :
      (∑ i ∈ Finset.range dx, (fE (x0 + i) y0 - fE (x0 + i) (y0 + dy1))) +
      (∑ i ∈ Finset.range dx, (fE (x0 + i) (y0 + dy1) - fE (x0 + i) (y0 + dy1 + dy2))) =
      ∑ i ∈ Finset.range dx, (fE (x0 + i) y0 - fE (x0 + i) (y0 + (dy1 + dy2))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => by simp only [Nat.add_assoc]; omega)
  linarith

private lemma formRect_zero_of_unit (fE fN : Nat → Nat → Int) (x0 y0 dx dy : Nat)
    (hunit : ∀ x y, x0 ≤ x → x < x0 + dx → y0 ≤ y → y < y0 + dy →
      fE x y + fN (x + 1) y - fE x (y + 1) - fN x y = 0) :
    formRect fE fN x0 y0 dx dy = 0 := by
  induction dx generalizing x0 with
  | zero => dsimp only [formRect]; simp
  | succ dx ihx =>
    rw [formRect_add_x, ihx x0 (fun x y hx1 hx2 hy1 hy2 => hunit x y hx1 (by omega) hy1 hy2), zero_add]
    clear ihx
    induction dy generalizing y0 with
    | zero => dsimp only [formRect]; simp
    | succ dy ihy =>
      rw [formRect_add_y, ihy y0 (fun x y hx1 hx2 hy1 hy2 => hunit x y hx1 hx2 hy1 (by omega)), zero_add]
      dsimp only [formRect]
      simp only [Finset.sum_range_one, Nat.add_zero]
      have h0 := hunit (x0 + dx) (y0 + dy) (by omega) (by omega) (by omega) (by omega)
      omega

private lemma sum_range_mul_eq (g : Nat → Int) (l m : Nat) :
    (∑ i ∈ Finset.range l, ∑ j ∈ Finset.range m, g (m * i + j)) =
    ∑ t ∈ Finset.range (m * l), g t := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, ih, show m * (l + 1) = m * l + m by ring, Finset.sum_range_add]

private def sign (word : Nat → Bool) (i : Nat) : Int :=
  if word i then 1 else -1

private def attainable (s b l : Nat) (word : Nat → Bool) (k : Nat) (w : Fin s × Fin s → Int) : Prop :=
  let d := s * (b + l) + b
  let sign := sign word
  let B := k * b
  let L := k * l
  let P := B + L
  let D := k * d
  let mesh := fun (x y : Nat) => x % P ≤ B ∨ y % P ≤ B
  ∃ f : Nat → Nat → Fin 3, (f 0 0).val = 0 ∧
    (∀ x ≤ D, ∀ y ≤ D, mesh x y →
      (x < D → mesh (x + 1) y → f x y ≠ f (x + 1) y) ∧
      (y < D → mesh x (y + 1) → f x y ≠ f x (y + 1))) ∧
    (∀ i < D,
      step (f i 0) (f (i + 1) 0) = sign (i / k) ∧
      step (f D i) (f D (i + 1)) = sign (d + i / k) ∧
      step (f (D - i) D) (f (D - (i + 1)) D) = sign (2 * d + i / k) ∧
      step (f 0 (D - i)) (f 0 (D - (i + 1))) = sign (3 * d + i / k)) ∧
    ∀ q : Fin s × Fin s,
      let x := q.1.val * P + B
      let y := q.2.val * P + B
      (∑ i ∈ Finset.range L,
        (step (f (x + i) y) (f (x + i + 1) y) + step (f (x + L) (y + i)) (f (x + L) (y + i + 1)) -
         step (f (x + i) (y + L)) (f (x + i + 1) (y + L)) - step (f x (y + i)) (f x (y + i + 1)))) = 6 * w q

private lemma mul_mod_le_of_mod_lt {m p b x i : Nat} (hm : 0 < m) (hp : 0 < p)
    (hx : x % p < b) (hi : i ≤ m) :
    (m * x + i) % (m * p) ≤ m * b := by
  have hdiv := Nat.div_add_mod x p
  have hxm : m * x + i = (m * p) * (x / p) + (m * (x % p) + i) := by
    have : m * x = m * (p * (x / p) + x % p) := by rw [hdiv]
    linarith [show m * (p * (x / p) + x % p) = (m * p) * (x / p) + m * (x % p) by ring]
  have hlt_or : m * (x % p) + i ≤ m * b := by
    have h1 : x % p + 1 ≤ b := hx
    have h2 : m * (x % p + 1) ≤ m * b := Nat.mul_le_mul_left m h1
    linarith [show m * (x % p + 1) = m * (x % p) + m by ring]
  by_cases hlt : m * (x % p) + i < m * p
  · rw [hxm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]; exact hlt_or
  · have heq : m * (x % p) + i = m * p := by
      have h1 : x % p + 1 ≤ p := Nat.mod_lt x hp
      have h2 : m * (x % p + 1) ≤ m * p := Nat.mul_le_mul_left m h1
      linarith [show m * (x % p + 1) = m * (x % p) + m by ring]
    rw [hxm, heq, show (m * p) * (x / p) + m * p = (m * p) * (x / p + 1) by ring, Nat.mul_mod_right]
    exact Nat.zero_le _

private lemma mul_mod_le_of_mod_le {m p b y : Nat} (hy : y % p ≤ b) :
    (m * y) % (m * p) ≤ m * b := by
  rw [Nat.mul_mod_mul_left]
  exact Nat.mul_le_mul_left m hy

private lemma attainable_to_validForm {s b l : Nat} (hb : 0 < b) (hl : 0 < l)
    (word : Nat → Bool) (m : Nat) (hm : 0 < m) (w : Fin s × Fin s → Int)
    (h : attainable s b l word m w) :
    ValidForm s b l word m (fun q => 3 * w q) := by
  let p := b + l
  let d := s * p + b
  let B := m * b
  let L := m * l
  let P := B + L
  let D := m * d
  have hP_eq : P = m * p := by dsimp only [P, B, L, p]; ring
  have hd_eq : d = s * (b + l) + b := rfl
  have hD_eq' : D = m * (s * (b + l) + b) := rfl
  rcases h with ⟨f, hf0, hprop, hbdry, hface⟩
  change ∀ x ≤ D, ∀ y ≤ D, (x % P ≤ B ∨ y % P ≤ B) → (x < D → ((x + 1) % P ≤ B ∨ y % P ≤ B) → f x y ≠ f (x + 1) y) ∧ (y < D → (x % P ≤ B ∨ (y + 1) % P ≤ B) → f x y ≠ f x (y + 1)) at hprop
  let βE : Nat → Nat → Int := fun X Y => (step (f X Y) (f (X + 1) Y) + 1) / 2
  let βN : Nat → Nat → Int := fun X Y => (step (f X Y) (f X (Y + 1)) + 1) / 2
  let BE : Nat → Nat → Int := fun x y => ∑ i ∈ Finset.range m, βE (m * x + i) (m * y)
  let BN : Nat → Nat → Int := fun x y => ∑ j ∈ Finset.range m, βN (m * x) (m * y + j)
  have hβ_bd : ∀ u v : Fin 3, 0 ≤ (step u v + 1) / 2 ∧ (step u v + 1) / 2 ≤ 1 := by
    intro u v; fin_cases u <;> fin_cases v <;> decide
  refine ⟨BE, BN, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hmesh
    have h0 : 0 ≤ ∑ i ∈ Finset.range m, βE (m * x + i) (m * y) :=
      Finset.sum_nonneg (fun i _ => (hβ_bd _ _).1)
    have h1 : (∑ i ∈ Finset.range m, βE (m * x + i) (m * y)) ≤ ∑ _i ∈ Finset.range m, (1 : Int) :=
      Finset.sum_le_sum (fun i _ => (hβ_bd _ _).2)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h1
    exact ⟨h0, h1⟩
  · intro x hx y hy hmesh
    have h0 : 0 ≤ ∑ j ∈ Finset.range m, βN (m * x) (m * y + j) :=
      Finset.sum_nonneg (fun j _ => (hβ_bd _ _).1)
    have h1 : (∑ j ∈ Finset.range m, βN (m * x) (m * y + j)) ≤ ∑ _j ∈ Finset.range m, (1 : Int) :=
      Finset.sum_le_sum (fun j _ => (hβ_bd _ _).2)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h1
    exact ⟨h0, h1⟩
  · intro x hx
    constructor
    · dsimp only [BE, βE]
      have hterm : ∀ i ∈ Finset.range m,
          (step (f (m * x + i) (m * 0)) (f (m * x + i + 1) (m * 0)) + 1) / 2 = bBot word x := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [Nat.mul_zero]
        have hlt : m * x + i < D := by
          have : m * (x + 1) ≤ m * d := Nat.mul_le_mul_left m hx
          dsimp only [D]; linarith [show m * (x + 1) = m * x + m by ring]
        have hs := (hbdry (m * x + i) hlt).1
        have hdiv : (m * x + i) / m = x := by
          rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hi, add_zero]
        rw [hs, hdiv]
        dsimp only [bBot, sign]; cases word x <;> decide
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · dsimp only [BE, βE]
      have hterm : ∀ i ∈ Finset.range m,
          (step (f (m * x + i) (m * d)) (f (m * x + i + 1) (m * d)) + 1) / 2 = bTop d word x := by
        intro i hi
        rw [Finset.mem_range] at hi
        have hlt : m * x + i < D := by
          have : m * (x + 1) ≤ m * d := Nat.mul_le_mul_left m hx
          dsimp only [D]; linarith [show m * (x + 1) = m * x + m by ring]
        let r := D - 1 - (m * x + i)
        have hr_lt : r < D := by omega
        have hr1 : D - r = m * x + i + 1 := by omega
        have hr2 : D - (r + 1) = m * x + i := by omega
        have hs := (hbdry r hr_lt).2.2.1
        rw [hr1, hr2] at hs
        have hD_mod : D % P ≤ B := by
          rw [hP_eq]; dsimp only [D, B, d, p]
          have : (s * (b + l) + b) % (b + l) = b := by
            rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
          exact mul_mod_le_of_mod_le (by omega)
        have hne : f (m * x + i) D ≠ f (m * x + i + 1) D :=
          (hprop (m * x + i) (by omega) D le_rfl (Or.inr hD_mod)).1 hlt (Or.inr hD_mod)
        have hanti := step_antisymm hne
        have hr_div : r / m = d - 1 - x := by
          have hr_eq : r = m * (d - 1 - x) + (m - 1 - i) := by
            have h1 : m * (d - 1 - x) + m * x + m = m * d := by
              have : (d - 1 - x) + x + 1 = d := by omega
              calc m * (d - 1 - x) + m * x + m = m * ((d - 1 - x) + x + 1) := by ring
                _ = m * d := by rw [this]
            dsimp only [r, D]; omega
          rw [hr_eq, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
        have hstep_eq : step (f (m * x + i) D) (f (m * x + i + 1) D) =
            -(if word (2 * d + (d - 1 - x)) then (1 : Int) else -1) := by
          dsimp only [sign] at hs; rw [hr_div] at hs; linarith
        change (step (f (m * x + i) D) (f (m * x + i + 1) D) + 1) / 2 = bTop d word x
        rw [hstep_eq]
        dsimp only [bTop]; cases word (2 * d + (d - 1 - x)) <;> decide
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · intro y hy
    constructor
    · dsimp only [BN, βN]
      have hterm : ∀ j ∈ Finset.range m,
          (step (f (m * d) (m * y + j)) (f (m * d) (m * y + j + 1)) + 1) / 2 = bRight d word y := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hlt : m * y + j < D := by
          have : m * (y + 1) ≤ m * d := Nat.mul_le_mul_left m hy
          dsimp only [D]; linarith [show m * (y + 1) = m * y + m by ring]
        have hs := (hbdry (m * y + j) hlt).2.1
        have hdiv : (m * y + j) / m = y := by
          rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hj, add_zero]
        change (step (f D (m * y + j)) (f D (m * y + j + 1)) + 1) / 2 = bRight d word y
        rw [hs, hdiv]
        dsimp only [bRight, sign]; cases word (d + y) <;> decide
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · dsimp only [BN, βN]
      have hterm : ∀ j ∈ Finset.range m,
          (step (f (m * 0) (m * y + j)) (f (m * 0) (m * y + j + 1)) + 1) / 2 = bLeft d word y := by
        intro j hj
        rw [Finset.mem_range] at hj
        rw [Nat.mul_zero]
        have hlt : m * y + j < D := by
          have : m * (y + 1) ≤ m * d := Nat.mul_le_mul_left m hy
          dsimp only [D]; linarith [show m * (y + 1) = m * y + m by ring]
        let r := D - 1 - (m * y + j)
        have hr_lt : r < D := by omega
        have hr1 : D - r = m * y + j + 1 := by omega
        have hr2 : D - (r + 1) = m * y + j := by omega
        have hs := (hbdry r hr_lt).2.2.2
        rw [hr1, hr2] at hs
        have hne : f 0 (m * y + j) ≠ f 0 (m * y + j + 1) :=
          (hprop 0 (Nat.zero_le D) (m * y + j) (by omega) (Or.inl (by simp))).2 hlt (Or.inl (by simp))
        have hanti := step_antisymm hne
        have hr_div : r / m = d - 1 - y := by
          have hr_eq : r = m * (d - 1 - y) + (m - 1 - j) := by
            have h1 : m * (d - 1 - y) + m * y + m = m * d := by
              have : (d - 1 - y) + y + 1 = d := by omega
              calc m * (d - 1 - y) + m * y + m = m * ((d - 1 - y) + y + 1) := by ring
                _ = m * d := by rw [this]
            dsimp only [r, D]; omega
          rw [hr_eq, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
        have hstep_eq : step (f 0 (m * y + j)) (f 0 (m * y + j + 1)) =
            -(if word (3 * d + (d - 1 - y)) then (1 : Int) else -1) := by
          dsimp only [sign] at hs; rw [hr_div] at hs; linarith
        rw [hstep_eq]
        dsimp only [bLeft]; cases word (3 * d + (d - 1 - y)) <;> decide
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · intro x hx y hy hsol
    have hrect_zero : formRect (fun X Y => step (f X Y) (f (X + 1) Y))
        (fun X Y => step (f X Y) (f X (Y + 1))) (m * x) (m * y) m m = 0 := by
      apply formRect_zero_of_unit
      intro X Y hX1 hX2 hY1 hY2
      have hmesh_pt : ∀ A B', m * x ≤ A → A ≤ m * x + m → m * y ≤ B' → B' ≤ m * y + m →
          A % P ≤ B ∨ B' % P ≤ B := by
        intro A B' hA1 hA2 hB1 hB2
        rw [hP_eq]
        rcases hsol with hxlt | hylt
        · left
          have := mul_mod_le_of_mod_lt hm (by omega : 0 < p) hxlt (by omega : A - m * x ≤ m)
          rwa [show m * x + (A - m * x) = A by omega] at this
        · right
          have := mul_mod_le_of_mod_lt hm (by omega : 0 < p) hylt (by omega : B' - m * y ≤ m)
          rwa [show m * y + (B' - m * y) = B' by omega] at this
      have hXD : X + 1 ≤ D := by
        have : m * (x + 1) ≤ m * d := Nat.mul_le_mul_left m hx
        dsimp only [D]; linarith [show m * (x + 1) = m * x + m by ring]
      have hYD : Y + 1 ≤ D := by
        have : m * (y + 1) ≤ m * d := Nat.mul_le_mul_left m hy
        dsimp only [D]; linarith [show m * (y + 1) = m * y + m by ring]
      have h00 := hmesh_pt X Y (by omega) (by omega) (by omega) (by omega)
      have h10 := hmesh_pt (X + 1) Y (by omega) (by omega) (by omega) (by omega)
      have h11 := hmesh_pt (X + 1) (Y + 1) (by omega) (by omega) (by omega) (by omega)
      have h01 := hmesh_pt X (Y + 1) (by omega) (by omega) (by omega) (by omega)
      have hab : f X Y ≠ f (X + 1) Y := (hprop X (by omega) Y (by omega) h00).1 (by omega) h10
      have hbc : f (X + 1) Y ≠ f (X + 1) (Y + 1) := (hprop (X + 1) hXD Y (by omega) h10).2 (by omega) h11
      have hdc : f X (Y + 1) ≠ f (X + 1) (Y + 1) := (hprop X (by omega) (Y + 1) hYD h01).1 (by omega) h11
      have had : f X Y ≠ f X (Y + 1) := (hprop X (by omega) Y (by omega) h00).2 (by omega) h01
      exact unit_square_zero hab hbc hdc had
    have h2 : 2 * (BE x y + BN (x + 1) y - BE x (y + 1) - BN x y) =
        formRect (fun X Y => step (f X Y) (f (X + 1) Y))
          (fun X Y => step (f X Y) (f X (Y + 1))) (m * x) (m * y) m m := by
      dsimp only [BE, BN, βE, βN, formRect]
      have hmesh_pt : ∀ A B', m * x ≤ A → A ≤ m * x + m → m * y ≤ B' → B' ≤ m * y + m →
          A % P ≤ B ∨ B' % P ≤ B := by
        intro A B' hA1 hA2 hB1 hB2
        rw [hP_eq]
        rcases hsol with hxlt | hylt
        · left
          have := mul_mod_le_of_mod_lt hm (by omega : 0 < p) hxlt (by omega : A - m * x ≤ m)
          rwa [show m * x + (A - m * x) = A by omega] at this
        · right
          have := mul_mod_le_of_mod_lt hm (by omega : 0 < p) hylt (by omega : B' - m * y ≤ m)
          rwa [show m * y + (B' - m * y) = B' by omega] at this
      have hXD : m * x + m ≤ D := by
        have : m * (x + 1) ≤ m * d := Nat.mul_le_mul_left m hx
        dsimp only [D]; linarith [show m * (x + 1) = m * x + m by ring]
      have hYD : m * y + m ≤ D := by
        have : m * (y + 1) ≤ m * d := Nat.mul_le_mul_left m hy
        dsimp only [D]; linarith [show m * (y + 1) = m * y + m by ring]
      have hE_eq : ∀ i ∈ Finset.range m,
          2 * ((step (f (m * x + i) (m * y)) (f (m * x + i + 1) (m * y)) + 1) / 2) -
          2 * ((step (f (m * x + i) (m * (y + 1))) (f (m * x + i + 1) (m * (y + 1))) + 1) / 2) =
          step (f (m * x + i) (m * y)) (f (m * x + i + 1) (m * y)) -
          step (f (m * x + i) (m * y + m)) (f (m * x + i + 1) (m * y + m)) := by
        intro i hi; rw [Finset.mem_range] at hi
        rw [show m * (y + 1) = m * y + m by ring]
        have h1 := (step_beta_rel ((hprop (m * x + i) (by omega) (m * y) (by omega)
          (hmesh_pt _ _ (by omega) (by omega) le_rfl (by omega))).1 (by omega)
          (hmesh_pt _ _ (by omega) (by omega) le_rfl (by omega)))).1
        have h2' := (step_beta_rel ((hprop (m * x + i) (by omega) (m * y + m) hYD
          (hmesh_pt _ _ (by omega) (by omega) (by omega) le_rfl)).1 (by omega)
          (hmesh_pt _ _ (by omega) (by omega) (by omega) le_rfl))).1
        linarith
      have hN_eq : ∀ j ∈ Finset.range m,
          2 * ((step (f (m * (x + 1)) (m * y + j)) (f (m * (x + 1)) (m * y + j + 1)) + 1) / 2) -
          2 * ((step (f (m * x) (m * y + j)) (f (m * x) (m * y + j + 1)) + 1) / 2) =
          step (f (m * x + m) (m * y + j)) (f (m * x + m) (m * y + j + 1)) -
          step (f (m * x) (m * y + j)) (f (m * x) (m * y + j + 1)) := by
        intro j hj; rw [Finset.mem_range] at hj
        rw [show m * (x + 1) = m * x + m by ring]
        have h1 := (step_beta_rel ((hprop (m * x + m) hXD (m * y + j) (by omega)
          (hmesh_pt _ _ (by omega) le_rfl (by omega) (by omega))).2 (by omega)
          (hmesh_pt _ _ (by omega) le_rfl (by omega) (by omega)))).1
        have h2' := (step_beta_rel ((hprop (m * x) (by omega) (m * y + j) (by omega)
          (hmesh_pt _ _ le_rfl (by omega) (by omega) (by omega))).2 (by omega)
          (hmesh_pt _ _ le_rfl (by omega) (by omega) (by omega)))).1
        linarith
      have hcombE : 2 * (∑ i ∈ Finset.range m, (step (f (m * x + i) (m * y)) (f (m * x + i + 1) (m * y)) + 1) / 2) -
          2 * (∑ i ∈ Finset.range m, (step (f (m * x + i) (m * (y + 1))) (f (m * x + i + 1) (m * (y + 1))) + 1) / 2) =
          ∑ i ∈ Finset.range m, (step (f (m * x + i) (m * y)) (f (m * x + i + 1) (m * y)) -
            step (f (m * x + i) (m * y + m)) (f (m * x + i + 1) (m * y + m))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl hE_eq
      have hcombN : 2 * (∑ j ∈ Finset.range m, (step (f (m * (x + 1)) (m * y + j)) (f (m * (x + 1)) (m * y + j + 1)) + 1) / 2) -
          2 * (∑ j ∈ Finset.range m, (step (f (m * x) (m * y + j)) (f (m * x) (m * y + j + 1)) + 1) / 2) =
          ∑ j ∈ Finset.range m, (step (f (m * x + m) (m * y + j)) (f (m * x + m) (m * y + j + 1)) -
            step (f (m * x) (m * y + j)) (f (m * x) (m * y + j + 1))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl hN_eq
      linarith
    linarith
  · intro q
    have hfq := hface q
    dsimp only at hfq ⊢
    let x0 := q.1.val * p + b
    let y0 := q.2.val * p + b
    have hx0_lim : x0 + l ≤ d := hole_le_d q.1 l le_rfl
    have hy0_lim : y0 + l ≤ d := hole_le_d q.2 l le_rfl
    have hX0 : q.1.val * P + B = m * x0 := by dsimp only [P, B, x0, p]; ring
    have hY0 : q.2.val * P + B = m * y0 := by dsimp only [P, B, y0, p]; ring
    have hX0L : q.1.val * P + B + L = m * (x0 + l) := by dsimp only [P, B, L, x0, p]; ring
    have hY0L : q.2.val * P + B + L = m * (y0 + l) := by dsimp only [P, B, L, y0, p]; ring
    have h2circ : 2 * (∑ i ∈ Finset.range l,
        (BE (x0 + i) y0 + BN (x0 + l) (y0 + i) - BE (x0 + i) (y0 + l) - BN x0 (y0 + i))) =
        ∑ t ∈ Finset.range L,
          (step (f (m * x0 + t) (m * y0)) (f (m * x0 + t + 1) (m * y0)) +
           step (f (m * x0 + L) (m * y0 + t)) (f (m * x0 + L) (m * y0 + t + 1)) -
           step (f (m * x0 + t) (m * y0 + L)) (f (m * x0 + t + 1) (m * y0 + L)) -
           step (f (m * x0) (m * y0 + t)) (f (m * x0) (m * y0 + t + 1))) := by
      have hmy0_mod : (m * y0) % P ≤ B := by
        rw [hP_eq]; exact mul_mod_le_of_mod_le (by dsimp only [y0, p]; rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)])
      have hmy0l_mod : (m * (y0 + l)) % P ≤ B := by
        rw [hP_eq]; exact mul_mod_le_of_mod_le (by
          rw [show y0 + l = (q.2.val + 1) * p by dsimp only [y0, p]; ring, Nat.mul_mod_left]; exact Nat.zero_le b)
      have hmx0_mod : (m * x0) % P ≤ B := by
        rw [hP_eq]; exact mul_mod_le_of_mod_le (by dsimp only [x0, p]; rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)])
      have hmx0l_mod : (m * (x0 + l)) % P ≤ B := by
        rw [hP_eq]; exact mul_mod_le_of_mod_le (by
          rw [show x0 + l = (q.1.val + 1) * p by dsimp only [x0, p]; ring, Nat.mul_mod_left]; exact Nat.zero_le b)
      have hinner : ∀ i ∈ Finset.range l,
          2 * (BE (x0 + i) y0 + BN (x0 + l) (y0 + i) - BE (x0 + i) (y0 + l) - BN x0 (y0 + i)) =
          ∑ j ∈ Finset.range m,
            (step (f (m * x0 + (m * i + j)) (m * y0)) (f (m * x0 + (m * i + j) + 1) (m * y0)) +
             step (f (m * x0 + L) (m * y0 + (m * i + j))) (f (m * x0 + L) (m * y0 + (m * i + j) + 1)) -
             step (f (m * x0 + (m * i + j)) (m * y0 + L)) (f (m * x0 + (m * i + j) + 1) (m * y0 + L)) -
             step (f (m * x0) (m * y0 + (m * i + j))) (f (m * x0) (m * y0 + (m * i + j) + 1))) := by
        intro i hi; rw [Finset.mem_range] at hi
        dsimp only [BE, BN, βE, βN]
        have hcomb : 2 * ((∑ j ∈ Finset.range m, (step (f (m * (x0 + i) + j) (m * y0)) (f (m * (x0 + i) + j + 1) (m * y0)) + 1) / 2) +
            (∑ j ∈ Finset.range m, (step (f (m * (x0 + l)) (m * (y0 + i) + j)) (f (m * (x0 + l)) (m * (y0 + i) + j + 1)) + 1) / 2) -
            (∑ j ∈ Finset.range m, (step (f (m * (x0 + i) + j) (m * (y0 + l))) (f (m * (x0 + i) + j + 1) (m * (y0 + l))) + 1) / 2) -
            (∑ j ∈ Finset.range m, (step (f (m * x0) (m * (y0 + i) + j)) (f (m * x0) (m * (y0 + i) + j + 1)) + 1) / 2)) =
            ∑ j ∈ Finset.range m,
              (2 * ((step (f (m * (x0 + i) + j) (m * y0)) (f (m * (x0 + i) + j + 1) (m * y0)) + 1) / 2) +
               2 * ((step (f (m * (x0 + l)) (m * (y0 + i) + j)) (f (m * (x0 + l)) (m * (y0 + i) + j + 1)) + 1) / 2) -
               2 * ((step (f (m * (x0 + i) + j) (m * (y0 + l))) (f (m * (x0 + i) + j + 1) (m * (y0 + l))) + 1) / 2) -
               2 * ((step (f (m * x0) (m * (y0 + i) + j)) (f (m * x0) (m * (y0 + i) + j + 1)) + 1) / 2)) := by
          simp only [mul_sub, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        rw [hcomb]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [Finset.mem_range] at hj
        have hxD : m * (x0 + i) + j < D := by
          have : m * (x0 + l) ≤ m * d := Nat.mul_le_mul_left m hx0_lim
          have : m * (x0 + i + 1) ≤ m * (x0 + l) := Nat.mul_le_mul_left m (by omega)
          dsimp only [D]; linarith [show m * (x0 + i + 1) = m * (x0 + i) + m by ring]
        have hyD : m * (y0 + i) + j < D := by
          have : m * (y0 + l) ≤ m * d := Nat.mul_le_mul_left m hy0_lim
          have : m * (y0 + i + 1) ≤ m * (y0 + l) := Nat.mul_le_mul_left m (by omega)
          dsimp only [D]; linarith [show m * (y0 + i + 1) = m * (y0 + i) + m by ring]
        have hx0l_D : m * (x0 + l) ≤ D := Nat.mul_le_mul_left m hx0_lim
        have hy0l_D : m * (y0 + l) ≤ D := Nat.mul_le_mul_left m hy0_lim
        have h1 := (step_beta_rel ((hprop _ (by omega) _ (by omega) (Or.inr hmy0_mod)).1 hxD (Or.inr hmy0_mod))).1
        have h2 := (step_beta_rel ((hprop _ hx0l_D _ (by omega) (Or.inl hmx0l_mod)).2 hyD (Or.inl hmx0l_mod))).1
        have h3 := (step_beta_rel ((hprop _ (by omega) _ hy0l_D (Or.inr hmy0l_mod)).1 hxD (Or.inr hmy0l_mod))).1
        have h4 := (step_beta_rel ((hprop _ (by omega) _ (by omega) (Or.inl hmx0_mod)).2 hyD (Or.inl hmx0_mod))).1
        rw [show m * x0 + (m * i + j) = m * (x0 + i) + j by ring,
            show m * y0 + (m * i + j) = m * (y0 + i) + j by ring,
            show m * x0 + L = m * (x0 + l) by dsimp only [L]; ring,
            show m * y0 + L = m * (y0 + l) by dsimp only [L]; ring]
        linarith
      rw [Finset.mul_sum, Finset.sum_congr rfl hinner]
      exact sum_range_mul_eq (fun t =>
        step (f (m * x0 + t) (m * y0)) (f (m * x0 + t + 1) (m * y0)) +
        step (f (m * x0 + L) (m * y0 + t)) (f (m * x0 + L) (m * y0 + t + 1)) -
        step (f (m * x0 + t) (m * y0 + L)) (f (m * x0 + t + 1) (m * y0 + L)) -
        step (f (m * x0) (m * y0 + t)) (f (m * x0) (m * y0 + t + 1))) l m
    rw [hX0, hY0] at hfq
    change (∑ i ∈ Finset.range l,
      (BE (x0 + i) y0 + BN (x0 + l) (y0 + i) - BE (x0 + i) (y0 + l) - BN x0 (y0 + i))) = 3 * w q
    linarith

-- One-line cell subdivision potential on [0..m] x [0..m]
private def cellU (a b c d : Int) (i j : Nat) : Int :=
  min (min (min (i : Int) a + (j : Int)) (min (j : Int) d + (i : Int)))
      (min (a + min (j : Int) b) (d + min (i : Int) c))

private lemma cellU_step_x (a b c d : Int) (i j : Nat) :
    cellU a b c d (i + 1) j - cellU a b c d i j = 0 ∨
    cellU a b c d (i + 1) j - cellU a b c d i j = 1 := by
  dsimp only [cellU]; push_cast; omega

private lemma cellU_step_y (a b c d : Int) (i j : Nat) :
    cellU a b c d i (j + 1) - cellU a b c d i j = 0 ∨
    cellU a b c d i (j + 1) - cellU a b c d i j = 1 := by
  dsimp only [cellU]; push_cast; omega

private lemma cellU_bot {a b c d : Int} (habcd : a + b = d + c) (hb : 0 ≤ b) (hd : 0 ≤ d) (i : Nat) :
    cellU a b c d i 0 = min (i : Int) a := by
  dsimp only [cellU]; push_cast; omega

private lemma cellU_left {a b c d : Int} (habcd : a + b = d + c) (ha : 0 ≤ a) (hc : 0 ≤ c) (j : Nat) :
    cellU a b c d 0 j = min (j : Int) d := by
  dsimp only [cellU]; push_cast; omega

private lemma cellU_right {m : Nat} {a b c d : Int} (habcd : a + b = d + c)
    (ha : a ≤ m) (hc : c ≤ m) (j : Nat) (hj : j ≤ m) :
    cellU a b c d m j = a + min (j : Int) b := by
  dsimp only [cellU]; omega

private lemma cellU_top {m : Nat} {a b c d : Int} (habcd : a + b = d + c)
    (hb : b ≤ m) (hd : d ≤ m) (i : Nat) (hi : i ≤ m) :
    cellU a b c d i m = d + min (i : Int) c := by
  dsimp only [cellU]; omega

private lemma sum_ite_lt_eq (m : Nat) (a : Int) (ha0 : 0 ≤ a) (ham : a ≤ m) :
    (∑ i ∈ Finset.range m, if (i : Int) < a then (1 : Int) else 0) = a := by
  induction m generalizing a with
  | zero => simp; omega
  | succ m ih =>
    rw [Finset.sum_range_succ]
    by_cases htop : a = (m + 1 : Nat)
    · subst htop
      have h1 : (∑ i ∈ Finset.range m, if (i : Int) < ((m + 1 : Nat) : Int) then (1 : Int) else 0) = m := by
        have hcongr : ∀ i ∈ Finset.range m, (if (i : Int) < ((m + 1 : Nat) : Int) then (1 : Int) else 0) = 1 := by
          intro i hi; rw [Finset.mem_range] at hi; rw [if_pos (by omega)]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [h1, if_pos (by omega)]; push_cast; ring
    · have ham' : a ≤ (m : Int) := by omega
      rw [ih a ha0 ham', if_neg (by omega), add_zero]

private lemma integrate_form_to_attainable {s b l : Nat} (hb : 0 < b) (hl : 2 ≤ l)
    (word : Nat → Bool) (m : Nat) (hm : 0 < m) (w : Fin s × Fin s → Int)
    (αE αN : Nat → Nat → Int)
    (hαE_pm : ∀ X Y, αE X Y = 1 ∨ αE X Y = -1)
    (hαN_pm : ∀ X Y, αN X Y = 1 ∨ αN X Y = -1)
    (hunit_α : ∀ X < m * (s * (b + l) + b), ∀ Y < m * (s * (b + l) + b),
      (X % (m * b + m * l) < m * b ∨ Y % (m * b + m * l) < m * b) →
      αE X Y + αN (X + 1) Y - αE X (Y + 1) - αN X Y = 0)
    (hhole_α : ∀ q : Fin s × Fin s,
      formRect αE αN (q.1.val * (m * b + m * l) + m * b) (q.2.val * (m * b + m * l) + m * b) (m * l) (m * l) = 6 * w q)
    (hbdry_α : ∀ I < m * (s * (b + l) + b),
      αE I 0 = (if word (I / m) then 1 else -1) ∧
      αN (m * (s * (b + l) + b)) I = (if word ((s * (b + l) + b) + I / m) then 1 else -1) ∧
      -αE (m * (s * (b + l) + b) - (I + 1)) (m * (s * (b + l) + b)) = (if word (2 * (s * (b + l) + b) + I / m) then 1 else -1) ∧
      -αN 0 (m * (s * (b + l) + b) - (I + 1)) = (if word (3 * (s * (b + l) + b) + I / m) then 1 else -1)) :
    attainable s b l word m w := by
  let B := m * b
  let L := m * l
  let P := B + L
  let d := s * (b + l) + b
  let D := m * d
  have hD_def : D = m * (s * (b + l) + b) := rfl
  have hP_def : P = m * b + m * l := rfl
  have hB_def : B = m * b := rfl
  have hL_def : L = m * l := rfl
  have hd_def : d = s * (b + l) + b := rfl
  have hD_eq : D = s * P + B := by dsimp only [D, d, P, B, L]; ring
  have hP_pos : 0 < P := by dsimp only [P, B, L]; nlinarith
  have hL_gt1 : 1 < L := by dsimp only [L]; nlinarith
  have hP_eq : P = m * (b + l) := by dsimp only [P, B, L]; ring
  have hrect_mod3 : ∀ X ≤ D, ∀ Y ≤ D, X % P ≤ B → Y % P ≤ B →
      formRect αE αN 0 0 X Y % 3 = 0 := by
    intro X hX Y hY hXmod hYmod
    have hXdiv : (X / P) * P + X % P = X := by
      have := Nat.div_add_mod X P; have := Nat.mul_comm P (X / P); omega
    have hYdiv : (Y / P) * P + Y % P = Y := by
      have := Nat.div_add_mod Y P; have := Nat.mul_comm P (Y / P); omega
    have hX_split : formRect αE αN 0 0 X Y = formRect αE αN 0 0 ((X / P) * P) Y := by
      have h1 := formRect_add_x αE αN 0 0 ((X / P) * P) (X % P) Y
      rw [hXdiv, Nat.zero_add] at h1
      have hz : formRect αE αN ((X / P) * P) 0 (X % P) Y = 0 := by
        apply formRect_zero_of_unit
        intro a c ha1 ha2 hc1 hc2
        refine hunit_α a (by omega) c (by omega) (Or.inl ?_)
        have : a = (X / P) * P + (a - (X / P) * P) := by omega
        rw [this, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
        omega
      linarith
    have hY_split : formRect αE αN 0 0 ((X / P) * P) Y = formRect αE αN 0 0 ((X / P) * P) ((Y / P) * P) := by
      have h1 := formRect_add_y αE αN 0 0 ((X / P) * P) ((Y / P) * P) (Y % P)
      rw [hYdiv, Nat.zero_add] at h1
      have hz : formRect αE αN 0 ((Y / P) * P) ((X / P) * P) (Y % P) = 0 := by
        apply formRect_zero_of_unit
        intro a c ha1 ha2 hc1 hc2
        refine hunit_α a (by omega) c (by omega) (Or.inr ?_)
        have : c = (Y / P) * P + (c - (Y / P) * P) := by omega
        rw [this, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
        omega
      linarith
    rw [hX_split, hY_split]
    have hu_le : X / P ≤ s := by
      by_contra hgt; push Not at hgt
      have h1 : (s + 1) * P ≤ (X / P) * P := Nat.mul_le_mul_right P hgt
      have h2 : (s + 1) * P = s * P + B + L := by dsimp only [P]; ring
      omega
    have hv_le : Y / P ≤ s := by
      by_contra hgt; push Not at hgt
      have h1 : (s + 1) * P ≤ (Y / P) * P := Nat.mul_le_mul_right P hgt
      have h2 : (s + 1) * P = s * P + B + L := by dsimp only [P]; ring
      omega
    have hblock : ∀ q1 : Fin s, ∀ q2 : Fin s,
        formRect αE αN (q1.val * P) (q2.val * P) P P = 6 * w (q1, q2) := by
      intro q1 q2
      have h1 : formRect αE αN (q1.val * P) (q2.val * P) P P =
          formRect αE αN (q1.val * P) (q2.val * P) B P +
          formRect αE αN (q1.val * P + B) (q2.val * P) L P :=
        formRect_add_x αE αN (q1.val * P) (q2.val * P) B L P
      have h2 : formRect αE αN (q1.val * P + B) (q2.val * P) L P =
          formRect αE αN (q1.val * P + B) (q2.val * P) L B +
          formRect αE αN (q1.val * P + B) (q2.val * P + B) L L :=
        formRect_add_y αE αN (q1.val * P + B) (q2.val * P) L B L
      have hq1_lim : (q1.val + 1) * P ≤ s * P := Nat.mul_le_mul_right P q1.isLt
      have hq2_lim : (q2.val + 1) * P ≤ s * P := Nat.mul_le_mul_right P q2.isLt
      have hq1_eq : (q1.val + 1) * P = q1.val * P + B + L := by dsimp only [P]; ring
      have hq2_eq : (q2.val + 1) * P = q2.val * P + B + L := by dsimp only [P]; ring
      have hz1 : formRect αE αN (q1.val * P) (q2.val * P) B P = 0 := by
        apply formRect_zero_of_unit
        intro a c ha1 ha2 hc1 hc2
        refine hunit_α a (by omega) c (by omega) (Or.inl ?_)
        have : a = q1.val * P + (a - q1.val * P) := by omega
        rw [this, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]; omega
      have hz2 : formRect αE αN (q1.val * P + B) (q2.val * P) L B = 0 := by
        apply formRect_zero_of_unit
        intro a c ha1 ha2 hc1 hc2
        refine hunit_α a (by omega) c (by omega) (Or.inr ?_)
        have : c = q2.val * P + (c - q2.val * P) := by omega
        rw [this, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]; omega
      have hhole := hhole_α (q1, q2)
      linarith
    have huv : ∀ u ≤ s, ∀ v ≤ s, formRect αE αN 0 0 (u * P) (v * P) % 3 = 0 := by
      intro u hu
      induction u with
      | zero => intro v _; dsimp only [formRect]; simp
      | succ u ihu =>
        intro v hv
        rw [show (u + 1) * P = u * P + P by ring, formRect_add_x, Nat.zero_add]
        have hleft := ihu (by omega) v hv
        have hcol : formRect αE αN (u * P) 0 P (v * P) % 3 = 0 := by
          clear ihu hleft
          induction v with
          | zero => dsimp only [formRect]; simp
          | succ v ihv =>
            rw [show (v + 1) * P = v * P + P by ring, formRect_add_y, Nat.zero_add]
            have hbot := ihv (by omega)
            have htop := hblock ⟨u, by omega⟩ ⟨v, by omega⟩
            dsimp only at htop; omega
        omega
    exact huv (X / P) hu_le (Y / P) hv_le
  let pathSum : Nat → Nat → Int := fun X Y =>
    if Y % P ≤ B then (∑ j ∈ Finset.range Y, αN 0 j) + (∑ i ∈ Finset.range X, αE i Y)
    else (∑ i ∈ Finset.range X, αE i 0) + (∑ j ∈ Finset.range Y, αN X j)
  let f : Nat → Nat → Fin 3 := fun X Y => ⟨(pathSum X Y % 3).toNat, by omega⟩
  have hpath_agree : ∀ X ≤ D, ∀ Y ≤ D, X % P ≤ B → Y % P ≤ B →
      ((∑ i ∈ Finset.range X, αE i 0) + (∑ j ∈ Finset.range Y, αN X j)) % 3 =
      ((∑ j ∈ Finset.range Y, αN 0 j) + (∑ i ∈ Finset.range X, αE i Y)) % 3 := by
    intro X hX Y hY hXm hYm
    have h0 := hrect_mod3 X hX Y hY hXm hYm
    dsimp only [formRect] at h0
    simp only [Nat.zero_add, Finset.sum_sub_distrib] at h0
    omega
  have hstep_E : ∀ X < D, ∀ Y ≤ D, (X % P ≤ B ∨ Y % P ≤ B) → ((X + 1) % P ≤ B ∨ Y % P ≤ B) →
      f X Y ≠ f (X + 1) Y ∧ step (f X Y) (f (X + 1) Y) = αE X Y := by
    intro X hX Y hY hm1 hm2
    have hdiff : (pathSum (X + 1) Y - pathSum X Y) % 3 = (αE X Y) % 3 := by
      by_cases hYm : Y % P ≤ B
      · dsimp only [pathSum]; rw [if_pos hYm, if_pos hYm, Finset.sum_range_succ]; ring_nf
      · have hXm1 : X % P ≤ B := hm1.resolve_right hYm
        have hXm2 : (X + 1) % P ≤ B := hm2.resolve_right hYm
        have hXlt : X % P < B := by
          by_contra hge
          have heq : X % P = B := by omega
          have hdiv := Nat.div_add_mod X P
          have hmod1 : (X + 1) % P = B + 1 := by
            rw [show X + 1 = P * (X / P) + (B + 1) by omega, Nat.mul_add_mod,
                Nat.mod_eq_of_lt (by omega)]
          omega
        have hstrip : formRect αE αN X 0 1 Y = 0 := by
          apply formRect_zero_of_unit
          intro a c ha1 ha2 hc1 hc2
          have ha : a = X := by omega
          subst ha
          exact hunit_α a hX c (by omega) (Or.inl hXlt)
        dsimp only [formRect] at hstrip
        simp only [Finset.sum_range_one, Nat.add_zero, Nat.zero_add, Finset.sum_sub_distrib] at hstrip
        dsimp only [pathSum]
        rw [if_neg hYm, if_neg hYm, Finset.sum_range_succ]
        have : (∑ i ∈ Finset.range X, αE i 0) + αE X 0 + (∑ j ∈ Finset.range Y, αN (X + 1) j) -
            ((∑ i ∈ Finset.range X, αE i 0) + (∑ j ∈ Finset.range Y, αN X j)) = αE X Y := by linarith
        rw [this]
    have hpm := hαE_pm X Y
    have hsub := step_of_mod3 (a := pathSum X Y) (b := pathSum X Y + αE X Y) (by rcases hpm with h1 | h1 <;> omega)
    have hmod_eq : pathSum (X + 1) Y % 3 = (pathSum X Y + αE X Y) % 3 := by omega
    have hf_eq : f (X + 1) Y = ⟨((pathSum X Y + αE X Y) % 3).toNat, by omega⟩ := by
      dsimp only [f]; congr 1; rw [hmod_eq]
    rw [hf_eq]
    simpa only [add_sub_cancel_left] using hsub
  have hstep_N : ∀ X ≤ D, ∀ Y < D, (X % P ≤ B ∨ Y % P ≤ B) → (X % P ≤ B ∨ (Y + 1) % P ≤ B) →
      f X Y ≠ f X (Y + 1) ∧ step (f X Y) (f X (Y + 1)) = αN X Y := by
    intro X hX Y hY hm1 hm2
    have hdiff : (pathSum X (Y + 1) - pathSum X Y) % 3 = (αN X Y) % 3 := by
      by_cases hXm : X % P ≤ B
      · have h1 : pathSum X Y % 3 = ((∑ i ∈ Finset.range X, αE i 0) + (∑ j ∈ Finset.range Y, αN X j)) % 3 := by
          dsimp only [pathSum]
          split_ifs with hYm
          · exact (hpath_agree X hX Y (by omega) hXm hYm).symm
          · rfl
        have h2 : pathSum X (Y + 1) % 3 = ((∑ i ∈ Finset.range X, αE i 0) + (∑ j ∈ Finset.range (Y + 1), αN X j)) % 3 := by
          dsimp only [pathSum]
          split_ifs with hYm
          · exact (hpath_agree X hX (Y + 1) (by omega) hXm hYm).symm
          · rfl
        rw [Finset.sum_range_succ] at h2
        omega
      · have hYm1 : Y % P ≤ B := hm1.resolve_left hXm
        have hYm2 : (Y + 1) % P ≤ B := hm2.resolve_left hXm
        have hYlt : Y % P < B := by
          by_contra hge
          have heq : Y % P = B := by omega
          have hdiv := Nat.div_add_mod Y P
          have hmod1 : (Y + 1) % P = B + 1 := by
            rw [show Y + 1 = P * (Y / P) + (B + 1) by omega, Nat.mul_add_mod,
                Nat.mod_eq_of_lt (by omega)]
          omega
        have hstrip : formRect αE αN 0 Y X 1 = 0 := by
          apply formRect_zero_of_unit
          intro a c ha1 ha2 hc1 hc2
          have hc : c = Y := by omega
          subst hc
          exact hunit_α a (by omega) c hY (Or.inr hYlt)
        dsimp only [formRect] at hstrip
        simp only [Finset.sum_range_one, Nat.add_zero, Nat.zero_add, Finset.sum_sub_distrib] at hstrip
        dsimp only [pathSum]
        rw [if_pos hYm1, if_pos hYm2, Finset.sum_range_succ]
        have : (∑ j ∈ Finset.range Y, αN 0 j) + αN 0 Y + (∑ i ∈ Finset.range X, αE i (Y + 1)) -
            ((∑ j ∈ Finset.range Y, αN 0 j) + (∑ i ∈ Finset.range X, αE i Y)) = αN X Y := by linarith
        rw [this]
    have hpm := hαN_pm X Y
    have hsub := step_of_mod3 (a := pathSum X Y) (b := pathSum X Y + αN X Y) (by rcases hpm with h1 | h1 <;> omega)
    have hmod_eq : pathSum X (Y + 1) % 3 = (pathSum X Y + αN X Y) % 3 := by omega
    have hf_eq : f X (Y + 1) = ⟨((pathSum X Y + αN X Y) % 3).toNat, by omega⟩ := by
      dsimp only [f]; congr 1; rw [hmod_eq]
    rw [hf_eq]
    simpa only [add_sub_cancel_left] using hsub
  have hD_mod : D % P ≤ B := by
    rw [hD_eq, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · dsimp only [f, pathSum]; simp
  · intro X hX Y hY hm
    exact ⟨fun hXlt hm2 => (hstep_E X hXlt Y hY hm hm2).1,
           fun hYlt hm2 => (hstep_N X hX Y hYlt hm hm2).1⟩
  · intro I hI
    have hbI := hbdry_α I hI
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [(hstep_E I hI 0 (Nat.zero_le D) (Or.inr (by simp)) (Or.inr (by simp))).2]; exact hbI.1
    · rw [(hstep_N D le_rfl I hI (Or.inl hD_mod) (Or.inl hD_mod)).2]; exact hbI.2.1
    · let X := D - (I + 1)
      have hX1 : X + 1 = D - I := by omega
      have hXlt : X < D := by omega
      have hs := hstep_E X hXlt D le_rfl (Or.inr hD_mod) (Or.inr hD_mod)
      have hanti := step_antisymm hs.1
      rw [← hX1]
      dsimp only [sign]; linarith [hs.2, hbI.2.2.1]
    · let Y := D - (I + 1)
      have hY1 : Y + 1 = D - I := by omega
      have hYlt : Y < D := by omega
      have hs := hstep_N 0 (Nat.zero_le D) Y hYlt (Or.inl (by simp)) (Or.inl (by simp))
      have hanti := step_antisymm hs.1
      rw [← hY1]
      dsimp only [sign]; linarith [hs.2, hbI.2.2.2]
  · intro q
    have hq_α := hhole_α q
    let X0 := q.1.val * P + B
    let Y0 := q.2.val * P + B
    have hX0L : X0 + L ≤ D := by
      have : (q.1.val + 1) * P ≤ s * P := Nat.mul_le_mul_right P q.1.isLt
      have : X0 + L = (q.1.val + 1) * P := by dsimp only [X0, P]; ring
      omega
    have hY0L : Y0 + L ≤ D := by
      have : (q.2.val + 1) * P ≤ s * P := Nat.mul_le_mul_right P q.2.isLt
      have : Y0 + L = (q.2.val + 1) * P := by dsimp only [Y0, P]; ring
      omega
    have hX0_m : X0 % P ≤ B := by dsimp only [X0]; rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
    have hY0_m : Y0 % P ≤ B := by dsimp only [Y0]; rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
    have hX0L_m : (X0 + L) % P ≤ B := by
      rw [show X0 + L = (q.1.val + 1) * P by dsimp only [X0, P]; ring, Nat.mul_mod_left]; exact Nat.zero_le B
    have hY0L_m : (Y0 + L) % P ≤ B := by
      rw [show Y0 + L = (q.2.val + 1) * P by dsimp only [Y0, P]; ring, Nat.mul_mod_left]; exact Nat.zero_le B
    have hcongr : ∀ i ∈ Finset.range L,
        (step (f (X0 + i) Y0) (f (X0 + i + 1) Y0) + step (f (X0 + L) (Y0 + i)) (f (X0 + L) (Y0 + i + 1)) -
         step (f (X0 + i) (Y0 + L)) (f (X0 + i + 1) (Y0 + L)) - step (f X0 (Y0 + i)) (f X0 (Y0 + i + 1))) =
        (αE (X0 + i) Y0 - αE (X0 + i) (Y0 + L)) + (αN (X0 + L) (Y0 + i) - αN X0 (Y0 + i)) := by
      intro i hi; rw [Finset.mem_range] at hi
      rw [(hstep_E (X0 + i) (by omega) Y0 (by omega) (Or.inr hY0_m) (Or.inr hY0_m)).2,
          (hstep_N (X0 + L) hX0L (Y0 + i) (by omega) (Or.inl hX0L_m) (Or.inl hX0L_m)).2,
          (hstep_E (X0 + i) (by omega) (Y0 + L) hY0L (Or.inr hY0L_m) (Or.inr hY0L_m)).2,
          (hstep_N X0 (by omega) (Y0 + i) (by omega) (Or.inl hX0_m) (Or.inl hX0_m)).2]
      ring
    dsimp only
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib]
    exact hq_α

private lemma validForm_to_attainable {s b l : Nat} (hb : 0 < b) (hl : 2 ≤ l)
    (word : Nat → Bool) (m : Nat) (hm : 0 < m) (w : Fin s × Fin s → Int)
    (h : ValidForm s b l word m (fun q => 3 * w q)) :
    attainable s b l word m w := by
  let p := b + l
  let d := s * p + b
  let B := m * b
  let L := m * l
  let P := B + L
  let D := m * d
  have hp_def : p = b + l := rfl
  have hd_def : d = s * (b + l) + b := rfl
  have hD_def : D = m * (s * (b + l) + b) := rfl
  have hP_eq : P = m * p := by dsimp only [P, B, L, p]; ring
  rcases h with ⟨BE, BN, hE, hN, hbt, hrl, hcurl, hcirc⟩
  let βE : Nat → Nat → Int := fun X Y =>
    let x := X / m; let i := X % m; let y := Y / m; let j := Y % m
    if j = 0 then (if (i : Int) < BE x y then 1 else 0)
    else cellU (BE x y) (BN (x + 1) y) (BE x (y + 1)) (BN x y) (i + 1) j -
         cellU (BE x y) (BN (x + 1) y) (BE x (y + 1)) (BN x y) i j
  let βN : Nat → Nat → Int := fun X Y =>
    let x := X / m; let i := X % m; let y := Y / m; let j := Y % m
    if i = 0 then (if (j : Int) < BN x y then 1 else 0)
    else cellU (BE x y) (BN (x + 1) y) (BE x (y + 1)) (BN x y) i (j + 1) -
         cellU (BE x y) (BN (x + 1) y) (BE x (y + 1)) (BN x y) i j
  let αE : Nat → Nat → Int := fun X Y => 2 * βE X Y - 1
  let αN : Nat → Nat → Int := fun X Y => 2 * βN X Y - 1
  have hβE_01 : ∀ X Y, βE X Y = 0 ∨ βE X Y = 1 := by
    intro X Y; dsimp only [βE]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact cellU_step_x _ _ _ _ _ _
  have hβN_01 : ∀ X Y, βN X Y = 0 ∨ βN X Y = 1 := by
    intro X Y; dsimp only [βN]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact cellU_step_y _ _ _ _ _ _
  have hαE_pm : ∀ X Y, αE X Y = 1 ∨ αE X Y = -1 := by
    intro X Y; dsimp only [αE]; rcases hβE_01 X Y with h0 | h0 <;> rw [h0] <;> omega
  have hαN_pm : ∀ X Y, αN X Y = 1 ∨ αN X Y = -1 := by
    intro X Y; dsimp only [αN]; rcases hβN_01 X Y with h0 | h0 <;> rw [h0] <;> omega
  refine integrate_form_to_attainable hb hl word m hm w αE αN hαE_pm hαN_pm ?_ ?_ ?_
  · intro X hX Y hY hsol
    let x := X / m; let i := X % m; let y := Y / m; let j := Y % m
    have hx_lt : x < d := Nat.div_lt_of_lt_mul hX
    have hy_lt : y < d := Nat.div_lt_of_lt_mul hY
    have hi_lt : i < m := Nat.mod_lt X hm
    have hj_lt : j < m := Nat.mod_lt Y hm
    have hsol1 : x % p < b ∨ y % p < b := by
      have hsol' : X % (m * p) < m * b ∨ Y % (m * p) < m * b := by rwa [← hP_eq]
      rcases hsol' with hx1 | hy1
      · left
        have hXmod : X % (m * p) = m * (x % p) + i := by
          have h1 := Nat.div_add_mod X m
          have h2 := Nat.div_add_mod x p
          have h3 : X = (m * p) * (x / p) + (m * (x % p) + i) := by
            have hmx : m * x = m * (p * (x / p) + x % p) := by rw [h2]
            have hmx2 : m * (p * (x / p) + x % p) = (m * p) * (x / p) + m * (x % p) := by ring
            have h1' : m * x + i = X := h1
            linarith
          have hlt : m * (x % p) + i < m * p := by
            have : x % p + 1 ≤ p := Nat.mod_lt x (by omega)
            have : m * (x % p + 1) ≤ m * p := Nat.mul_le_mul_left m this
            linarith [show m * (x % p + 1) = m * (x % p) + m by ring]
          rw [h3, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        have : m * (x % p) < m * b := by omega
        exact Nat.lt_of_mul_lt_mul_left this
      · right
        have hYmod : Y % (m * p) = m * (y % p) + j := by
          have h1 := Nat.div_add_mod Y m
          have h2 := Nat.div_add_mod y p
          have h3 : Y = (m * p) * (y / p) + (m * (y % p) + j) := by
            have hmy : m * y = m * (p * (y / p) + y % p) := by rw [h2]
            have hmy2 : m * (p * (y / p) + y % p) = (m * p) * (y / p) + m * (y % p) := by ring
            have h1' : m * y + j = Y := h1
            linarith
          have hlt : m * (y % p) + j < m * p := by
            have : y % p + 1 ≤ p := Nat.mod_lt y (by omega)
            have : m * (y % p + 1) ≤ m * p := Nat.mul_le_mul_left m this
            linarith [show m * (y % p + 1) = m * (y % p) + m by ring]
          rw [h3, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        have : m * (y % p) < m * b := by omega
        exact Nat.lt_of_mul_lt_mul_left this
    have habcd : BE x y + BN (x + 1) y = BN x y + BE x (y + 1) := by
      have := hcurl x hx_lt y hy_lt hsol1; linarith
    have hE_xy : 0 ≤ BE x y ∧ BE x y ≤ (m : Int) :=
      hE x hx_lt y (Nat.le_of_lt hy_lt) (by rcases hsol1 with h1 | h2; exact Or.inl h1; exact Or.inr (Nat.le_of_lt h2))
    have hN_xy : 0 ≤ BN x y ∧ BN x y ≤ (m : Int) :=
      hN x (Nat.le_of_lt hx_lt) y hy_lt (by rcases hsol1 with h1 | h2; exact Or.inr (Nat.le_of_lt h1); exact Or.inl h2)
    have hE_xy1 : 0 ≤ BE x (y + 1) ∧ BE x (y + 1) ≤ (m : Int) := by
      refine hE x hx_lt (y + 1) hy_lt ?_
      rcases hsol1 with h1 | h2
      · exact Or.inl h1
      · right
        have hdiv := Nat.div_add_mod y p
        rw [show y + 1 = p * (y / p) + (y % p + 1) by omega, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (by omega)]; omega
    have hN_x1y : 0 ≤ BN (x + 1) y ∧ BN (x + 1) y ≤ (m : Int) := by
      refine hN (x + 1) hx_lt y hy_lt ?_
      rcases hsol1 with h1 | h2
      · right
        have hdiv := Nat.div_add_mod x p
        rw [show x + 1 = p * (x / p) + (x % p + 1) by omega, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (by omega)]; omega
      · exact Or.inl h2
    let U := cellU (BE x y) (BN (x + 1) y) (BE x (y + 1)) (BN x y)
    have h1 : βE X Y = U (i + 1) j - U i j := by
      dsimp only [βE]
      by_cases hj0 : j = 0
      · rw [if_pos hj0]
        change (if (i : Int) < BE x y then 1 else 0) = U (i + 1) j - U i j
        rw [hj0]; dsimp only [U]
        rw [cellU_bot habcd hN_x1y.1 hN_xy.1 (i + 1), cellU_bot habcd hN_x1y.1 hN_xy.1 i]
        push_cast; omega
      · rw [if_neg hj0]
    have h2 : βN X Y = U i (j + 1) - U i j := by
      dsimp only [βN]
      by_cases hi0 : i = 0
      · rw [if_pos hi0]
        change (if (j : Int) < BN x y then 1 else 0) = U i (j + 1) - U i j
        rw [hi0]; dsimp only [U]
        rw [cellU_left habcd hE_xy.1 hE_xy1.1 (j + 1), cellU_left habcd hE_xy.1 hE_xy1.1 j]
        push_cast; omega
      · rw [if_neg hi0]
    have h3 : βN (X + 1) Y = U (i + 1) (j + 1) - U (i + 1) j := by
      by_cases hitop : i + 1 = m
      · have hX1_eq : X + 1 = m * (x + 1) := by
          have := Nat.div_add_mod X m
          have : m * (x + 1) = m * x + m := by ring
          dsimp only [x, i] at this hitop ⊢; omega
        have hdiv1 : (X + 1) / m = x + 1 := by rw [hX1_eq, Nat.mul_div_right _ hm]
        have hmod1 : (X + 1) % m = 0 := by rw [hX1_eq, Nat.mul_mod_right]
        dsimp only [βN]
        rw [hdiv1, hmod1, if_pos rfl]
        change (if (j : Int) < BN (x + 1) y then 1 else 0) = U (i + 1) (j + 1) - U (i + 1) j
        rw [hitop]; dsimp only [U]
        rw [cellU_right habcd hE_xy.2 hE_xy1.2 (j + 1) (by omega),
            cellU_right habcd hE_xy.2 hE_xy1.2 j (by omega)]
        push_cast; omega
      · have hX1_eq : X + 1 = m * x + (i + 1) := by have := Nat.div_add_mod X m; dsimp only [x, i] at this ⊢; omega
        have hdiv1 : (X + 1) / m = x := by rw [hX1_eq, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
        have hmod1 : (X + 1) % m = i + 1 := by rw [hX1_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        dsimp only [βN]; rw [hdiv1, hmod1, if_neg (by omega)]
    have h4 : βE X (Y + 1) = U (i + 1) (j + 1) - U i (j + 1) := by
      by_cases hjtop : j + 1 = m
      · have hY1_eq : Y + 1 = m * (y + 1) := by
          have := Nat.div_add_mod Y m
          have : m * (y + 1) = m * y + m := by ring
          dsimp only [y, j] at this hjtop ⊢; omega
        have hdiv1 : (Y + 1) / m = y + 1 := by rw [hY1_eq, Nat.mul_div_right _ hm]
        have hmod1 : (Y + 1) % m = 0 := by rw [hY1_eq, Nat.mul_mod_right]
        dsimp only [βE]
        rw [hdiv1, hmod1, if_pos rfl]
        change (if (i : Int) < BE x (y + 1) then 1 else 0) = U (i + 1) (j + 1) - U i (j + 1)
        rw [hjtop]; dsimp only [U]
        rw [cellU_top habcd hN_x1y.2 hN_xy.2 (i + 1) (by omega),
            cellU_top habcd hN_x1y.2 hN_xy.2 i (by omega)]
        push_cast; omega
      · have hY1_eq : Y + 1 = m * y + (j + 1) := by have := Nat.div_add_mod Y m; dsimp only [y, j] at this ⊢; omega
        have hdiv1 : (Y + 1) / m = y := by rw [hY1_eq, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
        have hmod1 : (Y + 1) % m = j + 1 := by rw [hY1_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        dsimp only [βE]; rw [hdiv1, hmod1, if_neg (by omega)]
    dsimp only [αE, αN]; linarith
  · intro q
    let x0 := q.1.val * p + b
    let y0 := q.2.val * p + b
    have hx0_lim : x0 + l ≤ d := hole_le_d q.1 l le_rfl
    have hy0_lim : y0 + l ≤ d := hole_le_d q.2 l le_rfl
    have hX0 : q.1.val * (m * b + m * l) + m * b = m * x0 := by dsimp only [x0, p]; ring
    have hY0 : q.2.val * (m * b + m * l) + m * b = m * y0 := by dsimp only [y0, p]; ring
    have hsumE : ∀ y' ≤ d, y' % p ≤ b →
        (∑ t ∈ Finset.range L, βE (m * x0 + t) (m * y')) = ∑ i ∈ Finset.range l, BE (x0 + i) y' := by
      intro y' hy' hmy'
      rw [show L = m * l from rfl, ← sum_range_mul_eq]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      have hterm : ∀ j ∈ Finset.range m,
          βE (m * x0 + (m * i + j)) (m * y') = if (j : Int) < BE (x0 + i) y' then 1 else 0 := by
        intro j hj; rw [Finset.mem_range] at hj
        dsimp only [βE]
        rw [Nat.mul_mod_right, if_pos rfl, Nat.mul_div_right _ hm]
        have h1 : m * x0 + (m * i + j) = m * (x0 + i) + j := by ring
        rw [h1, Nat.mul_add_div hm, Nat.div_eq_of_lt hj, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      rw [Finset.sum_congr rfl hterm]
      have hbd := hE (x0 + i) (by dsimp only [d, x0, p] at hx0_lim ⊢; omega) y' hy' (Or.inr hmy')
      exact sum_ite_lt_eq m (BE (x0 + i) y') hbd.1 hbd.2
    have hsumN : ∀ x' ≤ d, x' % p ≤ b →
        (∑ t ∈ Finset.range L, βN (m * x') (m * y0 + t)) = ∑ i ∈ Finset.range l, BN x' (y0 + i) := by
      intro x' hx' hmx'
      rw [show L = m * l from rfl, ← sum_range_mul_eq]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      have hterm : ∀ j ∈ Finset.range m,
          βN (m * x') (m * y0 + (m * i + j)) = if (j : Int) < BN x' (y0 + i) then 1 else 0 := by
        intro j hj; rw [Finset.mem_range] at hj
        dsimp only [βN]
        rw [Nat.mul_mod_right, if_pos rfl, Nat.mul_div_right _ hm]
        have h1 : m * y0 + (m * i + j) = m * (y0 + i) + j := by ring
        rw [h1, Nat.mul_add_div hm, Nat.div_eq_of_lt hj, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      rw [Finset.sum_congr rfl hterm]
      have hbd := hN x' hx' (y0 + i) (by dsimp only [d, y0, p] at hy0_lim ⊢; omega) (Or.inr hmx')
      exact sum_ite_lt_eq m (BN x' (y0 + i)) hbd.1 hbd.2
    have hmy0 : y0 % p ≤ b := by dsimp only [y0, p]; rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
    have hmy0l : (y0 + l) % p ≤ b := by
      rw [show y0 + l = (q.2.val + 1) * p by dsimp only [y0, p]; ring, Nat.mul_mod_left]; exact Nat.zero_le b
    have hmx0 : x0 % p ≤ b := by dsimp only [x0, p]; rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
    have hmx0l : (x0 + l) % p ≤ b := by
      rw [show x0 + l = (q.1.val + 1) * p by dsimp only [x0, p]; ring, Nat.mul_mod_left]; exact Nat.zero_le b
    rw [hX0, hY0]
    dsimp only [formRect, αE, αN]
    rw [show m * x0 + m * l = m * (x0 + l) by ring,
        show m * y0 + m * l = m * (y0 + l) by ring]
    have hsub1 : (∑ i ∈ Finset.range L, ((2 * βE (m * x0 + i) (m * y0) - 1) - (2 * βE (m * x0 + i) (m * (y0 + l)) - 1))) =
        2 * ((∑ i ∈ Finset.range L, βE (m * x0 + i) (m * y0)) - (∑ i ∈ Finset.range L, βE (m * x0 + i) (m * (y0 + l)))) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    have hsub2 : (∑ j ∈ Finset.range L, ((2 * βN (m * (x0 + l)) (m * y0 + j) - 1) - (2 * βN (m * x0) (m * y0 + j) - 1))) =
        2 * ((∑ j ∈ Finset.range L, βN (m * (x0 + l)) (m * y0 + j)) - (∑ j ∈ Finset.range L, βN (m * x0) (m * y0 + j))) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    change (∑ i ∈ Finset.range L, ((2 * βE (m * x0 + i) (m * y0) - 1) - (2 * βE (m * x0 + i) (m * (y0 + l)) - 1))) +
        (∑ j ∈ Finset.range L, ((2 * βN (m * (x0 + l)) (m * y0 + j) - 1) - (2 * βN (m * x0) (m * y0 + j) - 1))) = 6 * w q
    rw [hsub1, hsub2, hsumE y0 (by omega) hmy0, hsumE (y0 + l) hy0_lim hmy0l,
        hsumN (x0 + l) hx0_lim hmx0l, hsumN x0 (by omega) hmx0]
    have hq := hcirc q; dsimp only at hq
    have hcomb : (∑ i ∈ Finset.range l, BE (x0 + i) y0) - (∑ i ∈ Finset.range l, BE (x0 + i) (y0 + l)) +
        ((∑ i ∈ Finset.range l, BN (x0 + l) (y0 + i)) - (∑ i ∈ Finset.range l, BN x0 (y0 + i))) =
        ∑ i ∈ Finset.range l, (BE (x0 + i) y0 + BN (x0 + l) (y0 + i) - BE (x0 + i) (y0 + l) - BN x0 (y0 + i)) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
    linarith
  · intro I hI
    have hx_lt : I / m < d := Nat.div_lt_of_lt_mul hI
    have hi_lt : I % m < m := Nat.mod_lt I hm
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [αE, βE]
      rw [Nat.zero_mod, if_pos rfl, Nat.zero_div, (hbt (I / m) hx_lt).1]
      dsimp only [bBot]; rcases Bool.eq_false_or_eq_true (word (I / m)) with hw | hw <;> simp only [hw, ↓reduceIte, mul_one, mul_zero] <;> split_ifs <;> omega
    · dsimp only [αN, βN]
      rw [Nat.mul_mod_right, if_pos rfl, Nat.mul_div_right _ hm, (hrl (I / m) hx_lt).1]
      dsimp only [bRight, d, p]; rcases Bool.eq_false_or_eq_true (word (s * (b + l) + b + I / m)) with hw | hw <;> simp only [hw, ↓reduceIte, mul_one, mul_zero] <;> split_ifs <;> omega
    · let X := D - (I + 1)
      have hXlt : X < D := by dsimp only [X, D]; omega
      dsimp only [αE, βE]
      rw [Nat.mul_mod_right, if_pos rfl, Nat.mul_div_right _ hm]
      have hXdiv_lt : X / m < d := Nat.div_lt_of_lt_mul hXlt
      have hXmod_lt : X % m < m := Nat.mod_lt X hm
      change -(2 * (if ((X % m : Nat) : Int) < BE (X / m) d then (1 : Int) else 0) - 1) =
        if word (2 * d + I / m) then 1 else -1
      rw [(hbt (X / m) hXdiv_lt).2]
      have hdiv_rel : d - 1 - X / m = I / m := by
        have hIdiv := Nat.div_add_mod I m
        have hX_form : X = m * (d - 1 - I / m) + (m - 1 - I % m) := by
          have h1 : m * (d - 1 - I / m) + m * (I / m) + m = m * d := by
            have : (d - 1 - I / m) + I / m + 1 = d := by omega
            calc m * (d - 1 - I / m) + m * (I / m) + m = m * ((d - 1 - I / m) + I / m + 1) := by ring
              _ = m * d := by rw [this]
          dsimp only [X, D]; omega
        have hrem_lt : m - 1 - I % m < m := by omega
        have hXdiv : X / m = d - 1 - I / m := by
          rw [hX_form, Nat.mul_add_div hm, Nat.div_eq_of_lt hrem_lt, add_zero]
        omega
      dsimp only [bTop, d, p] at hdiv_rel ⊢
      have hword_eq : word (2 * (s * (b + l) + b) + (s * (b + l) + b - 1 - X / m)) =
          word (2 * (s * (b + l) + b) + I / m) := congrArg (fun t => word (2 * (s * (b + l) + b) + t)) hdiv_rel
      simp only [hword_eq]
      rcases Bool.eq_false_or_eq_true (word (2 * (s * (b + l) + b) + I / m)) with hw | hw <;>
        simp only [hw, ↓reduceIte, mul_one, mul_zero] <;> split_ifs <;> omega
    · let Y := D - (I + 1)
      have hYlt : Y < D := by dsimp only [Y, D]; omega
      dsimp only [αN, βN]
      rw [Nat.zero_mod, if_pos rfl, Nat.zero_div]
      have hYdiv_lt : Y / m < d := Nat.div_lt_of_lt_mul hYlt
      have hYmod_lt : Y % m < m := Nat.mod_lt Y hm
      change -(2 * (if ((Y % m : Nat) : Int) < BN 0 (Y / m) then (1 : Int) else 0) - 1) =
        if word (3 * d + I / m) then 1 else -1
      rw [(hrl (Y / m) hYdiv_lt).2]
      have hdiv_rel : d - 1 - Y / m = I / m := by
        have hIdiv := Nat.div_add_mod I m
        have hY_form : Y = m * (d - 1 - I / m) + (m - 1 - I % m) := by
          have h1 : m * (d - 1 - I / m) + m * (I / m) + m = m * d := by
            have : (d - 1 - I / m) + I / m + 1 = d := by omega
            calc m * (d - 1 - I / m) + m * (I / m) + m = m * ((d - 1 - I / m) + I / m + 1) := by ring
              _ = m * d := by rw [this]
          dsimp only [Y, D]; omega
        have hrem_lt : m - 1 - I % m < m := by omega
        have hYdiv : Y / m = d - 1 - I / m := by
          rw [hY_form, Nat.mul_add_div hm, Nat.div_eq_of_lt hrem_lt, add_zero]
        omega
      dsimp only [bLeft, d, p] at hdiv_rel ⊢
      have hword_eq : word (3 * (s * (b + l) + b) + (s * (b + l) + b - 1 - Y / m)) =
          word (3 * (s * (b + l) + b) + I / m) := congrArg (fun t => word (3 * (s * (b + l) + b) + t)) hdiv_rel
      simp only [hword_eq]
      rcases Bool.eq_false_or_eq_true (word (3 * (s * (b + l) + b) + I / m)) with hw | hw <;>
        simp only [hw, ↓reduceIte, mul_one, mul_zero] <;> split_ifs <;> omega

-- =========================================================================
-- SECTION 4: Main Theorem Assembly
-- =========================================================================

private lemma validForm_sum {s b l : Nat} {word : Nat → Bool} :
    ∀ (k : Nat) (hk : 0 < k) (v : Fin k → Fin s × Fin s → Int),
      (∀ i : Fin k, ValidForm s b l word 3 (fun q => 3 * v i q)) →
      ValidForm s b l word (3 * k) (fun q => 3 * ∑ i : Fin k, v i q) := by
  intro k
  induction k with
  | zero => intro hk; exact absurd hk (Nat.not_lt_zero 0)
  | succ k ih =>
    intro _ v hv
    cases k with
    | zero =>
      simpa using hv 0
    | succ k' =>
      have htail := ih (Nat.succ_pos k') (fun i => v i.succ) (fun i => hv i.succ)
      have hadd := validForm_add (hv 0) htail
      have hmul_eq : 3 + 3 * (k' + 1) = 3 * (k' + 2) := by ring
      have hfun_eq : (fun q => 3 * v 0 q + 3 * ∑ i : Fin (k' + 1), v i.succ q) =
          (fun q => 3 * ∑ i : Fin (k' + 2), v i q) := by
        funext q
        have hs : (∑ i : Fin (k' + 2), v i q) = v 0 q + ∑ i : Fin (k' + 1), v i.succ q :=
          Fin.sum_univ_succ (fun i => v i q)
        rw [hs]; ring
      rw [hmul_eq, hfun_eq] at hadd
      exact hadd

private lemma main_thm :
    ∀ s b l : Nat, 2 ≤ s → 0 < b → 2 ≤ l →
      ∀ word : Nat → Bool,
        ∀ k : Nat, 0 < k → ∀ z : Fin s × Fin s → Int,
          (attainable s b l word k z ↔ ∃ v : Fin k → Fin s × Fin s → Int,
            (∀ i, attainable s b l word 3 (v i)) ∧ ∀ q, 3 * z q = ∑ i, v i q) ∧
          (attainable s b l word (3 * k) z ↔ ∃ v : Fin k → Fin s × Fin s → Int,
            (∀ i, attainable s b l word 3 (v i)) ∧ ∀ q, z q = ∑ i, v i q) := by
  intro s b l hs hb hl word k hk z
  have hl0 : 0 < l := by omega
  have hpart2 : ∀ u : Fin s × Fin s → Int,
      attainable s b l word (3 * k) u ↔ ∃ v : Fin k → Fin s × Fin s → Int,
        (∀ i, attainable s b l word 3 (v i)) ∧ ∀ q, u q = ∑ i, v i q := by
    intro u
    constructor
    · intro hatt
      have hvf3k : ValidForm s b l word (3 * k) (fun q => 3 * u q) :=
        attainable_to_validForm hb hl0 word (3 * k) (by omega) u hatt
      have hvfk : ValidForm s b l word k u :=
        validForm_scale_down hb hl0 word 3 k (by omega) u hvf3k
      rcases validForm_decomp hb hl0 word k hk u hvfk with ⟨v, hv1, hvsum⟩
      refine ⟨v, fun i => ?_, hvsum⟩
      have hvf3 : ValidForm s b l word 3 (fun q => 3 * v i q) := by
        simpa using validForm_mul 3 1 (hv1 i)
      exact validForm_to_attainable hb hl word 3 (by omega) (v i) hvf3
    · rintro ⟨v, hvatt, hvsum⟩
      have hvf3 : ∀ i, ValidForm s b l word 3 (fun q => 3 * v i q) :=
        fun i => attainable_to_validForm hb hl0 word 3 (by omega) (v i) (hvatt i)
      have hvf3k := validForm_sum k hk v hvf3
      have hfun : (fun q => 3 * ∑ i : Fin k, v i q) = (fun q => 3 * u q) := by
        funext q; rw [← hvsum q]
      rw [hfun] at hvf3k
      exact validForm_to_attainable hb hl word (3 * k) (by omega) u hvf3k
  refine ⟨?_, hpart2 z⟩
  rw [← hpart2 (fun q => 3 * z q)]
  constructor
  · intro hatt
    have hvfk : ValidForm s b l word k (fun q => 3 * z q) :=
      attainable_to_validForm hb hl0 word k hk z hatt
    have hvf3k : ValidForm s b l word (3 * k) (fun q => 3 * (3 * z q)) :=
      validForm_mul 3 k hvfk
    exact validForm_to_attainable hb hl word (3 * k) (by omega) (fun q => 3 * z q) hvf3k
  · intro hatt
    have hvf3k : ValidForm s b l word (3 * k) (fun q => 3 * (3 * z q)) :=
      attainable_to_validForm hb hl0 word (3 * k) (by omega) (fun q => 3 * z q) hatt
    have hvfk : ValidForm s b l word k (fun q => 3 * z q) :=
      validForm_scale_down hb hl0 word 3 k (by omega) (fun q => 3 * z q) hvf3k
    exact validForm_to_attainable hb hl word k hk z hvfk

end PEqualNP.Outside.L_lib_2195

theorem PEqualNP.Outside.L_lib_2195 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ s b l : Nat, 2 ≤ s → 0 < b → 2 ≤ l →
      let F := Fin s × Fin s
      let C := Nat → Nat → Fin 3
      let d := s*(b+l)+b
      let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
      ∀ word : Nat → Bool,
        let sign := fun i => if word i then (1 : Int) else -1
        let attainable := fun (k : Nat) (w : F → Int) =>
          let B := k*b
          let L := k*l
          let p := B+L
          let D := k*d
          let mesh := fun (x y : Nat) => x % p ≤ B ∨ y % p ≤ B
          ∃ f : C, (f 0 0).val = 0 ∧
            (∀ x ≤ D, ∀ y ≤ D, mesh x y →
              (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
              (y < D → mesh x (y+1) → f x y ≠ f x (y+1))) ∧
            (∀ i < D,
              step (f i 0) (f (i+1) 0) = sign (i/k) ∧
              step (f D i) (f D (i+1)) = sign (d+i/k) ∧
              step (f (D-i) D) (f (D-(i+1)) D) = sign (2*d+i/k) ∧
              step (f 0 (D-i)) (f 0 (D-(i+1))) = sign (3*d+i/k)) ∧
            ∀ q : F,
              let x := q.1.val*p+B
              let y := q.2.val*p+B
              (∑ i ∈ Finset.range L,
                (step (f (x+i) y) (f (x+i+1) y) + step (f (x+L) (y+i)) (f (x+L) (y+i+1)) -
                step (f (x+i) (y+L)) (f (x+i+1) (y+L)) - step (f x (y+i)) (f x (y+i+1)))) = 6*w q
        ∀ k : Nat, 0 < k → ∀ z : F → Int,
          (attainable k z ↔ ∃ v : Fin k → F → Int,
            (∀ i, attainable 3 (v i)) ∧ ∀ q, 3*z q = ∑ i, v i q) ∧
          (attainable (3*k) z ↔ ∃ v : Fin k → F → Int,
            (∀ i, attainable 3 (v i)) ∧ ∀ q, z q = ∑ i, v i q) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro s b l hs hb hl
  dsimp only
  intro word k hk z
  have hstep_eq : ∀ u v : Fin 3,
      (if (u.val + 1) % 3 = v.val then (1 : Int) else -1) = PEqualNP.Outside.L_lib_2195.step u v := by
    intro u v
    dsimp only [PEqualNP.Outside.L_lib_2195.step]
    split_ifs <;> rfl
  have hsign_eq : ∀ i : Nat,
      (if word i then (1 : Int) else -1) = PEqualNP.Outside.L_lib_2195.sign word i := by
    intro i
    dsimp only [PEqualNP.Outside.L_lib_2195.sign]
    split_ifs <;> rfl
  have h := PEqualNP.Outside.L_lib_2195.main_thm s b l hs hb hl word k hk z
  simpa only [PEqualNP.Outside.L_lib_2195.attainable, hstep_eq, hsign_eq] using h
