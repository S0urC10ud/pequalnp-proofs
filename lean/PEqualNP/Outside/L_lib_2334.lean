import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.SplitIfs

namespace PEqualNP.Outside.L_lib_2334_aux

open Classical

-- =========================================================================
-- PART 1: Pure-Nat Cycle Rounding & Scale-k Table Decomposition
-- =========================================================================

-- Walk in bad(B) = {(i, j) | B i j % k != 0} to find a simple alternating cycle!
private lemma exists_alt_cycle {q : Nat} (E : Fin q → Fin q → Prop)
    (hne : ∃ i j, E i j)
    (hrow : ∀ i j, E i j → ∃ j', j' ≠ j ∧ E i j')
    (hcol : ∀ i j, E i j → ∃ i', i' ≠ i ∧ E i' j) :
    ∃ (L : Nat) (_hL : 2 ≤ L) (rs cs : Fin L → Fin q),
      Function.Injective rs ∧ Function.Injective cs ∧
      (∀ t : Fin L, E (rs t) (cs t)) ∧
      (∀ t : Fin L, E (rs ⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩) (cs t)) := by
  obtain ⟨r0, c0, hE0⟩ := hne
  -- Build infinite greedy alternating walk (R t, C t) with E (R t) (C t), E (R (t+1)) (C t),
  -- R (t+1) != R t, C (t+1) != C t!
  have hstep : ∀ p : Fin q × Fin q, E p.1 p.2 →
      ∃ p' : Fin q × Fin q, p'.1 ≠ p.1 ∧ p'.2 ≠ p.2 ∧ E p'.1 p.2 ∧ E p'.1 p'.2 := by
    rintro ⟨r, c⟩ hrc
    obtain ⟨r', hr', hr'c⟩ := hcol r c hrc
    obtain ⟨c', hc', hr'c'⟩ := hrow r' c hr'c
    exact ⟨⟨r', c'⟩, hr', hc', hr'c, hr'c'⟩
  -- Define sequence of pairs by Nat recursion
  let seq : Nat → {p : Fin q × Fin q // E p.1 p.2} := fun t =>
    Nat.rec ⟨⟨r0, c0⟩, hE0⟩ (fun _ cur =>
      let h := hstep cur.val cur.property
      ⟨Classical.choose h, (Classical.choose_spec h).2.2.2⟩) t
  have hseq_step : ∀ t, (seq (t + 1)).val.1 ≠ (seq t).val.1 ∧
      (seq (t + 1)).val.2 ≠ (seq t).val.2 ∧
      E (seq (t + 1)).val.1 (seq t).val.2 := by
    intro t
    have hspec := Classical.choose_spec (hstep (seq t).val (seq t).property)
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩
  let R : Nat → Fin q := fun t => (seq t).val.1
  let C : Nat → Fin q := fun t => (seq t).val.2
  have hRE : ∀ t, E (R t) (C t) := fun t => (seq t).property
  have hCE : ∀ t, E (R (t + 1)) (C t) := fun t => (hseq_step t).2.2
  have hRne : ∀ t, R (t + 1) ≠ R t := fun t => (hseq_step t).1
  have hCne : ∀ t, C (t + 1) ≠ C t := fun t => (hseq_step t).2.1
  -- Find a minimal length closed alternating walk (either R repeat or C repeat)!
  -- First, by pigeonhole on Fin (q + 1) -> Fin q, some a < b <= q has R a = R b!
  have hex_rep : ∃ d : Nat, 2 ≤ d ∧ ∃ a : Nat,
      (R (a + d) = R a) ∨ (C (a + d) = C a) := by
    have hcard : Fintype.card (Fin q) < Fintype.card (Fin (q + 1)) := by
      simp only [Fintype.card_fin]; omega
    obtain ⟨x, y, hxy, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (q + 1) => R i.val) hcard
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hgt
    · have hd2 : 2 ≤ y.val - x.val := by
        by_contra hlt2
        have : y.val = x.val + 1 := by omega
        rw [this] at heq; exact hRne x.val heq.symm
      exact ⟨y.val - x.val, hd2, x.val, Or.inl (by rw [Nat.add_sub_cancel' (le_of_lt hlt)]; exact heq.symm)⟩
    · have hd2 : 2 ≤ x.val - y.val := by
        by_contra hlt2
        have : x.val = y.val + 1 := by omega
        rw [this] at heq; exact hRne y.val heq
      exact ⟨x.val - y.val, hd2, y.val, Or.inl (by rw [Nat.add_sub_cancel' (le_of_lt hgt)]; exact heq)⟩
  -- Take minimal d >= 2 with ∃ a, R (a + d) = R a ∨ C (a + d) = C a!
  let d := Nat.find hex_rep
  have hd_spec := Nat.find_spec hex_rep
  have hd_min : ∀ d', d' < d → ¬ (2 ≤ d' ∧ ∃ a, R (a + d') = R a ∨ C (a + d') = C a) :=
    fun d' hlt => Nat.find_min hex_rep hlt
  have hd2 : 2 ≤ d := hd_spec.1
  obtain ⟨a, hrep⟩ := hd_spec.2
  -- Neither R nor C can repeat within [a, a + d - 1]!
  have hR_inj : ∀ i j : Fin d, R (a + i.val) = R (a + j.val) → i = j := by
    intro i j heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hdif : 2 ≤ j.val - i.val := by
        by_contra h1
        have : j.val = i.val + 1 := by omega
        rw [this, ← Nat.add_assoc] at heq; exact hRne (a + i.val) heq.symm
      exact hd_min (j.val - i.val) (by omega) ⟨hdif, a + i.val, Or.inl (by
        rw [Nat.add_assoc, Nat.add_sub_cancel' (le_of_lt hlt)]; exact heq.symm)⟩
    · have hdif : 2 ≤ i.val - j.val := by
        by_contra h1
        have : i.val = j.val + 1 := by omega
        rw [this, ← Nat.add_assoc] at heq; exact hRne (a + j.val) heq
      exact hd_min (i.val - j.val) (by omega) ⟨hdif, a + j.val, Or.inl (by
        rw [Nat.add_assoc, Nat.add_sub_cancel' (le_of_lt hgt)]; exact heq)⟩
  have hC_inj : ∀ i j : Fin d, C (a + i.val) = C (a + j.val) → i = j := by
    intro i j heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hdif : 2 ≤ j.val - i.val := by
        by_contra h1
        have : j.val = i.val + 1 := by omega
        rw [this, ← Nat.add_assoc] at heq; exact hCne (a + i.val) heq.symm
      exact hd_min (j.val - i.val) (by omega) ⟨hdif, a + i.val, Or.inr (by
        rw [Nat.add_assoc, Nat.add_sub_cancel' (le_of_lt hlt)]; exact heq.symm)⟩
    · have hdif : 2 ≤ i.val - j.val := by
        by_contra h1
        have : i.val = j.val + 1 := by omega
        rw [this, ← Nat.add_assoc] at heq; exact hCne (a + j.val) heq
      exact hd_min (i.val - j.val) (by omega) ⟨hdif, a + j.val, Or.inr (by
        rw [Nat.add_assoc, Nat.add_sub_cancel' (le_of_lt hgt)]; exact heq)⟩
  rcases hrep with hRa | hCa
  · refine ⟨d, hd2, fun t => R (a + t.val), fun t => C (a + t.val), hR_inj, hC_inj,
      fun t => hRE (a + t.val), fun t => ?_⟩
    by_cases hlast : t.val + 1 = d
    · have hmod : (t.val + 1) % d = 0 := by rw [hlast, Nat.mod_self]
      have had : a + d = a + t.val + 1 := by omega
      dsimp only; rw [hmod, Nat.add_zero, ← hRa, had]
      exact hCE (a + t.val)
    · have hmod : (t.val + 1) % d = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      dsimp only; rw [hmod, ← Nat.add_assoc]
      exact hCE (a + t.val)
  · -- C (a + d) = C a: shift rows by +1! rs t = R (a + 1 + t), cs t = C (a + t)
    -- Wait: E (R (a + 1 + t)) (C (a + t)) AND E (R (a + 1 + t)) (C (a + 1 + t))!
    -- Even better: reverse order or define rs t = R (a + 1 + t), cs t = C (a + 1 + t) ->
    -- E (rs t) (cs t) is hRE (a + 1 + t), and E (rs (t+1)) (cs t) is hCE (a + 1 + t) except at t = d - 1 where cs (d-1) = C (a + d) = C a and rs 0 = R (a + 1) -> hCE a!
    have hR1_inj : ∀ i j : Fin d, R (a + 1 + i.val) = R (a + 1 + j.val) → i = j := by
      intro i j heq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hdif : 2 ≤ j.val - i.val := by
          by_contra h1
          have : j.val = i.val + 1 := by omega
          rw [this, ← Nat.add_assoc] at heq; exact hRne (a + 1 + i.val) heq.symm
        exact hd_min (j.val - i.val) (by omega) ⟨hdif, a + 1 + i.val, Or.inl (by
          rw [Nat.add_assoc, Nat.add_sub_cancel' (le_of_lt hlt)]; exact heq.symm)⟩
      · have hdif : 2 ≤ i.val - j.val := by
          by_contra h1
          have : i.val = j.val + 1 := by omega
          rw [this, ← Nat.add_assoc] at heq; exact hRne (a + 1 + j.val) heq
        exact hd_min (i.val - j.val) (by omega) ⟨hdif, a + 1 + j.val, Or.inl (by
          rw [Nat.add_assoc, Nat.add_sub_cancel' (le_of_lt hgt)]; exact heq)⟩
    have hC1_inj : ∀ i j : Fin d, C (a + 1 + i.val) = C (a + 1 + j.val) → i = j := by
      intro i j heq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hdif : 2 ≤ j.val - i.val := by
          by_contra h1
          have : j.val = i.val + 1 := by omega
          rw [this, ← Nat.add_assoc] at heq; exact hCne (a + 1 + i.val) heq.symm
        exact hd_min (j.val - i.val) (by omega) ⟨hdif, a + 1 + i.val, Or.inr (by
          rw [Nat.add_assoc, Nat.add_sub_cancel' (le_of_lt hlt)]; exact heq.symm)⟩
      · have hdif : 2 ≤ i.val - j.val := by
          by_contra h1
          have : i.val = j.val + 1 := by omega
          rw [this, ← Nat.add_assoc] at heq; exact hCne (a + 1 + j.val) heq
        exact hd_min (i.val - j.val) (by omega) ⟨hdif, a + 1 + j.val, Or.inr (by
          rw [Nat.add_assoc, Nat.add_sub_cancel' (le_of_lt hgt)]; exact heq)⟩
    refine ⟨d, hd2, fun t => R (a + 1 + t.val), fun t => C (a + 1 + t.val), hR1_inj, hC1_inj,
      fun t => hRE (a + 1 + t.val), fun t => ?_⟩
    by_cases hlast : t.val + 1 = d
    · have hmod : (t.val + 1) % d = 0 := by rw [hlast, Nat.mod_self]
      dsimp only; rw [hmod, Nat.add_zero]
      have hCeq : C (a + 1 + t.val) = C a := by
        have : a + 1 + t.val = a + d := by omega
        rw [this, hCa]
      rw [hCeq]; exact hCE a
    · have hmod : (t.val + 1) % d = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      dsimp only; rw [hmod, show a + 1 + (t.val + 1) = (a + 1 + t.val) + 1 by omega]
      exact hCE (a + 1 + t.val)

-- Pure-Nat cycle rounding: extract ONE scale-1 table A <= M from scale-k table M!
private lemma extract_one {q k : Nat} (hk : 0 < k) (a b : Fin q → Nat) (M : Fin q → Fin q → Nat)
    (hrow : ∀ i, (∑ j, M i j) = k * a i)
    (hcol : ∀ j, (∑ i, M i j) = k * b j) :
    ∃ A : Fin q → Fin q → Nat,
      (∀ i, (∑ j, A i j) = a i) ∧ (∀ j, (∑ i, A i j) = b j) ∧ (∀ i j, A i j ≤ M i j) := by
  -- Strong induction on badCard B = |{(i, j) | B i j % k != 0}| for B with
  -- row sums k * a i, col sums k * b j, and B i j <= k * M i j!
  have hmain : ∀ (cnt : Nat) (B : Fin q → Fin q → Nat),
      (Finset.univ.filter (fun p : Fin q × Fin q => B p.1 p.2 % k ≠ 0)).card ≤ cnt →
      (∀ i, (∑ j, B i j) = k * a i) →
      (∀ j, (∑ i, B i j) = k * b j) →
      (∀ i j, B i j ≤ k * M i j) →
      ∃ A : Fin q → Fin q → Nat,
        (∀ i, (∑ j, A i j) = a i) ∧ (∀ j, (∑ i, A i j) = b j) ∧ (∀ i j, A i j ≤ M i j) := by
    intro cnt
    induction cnt with
    | zero =>
      intro B hcard hBr hBc hBM
      have hall0 : ∀ i j, B i j % k = 0 := by
        intro i j
        by_contra hne
        have hmem : (i, j) ∈ Finset.univ.filter (fun p : Fin q × Fin q => B p.1 p.2 % k ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        have hpos : 0 < (Finset.univ.filter (fun p : Fin q × Fin q => B p.1 p.2 % k ≠ 0)).card :=
          Finset.card_pos.mpr ⟨(i, j), hmem⟩
        omega
      refine ⟨fun i j => B i j / k, ?_, ?_, ?_⟩
      · intro i
        have h1 : k * (∑ j, B i j / k) = ∑ j, B i j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have := Nat.div_add_mod (B i j) k
          have := hall0 i j; omega
        rw [hBr i] at h1
        exact Nat.eq_of_mul_eq_mul_left hk h1
      · intro j
        have h1 : k * (∑ i, B i j / k) = ∑ i, B i j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have := Nat.div_add_mod (B i j) k
          have := hall0 i j; omega
        rw [hBc j] at h1
        exact Nat.eq_of_mul_eq_mul_left hk h1
      · intro i j
        have := hBM i j
        have := Nat.div_add_mod (B i j) k
        have := hall0 i j
        have hmul : k * (B i j / k) ≤ k * M i j := by omega
        exact Nat.le_of_mul_le_mul_left hmul hk
    | succ cnt ih =>
      intro B hcard hBr hBc hBM
      let badS := Finset.univ.filter (fun p : Fin q × Fin q => B p.1 p.2 % k ≠ 0)
      by_cases hemp : badS = ∅
      · exact ih B (by dsimp only [badS] at hemp; rw [hemp]; simp) hBr hBc hBM
      · have hne : ∃ i j, B i j % k ≠ 0 := by
          obtain ⟨⟨i, j⟩, hmem⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          exact ⟨i, j, (Finset.mem_filter.mp hmem).2⟩
        have hrow2 : ∀ i j, B i j % k ≠ 0 → ∃ j', j' ≠ j ∧ B i j' % k ≠ 0 := by
          intro i j hij
          by_contra hall
          have hzero : ∀ j', j' ≠ j → B i j' % k = 0 := by
            intro j' hne'; by_contra hne0; exact hall ⟨j', hne', hne0⟩
          have hsum_mod : (∑ j', B i j') % k = B i j % k := by
            have hsplit := Finset.add_sum_erase Finset.univ (fun j' => B i j') (Finset.mem_univ j)
            rw [← hsplit]
            have hdvd : k ∣ ∑ j' ∈ Finset.univ.erase j, B i j' := by
              apply Finset.dvd_sum
              intro j' hj'
              exact Nat.dvd_of_mod_eq_zero (hzero j' (Finset.ne_of_mem_erase hj'))
            obtain ⟨t, ht⟩ := hdvd
            rw [ht, Nat.add_mul_mod_self_left]
          rw [hBr i, Nat.mul_mod_right] at hsum_mod
          exact hij hsum_mod.symm
        have hcol2 : ∀ i j, B i j % k ≠ 0 → ∃ i', i' ≠ i ∧ B i' j % k ≠ 0 := by
          intro i j hij
          by_contra hall
          have hzero : ∀ i', i' ≠ i → B i' j % k = 0 := by
            intro i' hne'; by_contra hne0; exact hall ⟨i', hne', hne0⟩
          have hsum_mod : (∑ i', B i' j) % k = B i j % k := by
            have hsplit := Finset.add_sum_erase Finset.univ (fun i' => B i' j) (Finset.mem_univ i)
            rw [← hsplit]
            have hdvd : k ∣ ∑ i' ∈ Finset.univ.erase i, B i' j := by
              apply Finset.dvd_sum
              intro i' hi'
              exact Nat.dvd_of_mod_eq_zero (hzero i' (Finset.ne_of_mem_erase hi'))
            obtain ⟨t, ht⟩ := hdvd
            rw [ht, Nat.add_mul_mod_self_left]
          rw [hBc j, Nat.mul_mod_right] at hsum_mod
          exact hij hsum_mod.symm
        obtain ⟨L, hL, rs, cs, hrs_inj, hcs_inj, hE1, hE2⟩ :=
          exists_alt_cycle (fun i j => B i j % k ≠ 0) hne hrow2 hcol2
        let nxt : Fin L → Fin L := fun t => ⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩
        -- Choose delta = min over t of min (B (rs t) (cs t) % k) (k - B (rs (nxt t)) (cs t) % k)!
        let gap : Fin L → Nat := fun t =>
          min (B (rs t) (cs t) % k) (k - B (rs (nxt t)) (cs t) % k)
        have hgap_pos : ∀ t, 0 < gap t := by
          intro t; dsimp only [gap]
          have h1 := hE1 t; have h2 := hE2 t
          have hm2 : B (rs (nxt t)) (cs t) % k < k := Nat.mod_lt _ hk
          omega
        have hL_ne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        obtain ⟨t0, _, ht0_min⟩ := Finset.exists_min_image Finset.univ gap hL_ne
        let δ := gap t0
        have hδ_pos : 0 < δ := hgap_pos t0
        have hδ_le1 : ∀ t, δ ≤ B (rs t) (cs t) % k := fun t =>
          le_trans (ht0_min t (Finset.mem_univ t)) (Nat.min_le_left _ _)
        have hδ_le2 : ∀ t, δ ≤ k - B (rs (nxt t)) (cs t) % k := fun t =>
          le_trans (ht0_min t (Finset.mem_univ t)) (Nat.min_le_right _ _)
        -- Note: the sets {(rs t, cs t)} and {(rs (nxt t), cs t)} are disjoint!
        have hdisj_rc : ∀ t1 t2 : Fin L, (rs t1, cs t1) ≠ (rs (nxt t2), cs t2) := by
          intro t1 t2 heq
          have hc : cs t1 = cs t2 := congrArg Prod.snd heq
          have hr : rs t1 = rs (nxt t2) := congrArg Prod.fst heq
          have ht : t1 = t2 := hcs_inj hc
          have htn : t1 = nxt t2 := hrs_inj hr
          rw [ht] at htn
          have hval := congrArg Fin.val htn
          dsimp only [nxt] at hval
          have : t2.val + 1 < L ∨ t2.val + 1 = L := by omega
          rcases this with h1 | h2
          · rw [Nat.mod_eq_of_lt h1] at hval; omega
          · rw [h2, Nat.mod_self] at hval; omega
        let B' : Fin q → Fin q → Nat := fun i j =>
          if ∃ t : Fin L, rs t = i ∧ cs t = j then B i j - δ
          else if ∃ t : Fin L, rs (nxt t) = i ∧ cs t = j then B i j + δ
          else B i j
        have hB'_sub : ∀ t : Fin L, B' (rs t) (cs t) = B (rs t) (cs t) - δ := by
          intro t; dsimp only [B']; rw [if_pos ⟨t, rfl, rfl⟩]
        have hB'_add : ∀ t : Fin L, B' (rs (nxt t)) (cs t) = B (rs (nxt t)) (cs t) + δ := by
          intro t; dsimp only [B']
          have hnot : ¬ ∃ t' : Fin L, rs t' = rs (nxt t) ∧ cs t' = cs t := by
            rintro ⟨t', h1, h2⟩; exact hdisj_rc t' t (Prod.ext h1 h2)
          rw [if_neg hnot, if_pos ⟨t, rfl, rfl⟩]
        -- Row sums preserved!
        have hB'r : ∀ i, (∑ j, B' i j) = k * a i := by
          intro i
          rw [← hBr i]
          by_cases hi : ∃ t : Fin L, rs t = i
          · obtain ⟨t, rfl⟩ := hi
            let tprev : Fin L := ⟨(t.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩
            have hnxt_prev : nxt tprev = t := by
              apply Fin.ext; dsimp only [nxt, tprev]
              by_cases hz : t.val = 0
              · rw [hz, Nat.zero_add]
                have h1 : (L - 1) % L = L - 1 := Nat.mod_eq_of_lt (by omega)
                rw [h1, show L - 1 + 1 = L by omega, Nat.mod_self]
              · have : (t.val + L - 1) % L = t.val - 1 := by
                  have : t.val + L - 1 = (t.val - 1) + L := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [this, show t.val - 1 + 1 = t.val by omega, Nat.mod_eq_of_lt t.isLt]
            have hcs_ne : cs t ≠ cs tprev := by
              intro heq; have := hcs_inj heq
              have := congrArg nxt this; rw [hnxt_prev] at this
              exact hdisj_rc t t (Prod.ext (congrArg rs this.symm) rfl)
            have hother : ∀ j, j ≠ cs t → j ≠ cs tprev → B' (rs t) j = B (rs t) j := by
              intro j h1 h2; dsimp only [B']
              have hn1 : ¬ ∃ s, rs s = rs t ∧ cs s = j := by
                rintro ⟨s, hs1, hs2⟩; exact h1 (hs2.symm.trans (congrArg cs (hrs_inj hs1)))
              have hn2 : ¬ ∃ s, rs (nxt s) = rs t ∧ cs s = j := by
                rintro ⟨s, hs1, hs2⟩
                have hns : nxt s = t := hrs_inj hs1
                have hs : s = tprev := by
                  apply Fin.ext
                  have hv1 := congrArg Fin.val hns; dsimp only [nxt] at hv1
                  have hv2 := congrArg Fin.val hnxt_prev; dsimp only [nxt] at hv2
                  by_cases h1s : s.val + 1 = L <;> by_cases h2s : tprev.val + 1 = L
                  · omega
                  · rw [h1s, Nat.mod_self] at hv1; rw [Nat.mod_eq_of_lt (by omega)] at hv2; omega
                  · rw [Nat.mod_eq_of_lt (by omega)] at hv1; rw [h2s, Nat.mod_self] at hv2; omega
                  · rw [Nat.mod_eq_of_lt (by omega)] at hv1; rw [Nat.mod_eq_of_lt (by omega)] at hv2; omega
                exact h2 (hs2.symm.trans (congrArg cs hs))
              rw [if_neg hn1, if_neg hn2]
            -- Split sum at cs t and cs tprev!
            have h1 := Finset.add_sum_erase Finset.univ (fun j => B' (rs t) j) (Finset.mem_univ (cs t))
            have h2 := Finset.add_sum_erase (Finset.univ.erase (cs t)) (fun j => B' (rs t) j)
              (Finset.mem_erase.mpr ⟨hcs_ne.symm, Finset.mem_univ _⟩)
            have h3 := Finset.add_sum_erase Finset.univ (fun j => B (rs t) j) (Finset.mem_univ (cs t))
            have h4 := Finset.add_sum_erase (Finset.univ.erase (cs t)) (fun j => B (rs t) j)
              (Finset.mem_erase.mpr ⟨hcs_ne.symm, Finset.mem_univ _⟩)
            have hrest : (∑ j ∈ (Finset.univ.erase (cs t)).erase (cs tprev), B' (rs t) j) =
                (∑ j ∈ (Finset.univ.erase (cs t)).erase (cs tprev), B (rs t) j) := by
              refine Finset.sum_congr rfl (fun j hj => ?_)
              have hne2 := Finset.ne_of_mem_erase hj
              have hne1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
              exact hother j hne1 hne2
            have hsub := hB'_sub t
            have hadd : B' (rs t) (cs tprev) = B (rs t) (cs tprev) + δ := by
              rw [← hnxt_prev]; exact hB'_add tprev
            have hle : δ ≤ B (rs t) (cs t) := le_trans (hδ_le1 t) (Nat.mod_le _ _)
            omega
          · refine Finset.sum_congr rfl (fun j _ => ?_)
            dsimp only [B']
            have hn1 : ¬ ∃ t, rs t = i ∧ cs t = j := fun ⟨t, h1, _⟩ => hi ⟨t, h1⟩
            have hn2 : ¬ ∃ t, rs (nxt t) = i ∧ cs t = j := fun ⟨t, h1, _⟩ => hi ⟨nxt t, h1⟩
            rw [if_neg hn1, if_neg hn2]
        -- Col sums preserved!
        have hB'c : ∀ j, (∑ i, B' i j) = k * b j := by
          intro j
          rw [← hBc j]
          by_cases hj : ∃ t : Fin L, cs t = j
          · obtain ⟨t, rfl⟩ := hj
            have hrs_ne : rs t ≠ rs (nxt t) := fun heq => hdisj_rc t t (Prod.ext heq rfl)
            have hother : ∀ i, i ≠ rs t → i ≠ rs (nxt t) → B' i (cs t) = B i (cs t) := by
              intro i h1 h2; dsimp only [B']
              have hn1 : ¬ ∃ s, rs s = i ∧ cs s = cs t := by
                rintro ⟨s, hs1, hs2⟩; exact h1 (hs1.symm.trans (congrArg rs (hcs_inj hs2)))
              have hn2 : ¬ ∃ s, rs (nxt s) = i ∧ cs s = cs t := by
                rintro ⟨s, hs1, hs2⟩; exact h2 (hs1.symm.trans (congrArg (fun x => rs (nxt x)) (hcs_inj hs2)))
              rw [if_neg hn1, if_neg hn2]
            have h1 := Finset.add_sum_erase Finset.univ (fun i => B' i (cs t)) (Finset.mem_univ (rs t))
            have h2 := Finset.add_sum_erase (Finset.univ.erase (rs t)) (fun i => B' i (cs t))
              (Finset.mem_erase.mpr ⟨hrs_ne.symm, Finset.mem_univ _⟩)
            have h3 := Finset.add_sum_erase Finset.univ (fun i => B i (cs t)) (Finset.mem_univ (rs t))
            have h4 := Finset.add_sum_erase (Finset.univ.erase (rs t)) (fun i => B i (cs t))
              (Finset.mem_erase.mpr ⟨hrs_ne.symm, Finset.mem_univ _⟩)
            have hrest : (∑ i ∈ (Finset.univ.erase (rs t)).erase (rs (nxt t)), B' i (cs t)) =
                (∑ i ∈ (Finset.univ.erase (rs t)).erase (rs (nxt t)), B i (cs t)) := by
              refine Finset.sum_congr rfl (fun i hi => ?_)
              have hne2 := Finset.ne_of_mem_erase hi
              have hne1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
              exact hother i hne1 hne2
            have hsub := hB'_sub t
            have hadd := hB'_add t
            have hle : δ ≤ B (rs t) (cs t) := le_trans (hδ_le1 t) (Nat.mod_le _ _)
            omega
          · refine Finset.sum_congr rfl (fun i _ => ?_)
            dsimp only [B']
            have hn1 : ¬ ∃ t, rs t = i ∧ cs t = j := fun ⟨t, _, h2⟩ => hj ⟨t, h2⟩
            have hn2 : ¬ ∃ t, rs (nxt t) = i ∧ cs t = j := fun ⟨t, _, h2⟩ => hj ⟨t, h2⟩
            rw [if_neg hn1, if_neg hn2]
        -- B' i j <= k * M i j!
        have hB'M : ∀ i j, B' i j ≤ k * M i j := by
          intro i j; dsimp only [B']
          split_ifs with h1 h2
          · exact le_trans (Nat.sub_le _ _) (hBM i j)
          · obtain ⟨t, rfl, rfl⟩ := h2
            have hle := hBM (rs (nxt t)) (cs t)
            have hne0 := hE2 t
            have hdiv := Nat.div_add_mod (B (rs (nxt t)) (cs t)) k
            have hmod_lt : B (rs (nxt t)) (cs t) % k < k := Nat.mod_lt _ hk
            have hδ2 := hδ_le2 t
            -- Since B <= k * M and B % k != 0, we have k * (B / k + 1) <= k * M!
            have hq_lt : B (rs (nxt t)) (cs t) / k < M (rs (nxt t)) (cs t) := by
              by_contra hge
              have hge' : M (rs (nxt t)) (cs t) ≤ B (rs (nxt t)) (cs t) / k := by omega
              have hmul : k * M (rs (nxt t)) (cs t) ≤ k * (B (rs (nxt t)) (cs t) / k) := Nat.mul_le_mul_left k hge'
              have hpos_m : 0 < B (rs (nxt t)) (cs t) % k := Nat.pos_of_ne_zero hne0
              omega
            have hq1 : k * (B (rs (nxt t)) (cs t) / k + 1) ≤ k * M (rs (nxt t)) (cs t) :=
              Nat.mul_le_mul_left k (by omega)
            rw [Nat.mul_add, Nat.mul_one] at hq1
            omega
          · exact hBM i j
        -- badS' is a strict subset of badS!
        let badS' := Finset.univ.filter (fun p : Fin q × Fin q => B' p.1 p.2 % k ≠ 0)
        have hsub_bad : badS' ⊆ badS := by
          intro ⟨i, j⟩ hmem
          have hne' := (Finset.mem_filter.mp hmem).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp only [B'] at hne'
          split_ifs at hne' with h1 h2
          · obtain ⟨t, rfl, rfl⟩ := h1; exact hE1 t
          · obtain ⟨t, rfl, rfl⟩ := h2; exact hE2 t
          · exact hne'
        have hstrict : ∃ p ∈ badS, p ∉ badS' := by
          have hcases : δ = B (rs t0) (cs t0) % k ∨ δ = k - B (rs (nxt t0)) (cs t0) % k := by
            dsimp only [δ, gap]; exact min_choice _ _
          rcases hcases with h1 | h2
          · refine ⟨(rs t0, cs t0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE1 t0⟩, ?_⟩
            simp only [badS', Finset.mem_filter, Finset.mem_univ, true_and, not_not]
            rw [hB'_sub t0]
            have hdiv := Nat.div_add_mod (B (rs t0) (cs t0)) k
            have hsub_eq : B (rs t0) (cs t0) - δ = k * (B (rs t0) (cs t0) / k) := by omega
            rw [hsub_eq, Nat.mul_mod_right]
          · refine ⟨(rs (nxt t0), cs t0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE2 t0⟩, ?_⟩
            simp only [badS', Finset.mem_filter, Finset.mem_univ, true_and, not_not]
            rw [hB'_add t0]
            have hdiv := Nat.div_add_mod (B (rs (nxt t0)) (cs t0)) k
            have hmod_lt : B (rs (nxt t0)) (cs t0) % k < k := Nat.mod_lt _ hk
            have hadd_eq : B (rs (nxt t0)) (cs t0) + δ = k * (B (rs (nxt t0)) (cs t0) / k + 1) := by
              rw [Nat.mul_add, Nat.mul_one]; omega
            rw [hadd_eq, Nat.mul_mod_right]
        obtain ⟨p0, hp0_in, hp0_not⟩ := hstrict
        have hlt_card : badS'.card < badS.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_bad, fun heq => hp0_not (heq ▸ hp0_in)⟩)
        dsimp only [badS, badS'] at hlt_card
        exact ih B' (by omega) hB'r hB'c hB'M
  exact hmain _ M (le_refl _) hrow hcol (fun i j => by
    have : 1 * M i j ≤ k * M i j := Nat.mul_le_mul_right (M i j) hk
    omega)

-- Decompose a scale-k table M into k scale-1 tables summing to M!
private lemma decomp_table {q : Nat} (a b : Fin q → Nat) :
    ∀ (k : Nat) (M : Fin q → Fin q → Nat),
      (∀ i, (∑ j, M i j) = k * a i) →
      (∀ j, (∑ i, M i j) = k * b j) →
      ∃ A : Fin k → Fin q → Fin q → Nat,
        (∀ s i, (∑ j, A s i j) = a i) ∧
        (∀ s j, (∑ i, A s i j) = b j) ∧
        (∀ i j, (∑ s, A s i j) = M i j) := by
  intro k
  induction k with
  | zero =>
    intro M hrow _
    refine ⟨Fin.elim0, fun s => Fin.elim0 s, fun s => Fin.elim0 s, fun i j => ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hi := hrow i; simp only [Nat.zero_mul] at hi
    have hle : M i j ≤ ∑ j', M i j' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  | succ k ih =>
    intro M hrow hcol
    obtain ⟨A0, hA0r, hA0c, hA0le⟩ := extract_one (by omega) a b M hrow hcol
    let M' : Fin q → Fin q → Nat := fun i j => M i j - A0 i j
    have hM'r : ∀ i, (∑ j, M' i j) = k * a i := by
      intro i
      have hadd : (∑ j, M' i j) + (∑ j, A0 i j) = ∑ j, M i j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => Nat.sub_add_cancel (hA0le i j))
      rw [hA0r i, hrow i] at hadd
      have : (k + 1) * a i = k * a i + a i := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hM'c : ∀ j, (∑ i, M' i j) = k * b j := by
      intro j
      have hadd : (∑ i, M' i j) + (∑ i, A0 i j) = ∑ i, M i j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hA0le i j))
      rw [hA0c j, hcol j] at hadd
      have : (k + 1) * b j = k * b j + b j := by rw [Nat.add_mul, Nat.one_mul]
      omega
    obtain ⟨Arest, hRr, hRc, hRsum⟩ := ih M' hM'r hM'c
    let A : Fin (k + 1) → Fin q → Fin q → Nat := Fin.cons A0 Arest
    refine ⟨A, ?_, ?_, ?_⟩
    · intro s i
      refine Fin.cases ?_ ?_ s
      · exact hA0r i
      · intro s'; exact hRr s' i
    · intro s j
      refine Fin.cases ?_ ?_ s
      · exact hA0c j
      · intro s'; exact hRc s' j
    · intro i j
      rw [Fin.sum_univ_succ]
      change A0 i j + (∑ s : Fin k, Arest s i j) = M i j
      rw [hRsum i j]; dsimp only [M']; exact Nat.add_sub_of_le (hA0le i j)

-- =========================================================================
-- PART 2: Connected Components & (max 2 (q - 1))-Table Spanning Theorem
-- =========================================================================

private noncomputable def compClass {α : Type*} [Fintype α] (E : α → α → Prop) (x : α) : Finset α :=
  Finset.univ.filter (fun y => Relation.ReflTransGen E x y)

private noncomputable def numComps {α : Type*} [Fintype α] (E : α → α → Prop) (V : Finset α) : Nat :=
  (V.image (compClass E)).card

private lemma numComps_pos {α : Type*} [Fintype α] (E : α → α → Prop) {V : Finset α}
    {x : α} (hx : x ∈ V) : 1 ≤ numComps E V :=
  Finset.card_pos.mpr ⟨compClass E x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩

private lemma rtg_mono {α : Type*} {E1 E2 : α → α → Prop} (hle : ∀ x y, E1 x y → E2 x y)
    {x y : α} (h : Relation.ReflTransGen E1 x y) : Relation.ReflTransGen E2 x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact ih.tail (hle _ _ hab)

private lemma reach_symm {α : Type*} {E : α → α → Prop} (hsym : ∀ x y, E x y → E y x)
    {x y : α} (h : Relation.ReflTransGen E x y) : Relation.ReflTransGen E y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact (Relation.ReflTransGen.single (hsym _ _ hab)).trans ih

private lemma compClass_eq_iff {α : Type*} [Fintype α] {E : α → α → Prop}
    (hsym : ∀ x y, E x y → E y x) (x y : α) :
    compClass E x = compClass E y ↔ Relation.ReflTransGen E x y := by
  constructor
  · intro heq
    have hy : y ∈ compClass E y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    rw [← heq] at hy
    exact (Finset.mem_filter.mp hy).2
  · intro hxy
    ext z
    simp only [compClass, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hxz => (reach_symm hsym hxy).trans hxz, fun hyz => hxy.trans hyz⟩

private lemma numComps_mono {α : Type*} [Fintype α] {E1 E2 : α → α → Prop}
    (hs1 : ∀ x y, E1 x y → E1 y x) (hs2 : ∀ x y, E2 x y → E2 y x)
    (hle : ∀ x y, E1 x y → E2 x y) (V : Finset α) :
    numComps E2 V ≤ numComps E1 V := by
  unfold numComps
  let lift : Finset α → Finset α := fun C =>
    if h : ∃ x ∈ V, compClass E1 x = C then compClass E2 (Classical.choose h) else ∅
  have hmap : V.image (compClass E2) ⊆ (V.image (compClass E1)).image lift := by
    intro D hD
    obtain ⟨x, hxV, rfl⟩ := Finset.mem_image.mp hD
    refine Finset.mem_image.mpr ⟨compClass E1 x, Finset.mem_image.mpr ⟨x, hxV, rfl⟩, ?_⟩
    dsimp only [lift]
    have hex : ∃ y ∈ V, compClass E1 y = compClass E1 x := ⟨x, hxV, rfl⟩
    rw [dif_pos hex]
    have hspec := Classical.choose_spec hex
    have hr1 : Relation.ReflTransGen E1 (Classical.choose hex) x := (compClass_eq_iff hs1 _ _).mp hspec.2
    have hr2 : Relation.ReflTransGen E2 (Classical.choose hex) x := rtg_mono hle hr1
    exact (compClass_eq_iff hs2 _ _).mpr hr2
  exact le_trans (Finset.card_le_card hmap) Finset.card_image_le

private lemma numComps_lt_of_merge {α : Type*} [Fintype α] {E1 E2 : α → α → Prop}
    (hs1 : ∀ x y, E1 x y → E1 y x) (hs2 : ∀ x y, E2 x y → E2 y x)
    (hle : ∀ x y, E1 x y → E2 x y) (V : Finset α)
    {u v : α} (hu : u ∈ V) (hv : v ∈ V)
    (hn1 : ¬ Relation.ReflTransGen E1 u v) (hr2 : Relation.ReflTransGen E2 u v) :
    numComps E2 V < numComps E1 V := by
  unfold numComps
  let lift : Finset α → Finset α := fun C =>
    if h : ∃ x ∈ V, compClass E1 x = C then compClass E2 (Classical.choose h) else ∅
  have hlift_eq : ∀ x ∈ V, lift (compClass E1 x) = compClass E2 x := by
    intro x hxV; dsimp only [lift]
    have hex : ∃ y ∈ V, compClass E1 y = compClass E1 x := ⟨x, hxV, rfl⟩
    rw [dif_pos hex]
    have hspec := Classical.choose_spec hex
    exact (compClass_eq_iff hs2 _ _).mpr (rtg_mono hle ((compClass_eq_iff hs1 _ _).mp hspec.2))
  have hmap : V.image (compClass E2) ⊆ ((V.image (compClass E1)).erase (compClass E1 v)).image lift := by
    intro D hD
    obtain ⟨x, hxV, rfl⟩ := Finset.mem_image.mp hD
    by_cases hxv : compClass E1 x = compClass E1 v
    · refine Finset.mem_image.mpr ⟨compClass E1 u, ?_, ?_⟩
      · refine Finset.mem_erase.mpr ⟨fun heq => hn1 ((compClass_eq_iff hs1 u v).mp heq),
          Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩
      · rw [hlift_eq u hu]
        have hr1 : Relation.ReflTransGen E1 x v := (compClass_eq_iff hs1 x v).mp hxv
        have hrx2 : Relation.ReflTransGen E2 x v := rtg_mono hle hr1
        exact (compClass_eq_iff hs2 u x).mpr (hr2.trans (reach_symm hs2 hrx2))
    · refine Finset.mem_image.mpr ⟨compClass E1 x,
        Finset.mem_erase.mpr ⟨hxv, Finset.mem_image.mpr ⟨x, hxV, rfl⟩⟩, hlift_eq x hxV⟩
  have hle1 : (V.image (compClass E2)).card ≤ ((V.image (compClass E1)).erase (compClass E1 v)).card :=
    le_trans (Finset.card_le_card hmap) Finset.card_image_le
  have hmemv : compClass E1 v ∈ V.image (compClass E1) := Finset.mem_image.mpr ⟨v, hv, rfl⟩
  have hlt2 : ((V.image (compClass E1)).erase (compClass E1 v)).card < (V.image (compClass E1)).card :=
    Finset.card_erase_lt_of_mem hmemv
  omega

-- Bipartite relation of a Finset of tables S on Fin q ⊕ Fin q
private def bipRel {q k : Nat} (A : Fin k → Fin q → Fin q → Nat) (S : Finset (Fin k)) :
    (Fin q ⊕ Fin q) → (Fin q ⊕ Fin q) → Prop := fun x y =>
  match x, y with
  | Sum.inl i, Sum.inr j => ∃ s ∈ S, 0 < A s i j
  | Sum.inr j, Sum.inl i => ∃ s ∈ S, 0 < A s i j
  | _, _ => False

private lemma bipRel_symm {q k : Nat} (A : Fin k → Fin q → Fin q → Nat) (S : Finset (Fin k)) :
    ∀ x y, bipRel A S x y → bipRel A S y x := by
  intro x y h; cases x <;> cases y <;> exact h

private lemma bipRel_mono {q k : Nat} (A : Fin k → Fin q → Fin q → Nat) {S1 S2 : Finset (Fin k)}
    (hsub : S1 ⊆ S2) : ∀ x y, bipRel A S1 x y → bipRel A S2 x y := by
  intro x y h
  cases x <;> cases y
  · exact h
  · rcases h with ⟨s, hs, hp⟩; exact ⟨s, hsub hs, hp⟩
  · rcases h with ⟨s, hs, hp⟩; exact ⟨s, hsub hs, hp⟩
  · exact h

-- Greedy extension: given S0 ⊆ univ, extend to S ⊇ S0 with same components as univ
-- and S.card <= S0.card + (numComps S0 - numComps univ)!
private lemma greedy_extend {q k : Nat} (A : Fin k → Fin q → Fin q → Nat) (V : Finset (Fin q ⊕ Fin q))
    (hV_closed : ∀ s i j, 0 < A s i j → Sum.inl i ∈ V ∧ Sum.inr j ∈ V) :
    ∀ (diff : Nat) (S0 : Finset (Fin k)),
      numComps (bipRel A S0) V - numComps (bipRel A Finset.univ) V ≤ diff →
      ∃ S : Finset (Fin k), S0 ⊆ S ∧
        S.card ≤ S0.card + (numComps (bipRel A S0) V - numComps (bipRel A Finset.univ) V) ∧
        (∀ x ∈ V, ∀ y ∈ V, Relation.ReflTransGen (bipRel A Finset.univ) x y →
          Relation.ReflTransGen (bipRel A S) x y) := by
  intro diff
  induction diff with
  | zero =>
    intro S0 hdiff
    have hge : numComps (bipRel A Finset.univ) V ≤ numComps (bipRel A S0) V :=
      numComps_mono (bipRel_symm A S0) (bipRel_symm A Finset.univ) (bipRel_mono A (Finset.subset_univ _)) V
    have heq : numComps (bipRel A S0) V = numComps (bipRel A Finset.univ) V := by omega
    refine ⟨S0, le_refl _, by omega, fun x hx y hy hxy => ?_⟩
    by_contra hnot
    have hlt := numComps_lt_of_merge (bipRel_symm A S0) (bipRel_symm A Finset.univ)
      (bipRel_mono A (Finset.subset_univ _)) V hx hy hnot hxy
    omega
  | succ d ih =>
    intro S0 hdiff
    by_cases hdone : ∀ x ∈ V, ∀ y ∈ V, Relation.ReflTransGen (bipRel A Finset.univ) x y →
        Relation.ReflTransGen (bipRel A S0) x y
    · exact ⟨S0, le_refl _, by omega, hdone⟩
    · -- Some edge of bipRel A univ connects two vertices of V not yet connected in S0!
      have hex_edge : ∃ s : Fin k, ∃ u ∈ V, ∃ v ∈ V, bipRel A {s} u v ∧
          ¬ Relation.ReflTransGen (bipRel A S0) u v := by
        by_contra hall
        apply hdone
        intro x hx y hy hxy
        induction hxy with
        | refl => exact Relation.ReflTransGen.refl
        | @tail u v _ huv ih' =>
          have huV : u ∈ V ∧ v ∈ V := by
            cases u <;> cases v
            · exact False.elim huv
            · rcases huv with ⟨s, _, hp⟩; exact hV_closed s _ _ hp
            · rcases huv with ⟨s, _, hp⟩; exact (hV_closed s _ _ hp).symm
            · exact False.elim huv
          have h1 := ih' huV.1
          have h2 : Relation.ReflTransGen (bipRel A S0) u v := by
            by_contra hnot
            cases u <;> cases v
            · exact False.elim huv
            · rcases huv with ⟨s, _, hp⟩
              exact hall ⟨s, _, huV.1, _, huV.2, ⟨s, Finset.mem_singleton_self s, hp⟩, hnot⟩
            · rcases huv with ⟨s, _, hp⟩
              exact hall ⟨s, _, huV.1, _, huV.2, ⟨s, Finset.mem_singleton_self s, hp⟩, hnot⟩
            · exact False.elim huv
          exact h1.trans h2
      obtain ⟨s, u, huV, v, hvV, huv_s, hnot⟩ := hex_edge
      let S1 := insert s S0
      have hsub1 : S0 ⊆ S1 := Finset.subset_insert s S0
      have huv1 : Relation.ReflTransGen (bipRel A S1) u v :=
        Relation.ReflTransGen.single (bipRel_mono A (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self s S0)) _ _ huv_s)
      have hlt : numComps (bipRel A S1) V < numComps (bipRel A S0) V :=
        numComps_lt_of_merge (bipRel_symm A S0) (bipRel_symm A S1) (bipRel_mono A hsub1) V huV hvV hnot huv1
      have hge1 : numComps (bipRel A Finset.univ) V ≤ numComps (bipRel A S1) V :=
        numComps_mono (bipRel_symm A S1) (bipRel_symm A Finset.univ) (bipRel_mono A (Finset.subset_univ _)) V
      obtain ⟨S, hS1, hScard, hSreach⟩ := ih S1 (by omega)
      have hcard1 : S1.card ≤ S0.card + 1 := Finset.card_insert_le s S0
      exact ⟨S, le_trans hsub1 hS1, by omega, hSreach⟩

-- Fixed-point bound for a permutation tau : Equiv.Perm (Fin q):
-- 2 * numComps(orbit graph) <= q + #{i | tau i = i}!
private lemma perm_comps_bound {q : Nat} (σ1 σ2 : Equiv.Perm (Fin q))
    (E : (Fin q ⊕ Fin q) → (Fin q ⊕ Fin q) → Prop)
    (hE_eq : ∀ x y, E x y ↔ (match x, y with
      | Sum.inl i, Sum.inr j => σ1 i = j ∨ σ2 i = j
      | Sum.inr j, Sum.inl i => σ1 i = j ∨ σ2 i = j
      | _, _ => False)) :
    2 * numComps E Finset.univ ≤
      q + (Finset.univ.filter (fun i : Fin q => σ1 i = σ2 i)).card := by
  have hsym : ∀ x y, E x y → E y x := by
    intro x y h; rw [hE_eq] at h ⊢; cases x <;> cases y <;> exact h
  -- Every vertex in Fin q ⊕ Fin q is connected to some Sum.inl i!
  have hcov : (Finset.univ : Finset (Fin q ⊕ Fin q)).image (compClass E) =
      (Finset.univ : Finset (Fin q)).image (fun i => compClass E (Sum.inl i)) := by
    ext C
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      cases x with
      | inl i => exact ⟨i, rfl⟩
      | inr j =>
        refine ⟨σ1.symm j, (compClass_eq_iff hsym _ _).mpr (Relation.ReflTransGen.single ?_)⟩
        rw [hE_eq]; exact Or.inl (σ1.apply_symm_apply j)
    · rintro ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩
  let Cs := (Finset.univ : Finset (Fin q)).image (fun i => compClass E (Sum.inl i))
  have hnc : numComps E Finset.univ = Cs.card := by
    unfold numComps; convert congrArg Finset.card hcov
  rw [hnc]
  -- For each class C in Cs, let leftOf C = {i : Fin q | Sum.inl i in C}
  let leftOf : Finset (Fin q ⊕ Fin q) → Finset (Fin q) := fun C =>
    Finset.univ.filter (fun i => Sum.inl i ∈ C)
  let fixSet := Finset.univ.filter (fun i : Fin q => σ1 i = σ2 i)
  -- Partition of Finset.univ : Finset (Fin q) into {leftOf C | C in Cs}!
  have hdisj : Set.PairwiseDisjoint (Cs : Set (Finset (Fin q ⊕ Fin q))) leftOf := by
    intro C1 hC1 C2 hC2 hne
    change Disjoint (leftOf C1) (leftOf C2)
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hC1
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hC2
    have h1 : Relation.ReflTransGen E (Sum.inl a) (Sum.inl i) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hi1).2).2
    have h2 : Relation.ReflTransGen E (Sum.inl b) (Sum.inl i) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hi2).2).2
    exact hne ((compClass_eq_iff hsym _ _).mpr (h1.trans (reach_symm hsym h2)))
  have hbiu : Cs.biUnion leftOf = Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    exact ⟨compClass E (Sum.inl i), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩⟩
  have hsum_q : (∑ C ∈ Cs, (leftOf C).card) = q := by
    rw [← Finset.card_biUnion hdisj, hbiu, Finset.card_univ, Fintype.card_fin]
  -- Every C in Cs has (leftOf C).card >= 1, and if (leftOf C).card = 1 then its unique element is in fixSet!
  have hge2_or_fix : ∀ C ∈ Cs, 2 ≤ (leftOf C).card + (leftOf C ∩ fixSet).card := by
    intro C hC
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hC
    have ha_mem : a ∈ leftOf (compClass E (Sum.inl a)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
    by_cases hfix : σ1 a = σ2 a
    · have h1 : 1 ≤ (leftOf (compClass E (Sum.inl a))).card := Finset.card_pos.mpr ⟨a, ha_mem⟩
      have h2 : 1 ≤ (leftOf (compClass E (Sum.inl a)) ∩ fixSet).card :=
        Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨ha_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩⟩⟩
      omega
    · let b := σ2.symm (σ1 a)
      have hba : b ≠ a := by
        intro heq; apply hfix
        have := congrArg σ2 heq; dsimp only [b] at this; rw [σ2.apply_symm_apply] at this; exact this
      have hreach : Relation.ReflTransGen E (Sum.inl a) (Sum.inl b) := by
        have h1 : E (Sum.inl a) (Sum.inr (σ1 a)) := (hE_eq _ _).mpr (Or.inl rfl)
        have h2 : E (Sum.inr (σ1 a)) (Sum.inl b) := (hE_eq _ _).mpr (Or.inr (σ2.apply_symm_apply (σ1 a)))
        exact (Relation.ReflTransGen.single h1).trans (Relation.ReflTransGen.single h2)
      have hb_mem : b ∈ leftOf (compClass E (Sum.inl a)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩⟩
      have hsub2 : ({a, b} : Finset (Fin q)) ⊆ leftOf (compClass E (Sum.inl a)) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exact ha_mem; exact hb_mem
      have hc2 : 2 ≤ (leftOf (compClass E (Sum.inl a))).card := by
        have := Finset.card_le_card hsub2
        rw [Finset.card_pair hba.symm] at this; exact this
      omega
  have hsum_fix : (∑ C ∈ Cs, (leftOf C ∩ fixSet).card) ≤ fixSet.card := by
    have hdisj' : Set.PairwiseDisjoint (Cs : Set (Finset (Fin q ⊕ Fin q))) (fun C => leftOf C ∩ fixSet) := by
      intro C1 hC1 C2 hC2 hne
      exact (hdisj hC1 hC2 hne).mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← Finset.card_biUnion hdisj']
    apply Finset.card_le_card
    intro i hi
    obtain ⟨C, _, hC⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_inter.mp hC).2
  have hsum2 : 2 * Cs.card ≤ ∑ C ∈ Cs, ((leftOf C).card + (leftOf C ∩ fixSet).card) := by
    have h1 := Finset.sum_le_sum (fun C hC => hge2_or_fix C hC)
    rw [Finset.sum_const, smul_eq_mul] at h1
    omega
  rw [Finset.sum_add_distrib, hsum_q] at hsum2
  dsimp only [fixSet] at hsum_fix hsum2
  omega

-- Main Table-Selection Theorem: pick r tables (r >= min k (max 2 (q - 1))) preserving all components!
private lemma select_tables {q k r : Nat} (hq : 2 ≤ q) (hk : 0 < k)
    (a b : Fin q → Nat) (ha_pos : ∃ i, 0 < a i)
    (A : Fin k → Fin q → Fin q → Nat)
    (hAr : ∀ s i, (∑ j, A s i j) = a i) (hAc : ∀ s j, (∑ i, A s i j) = b j)
    (hr : min k (max 2 (q - 1)) ≤ r) :
    ∃ T : Fin q → Fin q → Nat,
      (∀ i, (∑ j, T i j) = r * a i) ∧
      (∀ j, (∑ i, T i j) = r * b j) ∧
      (∀ i j, 0 < T i j → ∃ s : Fin k, 0 < A s i j) ∧
      (∀ x y : Fin q ⊕ Fin q,
        Relation.ReflTransGen (bipRel A Finset.univ) x y →
        Relation.ReflTransGen (fun u v => match u, v with
          | Sum.inl i, Sum.inr j => 0 < T i j
          | Sum.inr j, Sum.inl i => 0 < T i j
          | _, _ => False) x y) := by
  let s0 : Fin k := ⟨0, hk⟩
  -- Helper: build T from any nonempty S : Finset (Fin k) with S.card <= r!
  have hbuild : ∀ (S : Finset (Fin k)), S.Nonempty → S.card ≤ r →
      (∀ x y : Fin q ⊕ Fin q,
        Relation.ReflTransGen (bipRel A Finset.univ) x y →
        Relation.ReflTransGen (bipRel A S) x y) →
      ∃ T : Fin q → Fin q → Nat,
        (∀ i, (∑ j, T i j) = r * a i) ∧
        (∀ j, (∑ i, T i j) = r * b j) ∧
        (∀ i j, 0 < T i j → ∃ s : Fin k, 0 < A s i j) ∧
        (∀ x y : Fin q ⊕ Fin q,
          Relation.ReflTransGen (bipRel A Finset.univ) x y →
          Relation.ReflTransGen (fun u v => match u, v with
            | Sum.inl i, Sum.inr j => 0 < T i j
            | Sum.inr j, Sum.inl i => 0 < T i j
            | _, _ => False) x y) := by
    intro S _ hScard hSreach
    let T : Fin q → Fin q → Nat := fun i j => (∑ s ∈ S, A s i j) + (r - S.card) * A s0 i j
    refine ⟨T, ?_, ?_, ?_, ?_⟩
    · intro i; dsimp only [T]
      rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum, hAr s0 i]
      have h1 : (∑ s ∈ S, ∑ j, A s i j) = S.card * a i := by
        simp only [hAr, Finset.sum_const, smul_eq_mul]
      rw [h1, ← Nat.add_mul, Nat.add_sub_of_le hScard]
    · intro j; dsimp only [T]
      rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum, hAc s0 j]
      have h1 : (∑ s ∈ S, ∑ i, A s i j) = S.card * b j := by
        simp only [hAc, Finset.sum_const, smul_eq_mul]
      rw [h1, ← Nat.add_mul, Nat.add_sub_of_le hScard]
    · intro i j hpos; dsimp only [T] at hpos
      by_cases h1 : 0 < ∑ s ∈ S, A s i j
      · obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h1)
        exact ⟨s, Nat.pos_of_ne_zero hs⟩
      · have h2 : 0 < (r - S.card) * A s0 i j := by omega
        exact ⟨s0, Nat.pos_of_ne_zero (fun hz => by rw [hz, Nat.mul_zero] at h2; omega)⟩
    · intro x y hxy
      apply rtg_mono _ (hSreach x y hxy)
      intro u v huv
      cases u <;> cases v
      · exact huv
      · rcases huv with ⟨s, hs, hp⟩
        rename_i i j
        have hle : A s i j ≤ ∑ s' ∈ S, A s' i j :=
          Finset.single_le_sum (f := fun s' => A s' i j) (fun _ _ => Nat.zero_le _) hs
        dsimp only [T]; omega
      · rcases huv with ⟨s, hs, hp⟩
        rename_i j i
        have hle : A s i j ≤ ∑ s' ∈ S, A s' i j :=
          Finset.single_le_sum (f := fun s' => A s' i j) (fun _ _ => Nat.zero_le _) hs
        dsimp only [T]; omega
      · exact huv
  by_cases hkr : k ≤ r
  · exact hbuild Finset.univ ⟨s0, Finset.mem_univ _⟩ (by rw [Finset.card_univ, Fintype.card_fin]; exact hkr)
      (fun _ _ h => h)
  · have hrm : max 2 (q - 1) ≤ r := by omega
    let VL := Finset.univ.filter (fun i : Fin q => 0 < a i)
    let VR := Finset.univ.filter (fun j : Fin q => 0 < b j)
    let V : Finset (Fin q ⊕ Fin q) := Finset.univ.filter (fun x => match x with
      | Sum.inl i => 0 < a i
      | Sum.inr j => 0 < b j)
    have hV_closed : ∀ s i j, 0 < A s i j → Sum.inl i ∈ V ∧ Sum.inr j ∈ V := by
      intro s i j hp
      have hi : 0 < a i := by
        rw [← hAr s i]; exact lt_of_lt_of_le hp (Finset.single_le_sum (f := fun j' => A s i j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      have hj : 0 < b j := by
        rw [← hAc s j]; exact lt_of_lt_of_le hp (Finset.single_le_sum (f := fun i' => A s i' j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    -- Helper: lift reachability on V to all of Fin q ⊕ Fin q (points outside V are isolated!)
    have hlift_reach : ∀ S : Finset (Fin k),
        (∀ x ∈ V, ∀ y ∈ V, Relation.ReflTransGen (bipRel A Finset.univ) x y →
          Relation.ReflTransGen (bipRel A S) x y) →
        ∀ x y : Fin q ⊕ Fin q, Relation.ReflTransGen (bipRel A Finset.univ) x y →
          Relation.ReflTransGen (bipRel A S) x y := by
      intro S hV x y hxy
      by_cases hx : x ∈ V
      · have hy : y ∈ V := by
          induction hxy with
          | refl => exact hx
          | @tail u v _ huv _ =>
            cases u <;> cases v
            · exact False.elim huv
            · rcases huv with ⟨s, _, hp⟩; exact (hV_closed s _ _ hp).2
            · rcases huv with ⟨s, _, hp⟩; exact (hV_closed s _ _ hp).1
            · exact False.elim huv
        exact hV x hx y hy hxy
      · have hxy_eq : x = y := by
          have hno_step : ∀ u v, bipRel A Finset.univ u v → u ∈ V ∧ v ∈ V := by
            intro u v huv; cases u <;> cases v
            · exact False.elim huv
            · rcases huv with ⟨s, _, hp⟩; exact hV_closed s _ _ hp
            · rcases huv with ⟨s, _, hp⟩; exact (hV_closed s _ _ hp).symm
            · exact False.elim huv
          have hwalk_eq : ∀ z, Relation.ReflTransGen (bipRel A Finset.univ) x z → x ∉ V → x = z := by
            intro z hz
            induction hz with
            | refl => intro _; rfl
            | @tail u w hxu huw ih' =>
              intro hnx
              have heq := ih' hnx
              exact False.elim (hnx (heq ▸ (hno_step u w huw).1))
          exact hwalk_eq y hxy hx
        rw [hxy_eq]
    -- Every single table A s has numComps (bipRel A {s}) V <= VL.card <= q!
    have hnc_s : ∀ s : Fin k, numComps (bipRel A {s}) V ≤ VL.card := by
      intro s
      unfold numComps
      have hsub : V.image (compClass (bipRel A {s})) ⊆ VL.image (fun i => compClass (bipRel A {s}) (Sum.inl i)) := by
        intro C hC
        obtain ⟨x, hxV, rfl⟩ := Finset.mem_image.mp hC
        cases x with
        | inl i =>
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxV).2⟩, rfl⟩
        | inr j =>
          have hbj : 0 < b j := (Finset.mem_filter.mp hxV).2
          rw [← hAc s j] at hbj
          obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hbj)
          have hp : 0 < A s i j := Nat.pos_of_ne_zero hi
          have hai : 0 < a i := (Finset.mem_filter.mp (hV_closed s i j hp).1).2
          refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai⟩, ?_⟩
          exact (compClass_eq_iff (bipRel_symm A {s}) _ _).mpr
            (Relation.ReflTransGen.single ⟨s, Finset.mem_singleton_self s, hp⟩)
      convert le_trans (Finset.card_le_card hsub) Finset.card_image_le
    have hVL_le : VL.card ≤ q := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin q)) (fun i => 0 < a i)
      simpa only [Finset.card_univ, Fintype.card_fin] using this
    have hnc_pos : 1 ≤ numComps (bipRel A Finset.univ) V := by
      obtain ⟨i0, hi0⟩ := ha_pos
      have hxV : Sum.inl i0 ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩
      exact numComps_pos (bipRel A Finset.univ) hxV
    -- Case 1: Some single table s has numComps <= q - 1!
    by_cases hcase1 : ∃ s : Fin k, numComps (bipRel A {s}) V ≤ q - 1
    · obtain ⟨s, hs⟩ := hcase1
      obtain ⟨S, hsubS, hScard, hSreach⟩ := greedy_extend A V hV_closed _ {s} (le_refl _)
      have hSne : S.Nonempty := ⟨s, hsubS (Finset.mem_singleton_self s)⟩
      have hle_r : S.card ≤ r := by
        rw [Finset.card_singleton] at hScard; omega
      exact hbuild S hSne hle_r (hlift_reach S hSreach)
    -- Case 2: numComps (bipRel A univ) V >= 2 (or q = 2)!
    · by_cases hcase2 : 2 ≤ numComps (bipRel A Finset.univ) V ∨ q = 2
      · obtain ⟨S, hsubS, hScard, hSreach⟩ := greedy_extend A V hV_closed _ {s0} (le_refl _)
        have hSne : S.Nonempty := ⟨s0, hsubS (Finset.mem_singleton_self s0)⟩
        have h0 := hnc_s s0
        have hle_r : S.card ≤ r := by
          rw [Finset.card_singleton] at hScard; omega
        exact hbuild S hSne hle_r (hlift_reach S hSreach)
      -- Case 3: q >= 3, numComps univ V = 1, and EVERY s has numComps {s} V = q!
      · have hq3 : 3 ≤ q := by omega
        have hnc_univ1 : numComps (bipRel A Finset.univ) V = 1 := by omega
        have hnc_eq_q : ∀ s : Fin k, numComps (bipRel A {s}) V = q := by
          intro s
          have h1 : numComps (bipRel A {s}) V ≤ q := le_trans (hnc_s s) hVL_le
          have h2 : ¬ numComps (bipRel A {s}) V ≤ q - 1 := fun h => hcase1 ⟨s, h⟩
          omega
        -- Thus VL.card = q and VR.card = q, so V = Finset.univ!
        have hVL_eq : VL.card = q := by have := hnc_s s0; have := hnc_eq_q s0; omega
        have ha_all : ∀ i : Fin q, 0 < a i := by
          intro i
          have hvu : VL = Finset.univ := Finset.eq_univ_of_card VL (by rw [Fintype.card_fin]; exact hVL_eq)
          have hi : i ∈ VL := by rw [hvu]; exact Finset.mem_univ i
          exact (Finset.mem_filter.mp hi).2
        have hVR_le : VR.card ≤ q := by
          have := Finset.card_filter_le (Finset.univ : Finset (Fin q)) (fun j => 0 < b j)
          simpa only [Finset.card_univ, Fintype.card_fin] using this
        have hnc_s_R : numComps (bipRel A {s0}) V ≤ VR.card := by
          unfold numComps
          have hsub : V.image (compClass (bipRel A {s0})) ⊆ VR.image (fun j => compClass (bipRel A {s0}) (Sum.inr j)) := by
            intro C hC; obtain ⟨x, hxV, rfl⟩ := Finset.mem_image.mp hC
            cases x with
            | inr j =>
              exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxV).2⟩, rfl⟩
            | inl i =>
              have hai : 0 < a i := (Finset.mem_filter.mp hxV).2
              rw [← hAr s0 i] at hai
              obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hai)
              have hp : 0 < A s0 i j := Nat.pos_of_ne_zero hj
              have hbj : 0 < b j := (Finset.mem_filter.mp (hV_closed s0 i j hp).2).2
              refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbj⟩, ?_⟩
              exact (compClass_eq_iff (bipRel_symm A {s0}) _ _).mpr
                (Relation.ReflTransGen.single ⟨s0, Finset.mem_singleton_self s0, hp⟩)
          convert le_trans (Finset.card_le_card hsub) Finset.card_image_le
        have hVR_eq : VR.card = q := by have := hnc_eq_q s0; omega
        have hb_all : ∀ j : Fin q, 0 < b j := by
          intro j
          have hvu : VR = Finset.univ := Finset.eq_univ_of_card VR (by rw [Fintype.card_fin]; exact hVR_eq)
          have hj : j ∈ VR := by rw [hvu]; exact Finset.mem_univ j
          exact (Finset.mem_filter.mp hj).2
        have hV_univ : V = Finset.univ := by
          ext x; simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          cases x with | inl i => exact ha_all i | inr j => exact hb_all j
        -- Every table A s is a bijection σ s : Equiv.Perm (Fin q) (0 < A s i j ↔ σ s i = j)!
        have hperm_ex : ∀ s : Fin k, ∃ σ : Equiv.Perm (Fin q), ∀ i j, 0 < A s i j ↔ σ i = j := by
          intro s
          have hno_same : ∀ i1 i2 : Fin q,
              Relation.ReflTransGen (bipRel A {s}) (Sum.inl i1) (Sum.inl i2) → i1 = i2 := by
            intro i1 i2 hr
            by_contra hne
            have heqc : compClass (bipRel A {s}) (Sum.inl i1) = compClass (bipRel A {s}) (Sum.inl i2) :=
              (compClass_eq_iff (bipRel_symm A {s}) _ _).mpr hr
            have hsub : V.image (compClass (bipRel A {s})) ⊆
                (Finset.univ.erase i2).image (fun i => compClass (bipRel A {s}) (Sum.inl i)) := by
              intro C hC; obtain ⟨x, hxV, rfl⟩ := Finset.mem_image.mp hC
              cases x with
              | inl i =>
                by_cases hi2 : i = i2
                · subst hi2; exact Finset.mem_image.mpr ⟨i1, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, heqc⟩
                · exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hi2, Finset.mem_univ _⟩, rfl⟩
              | inr j =>
                have hbj : 0 < b j := hb_all j
                rw [← hAc s j] at hbj
                obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hbj)
                have hri : compClass (bipRel A {s}) (Sum.inl i) = compClass (bipRel A {s}) (Sum.inr j) :=
                  (compClass_eq_iff (bipRel_symm A {s}) _ _).mpr
                    (Relation.ReflTransGen.single ⟨s, Finset.mem_singleton_self s, Nat.pos_of_ne_zero hi⟩)
                by_cases hi2 : i = i2
                · subst hi2; exact Finset.mem_image.mpr ⟨i1, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, heqc.trans hri⟩
                · exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hi2, Finset.mem_univ _⟩, hri⟩
            have hle : numComps (bipRel A {s}) V ≤ (Finset.univ.erase i2 : Finset (Fin q)).card := by
              unfold numComps; convert le_trans (Finset.card_le_card hsub) Finset.card_image_le
            have her : (Finset.univ.erase i2 : Finset (Fin q)).card = q - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            have hq_eq := hnc_eq_q s; omega
          have hno_same_r : ∀ j1 j2 : Fin q,
              Relation.ReflTransGen (bipRel A {s}) (Sum.inr j1) (Sum.inr j2) → j1 = j2 := by
            intro j1 j2 hr
            by_contra hne
            have heqc : compClass (bipRel A {s}) (Sum.inr j1) = compClass (bipRel A {s}) (Sum.inr j2) :=
              (compClass_eq_iff (bipRel_symm A {s}) _ _).mpr hr
            have hsub : V.image (compClass (bipRel A {s})) ⊆
                (Finset.univ.erase j2).image (fun j => compClass (bipRel A {s}) (Sum.inr j)) := by
              intro C hC; obtain ⟨x, hxV, rfl⟩ := Finset.mem_image.mp hC
              cases x with
              | inr j =>
                by_cases hj2 : j = j2
                · subst hj2; exact Finset.mem_image.mpr ⟨j1, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, heqc⟩
                · exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj2, Finset.mem_univ _⟩, rfl⟩
              | inl i =>
                have hai : 0 < a i := ha_all i
                rw [← hAr s i] at hai
                obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hai)
                have hrj : compClass (bipRel A {s}) (Sum.inr j) = compClass (bipRel A {s}) (Sum.inl i) :=
                  (compClass_eq_iff (bipRel_symm A {s}) _ _).mpr
                    (Relation.ReflTransGen.single ⟨s, Finset.mem_singleton_self s, Nat.pos_of_ne_zero hj⟩)
                by_cases hj2 : j = j2
                · subst hj2; exact Finset.mem_image.mpr ⟨j1, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, heqc.trans hrj⟩
                · exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj2, Finset.mem_univ _⟩, hrj⟩
            have hle : numComps (bipRel A {s}) V ≤ (Finset.univ.erase j2 : Finset (Fin q)).card := by
              unfold numComps; convert le_trans (Finset.card_le_card hsub) Finset.card_image_le
            have her : (Finset.univ.erase j2 : Finset (Fin q)).card = q - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            have hq_eq := hnc_eq_q s; omega
          have hex_j : ∀ i : Fin q, ∃ j : Fin q, 0 < A s i j := by
            intro i; have hai := ha_all i; rw [← hAr s i] at hai
            obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hai)
            exact ⟨j, Nat.pos_of_ne_zero hj⟩
          let f : Fin q → Fin q := fun i => Classical.choose (hex_j i)
          have hf_pos : ∀ i, 0 < A s i (f i) := fun i => Classical.choose_spec (hex_j i)
          have hf_inj : Function.Injective f := by
            intro i1 i2 heq
            apply hno_same i1 i2
            have h1 : bipRel A {s} (Sum.inl i1) (Sum.inr (f i1)) := ⟨s, Finset.mem_singleton_self s, hf_pos i1⟩
            have h2 : bipRel A {s} (Sum.inr (f i1)) (Sum.inl i2) := ⟨s, Finset.mem_singleton_self s, heq ▸ hf_pos i2⟩
            exact (Relation.ReflTransGen.single h1).trans (Relation.ReflTransGen.single h2)
          let σ : Equiv.Perm (Fin q) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
          refine ⟨σ, fun i j => ⟨fun hp => ?_, fun heq => heq ▸ hf_pos i⟩⟩
          have h1 : bipRel A {s} (Sum.inr (f i)) (Sum.inl i) := ⟨s, Finset.mem_singleton_self s, hf_pos i⟩
          have h2 : bipRel A {s} (Sum.inl i) (Sum.inr j) := ⟨s, Finset.mem_singleton_self s, hp⟩
          exact hno_same_r (f i) j ((Relation.ReflTransGen.single h1).trans (Relation.ReflTransGen.single h2))
        let σ : Fin k → Equiv.Perm (Fin q) := fun s => Classical.choose (hperm_ex s)
        have hσ : ∀ s i j, 0 < A s i j ↔ σ s i = j := fun s => Classical.choose_spec (hperm_ex s)
        -- Claim: ∃ s1 s2, numComps (bipRel A {s1, s2}) V <= q - 2!
        have hex_pair : ∃ s1 s2 : Fin k, numComps (bipRel A {s1, s2}) V ≤ q - 2 := by
          by_contra hall
          have hge : ∀ s1 s2 : Fin k, q - 1 ≤ numComps (bipRel A {s1, s2}) V := by
            intro s1 s2; by_contra hlt; exact hall ⟨s1, s2, by omega⟩
          have hpair_fix : ∀ s1 s2 : Fin k,
              q - 2 ≤ (Finset.univ.filter (fun i : Fin q => σ s1 i = σ s2 i)).card := by
            intro s1 s2
            have hb := perm_comps_bound (σ s1) (σ s2) (bipRel A {s1, s2}) (fun x y => by
              cases x <;> cases y
              · exact Iff.rfl
              · simp only [bipRel, Finset.mem_insert, Finset.mem_singleton, hσ]
                exact ⟨fun ⟨s, hs, h⟩ => hs.elim (fun h1 => Or.inl (h1 ▸ h)) (fun h2 => Or.inr (h2 ▸ h)),
                  fun h => h.elim (fun h1 => ⟨s1, Or.inl rfl, h1⟩) (fun h2 => ⟨s2, Or.inr rfl, h2⟩)⟩
              · simp only [bipRel, Finset.mem_insert, Finset.mem_singleton, hσ]
                exact ⟨fun ⟨s, hs, h⟩ => hs.elim (fun h1 => Or.inl (h1 ▸ h)) (fun h2 => Or.inr (h2 ▸ h)),
                  fun h => h.elim (fun h1 => ⟨s1, Or.inl rfl, h1⟩) (fun h2 => ⟨s2, Or.inr rfl, h2⟩)⟩
              · exact Iff.rfl)
            rw [← hV_univ] at hb
            have h1 := hge s1 s2; omega
          -- Since numComps univ = 1 < q = numComps {s0}, some s1 has σ s1 != σ s0!
          have hex1 : ∃ s1 : Fin k, σ s1 ≠ σ s0 := by
            by_contra hall1
            have heq_all : ∀ s, σ s = σ s0 := fun s => by by_contra h; exact hall1 ⟨s, h⟩
            have hrel_eq : bipRel A Finset.univ = bipRel A {s0} := by
              funext x y; apply propext
              cases x <;> cases y
              · exact Iff.rfl
              · simp only [bipRel, Finset.mem_univ, true_and, Finset.mem_singleton, hσ]
                exact ⟨fun ⟨s, h⟩ => ⟨s0, rfl, heq_all s ▸ h⟩, fun ⟨s, _, h⟩ => ⟨s, h⟩⟩
              · simp only [bipRel, Finset.mem_univ, true_and, Finset.mem_singleton, hσ]
                exact ⟨fun ⟨s, h⟩ => ⟨s0, rfl, heq_all s ▸ h⟩, fun ⟨s, _, h⟩ => ⟨s, h⟩⟩
              · exact Iff.rfl
            rw [hrel_eq, hnc_eq_q s0] at hnc_univ1; omega
          obtain ⟨s1, hs1_ne⟩ := hex1
          -- Since numComps {s0, s1} >= q - 1 >= 2 > 1 = numComps univ, some s2 has σ s2 != σ s0 and σ s2 != σ s1!
          have hex2 : ∃ s2 : Fin k, σ s2 ≠ σ s0 ∧ σ s2 ≠ σ s1 := by
            by_contra hall2
            have hsub_rel : ∀ x y, bipRel A Finset.univ x y → bipRel A {s0, s1} x y := by
              intro x y huv
              cases x <;> cases y
              · exact huv
              · rcases huv with ⟨s, _, hp⟩
                have hor : σ s = σ s0 ∨ σ s = σ s1 := by
                  by_contra hnor; exact hall2 ⟨s, fun h => hnor (Or.inl h), fun h => hnor (Or.inr h)⟩
                rcases hor with h | h
                · exact ⟨s0, Finset.mem_insert_self _ _, (hσ s0 _ _).mpr (h ▸ (hσ s _ _).mp hp)⟩
                · exact ⟨s1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), (hσ s1 _ _).mpr (h ▸ (hσ s _ _).mp hp)⟩
              · rcases huv with ⟨s, _, hp⟩
                have hor : σ s = σ s0 ∨ σ s = σ s1 := by
                  by_contra hnor; exact hall2 ⟨s, fun h => hnor (Or.inl h), fun h => hnor (Or.inr h)⟩
                rcases hor with h | h
                · exact ⟨s0, Finset.mem_insert_self _ _, (hσ s0 _ _).mpr (h ▸ (hσ s _ _).mp hp)⟩
                · exact ⟨s1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), (hσ s1 _ _).mpr (h ▸ (hσ s _ _).mp hp)⟩
              · exact huv
            have hle := numComps_mono (bipRel_symm A Finset.univ) (bipRel_symm A {s0, s1}) hsub_rel V
            have h1 := hge s0 s1; omega
          obtain ⟨s2, hs2_0, hs2_1⟩ := hex2
          -- Now for any two distinct permutations τ1, τ2 with #{i | τ1 i = τ2 i} >= q - 2,
          -- the differing set D(τ1, τ2) = {i | τ1 i != τ2 i} has card == 2 (since 2 permutations
          -- cannot differ at exactly 1 point!)!
          have hdiff_card2 : ∀ (p1 p2 : Equiv.Perm (Fin q)), p1 ≠ p2 →
              q - 2 ≤ (Finset.univ.filter (fun i : Fin q => p1 i = p2 i)).card →
              (Finset.univ.filter (fun i : Fin q => p1 i ≠ p2 i)).card = 2 := by
            intro p1 p2 hne hfix
            have hsum : (Finset.univ.filter (fun i : Fin q => p1 i = p2 i)).card +
                (Finset.univ.filter (fun i : Fin q => p1 i ≠ p2 i)).card = q := by
              have hdisj_f : Disjoint (Finset.univ.filter (fun i : Fin q => p1 i = p2 i))
                  (Finset.univ.filter (fun i : Fin q => p1 i ≠ p2 i)) := by
                rw [Finset.disjoint_left]; intro i h1 h2
                exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
              have hunion_f : Finset.univ.filter (fun i : Fin q => p1 i = p2 i) ∪
                  Finset.univ.filter (fun i : Fin q => p1 i ≠ p2 i) = Finset.univ := by
                ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
                exact Classical.em _
              rw [← Finset.card_union_of_disjoint hdisj_f, hunion_f, Finset.card_univ, Fintype.card_fin]
            have hne0 : (Finset.univ.filter (fun i : Fin q => p1 i ≠ p2 i)).card ≠ 0 := by
              intro h0; apply hne; apply Equiv.ext; intro i
              by_contra hdi
              have hpos : 0 < (Finset.univ.filter (fun i : Fin q => p1 i ≠ p2 i)).card :=
                Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdi⟩⟩
              omega
            have hne1 : (Finset.univ.filter (fun i : Fin q => p1 i ≠ p2 i)).card ≠ 1 := by
              intro h1
              obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
              have ha_in : a ∈ Finset.univ.filter (fun i : Fin q => p1 i ≠ p2 i) := by
                rw [ha]; exact Finset.mem_singleton_self a
              have ha_ne : p1 a ≠ p2 a := (Finset.mem_filter.mp ha_in).2
              let b := p1.symm (p2 a)
              have hba : b ≠ a := by
                intro heq; apply ha_ne
                have := congrArg p1 heq; dsimp only [b] at this; rw [p1.apply_symm_apply] at this; exact this.symm
              have hb_ne : p1 b ≠ p2 b := by
                intro heq
                have : p2 a = p2 b := by rw [← heq]; exact (p1.apply_symm_apply (p2 a)).symm
                exact hba (p2.injective this).symm
              have hb_mem : b ∈ ({a} : Finset (Fin q)) := ha ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_ne⟩
              exact hba (Finset.mem_singleton.mp hb_mem)
            omega
          let D1 := Finset.univ.filter (fun i : Fin q => σ s1 i ≠ σ s0 i)
          let D2 := Finset.univ.filter (fun i : Fin q => σ s2 i ≠ σ s0 i)
          let D12 := Finset.univ.filter (fun i : Fin q => σ s1 i ≠ σ s2 i)
          have hD1 : D1.card = 2 := hdiff_card2 (σ s1) (σ s0) hs1_ne (by
            convert hpair_fix s0 s1 using 2; ext i; simp [eq_comm])
          have hD2 : D2.card = 2 := hdiff_card2 (σ s2) (σ s0) hs2_0 (by
            convert hpair_fix s0 s2 using 2; ext i; simp [eq_comm])
          have hD12 : D12.card = 2 := hdiff_card2 (σ s1) (σ s2) hs2_1.symm (hpair_fix s1 s2)
          -- On a 2-element set D1 = {a, b}, σ s1 MUST swap σ s0 a and σ s0 b!
          have hD_swap : ∀ (p : Equiv.Perm (Fin q)) (a b : Fin q), a ≠ b →
              Finset.univ.filter (fun i : Fin q => p i ≠ σ s0 i) = {a, b} →
              p a = σ s0 b ∧ p b = σ s0 a := by
            intro p a b hab hD
            have ha_in : a ∈ Finset.univ.filter (fun i : Fin q => p i ≠ σ s0 i) := by
              rw [hD]; exact Finset.mem_insert_self a {b}
            have hb_in : b ∈ Finset.univ.filter (fun i : Fin q => p i ≠ σ s0 i) := by
              rw [hD]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
            have hpa_ne : p a ≠ σ s0 a := (Finset.mem_filter.mp ha_in).2
            have hpb_ne : p b ≠ σ s0 b := (Finset.mem_filter.mp hb_in).2
            have hpa_eq : p a = σ s0 b := by
              by_contra hne
              let c := (σ s0).symm (p a)
              have hca : c ≠ a := by
                intro h; apply hpa_ne; have := congrArg (σ s0) h; dsimp only [c] at this; rw [(σ s0).apply_symm_apply] at this; exact this
              have hcb : c ≠ b := by
                intro h; apply hne; have := congrArg (σ s0) h; dsimp only [c] at this; rw [(σ s0).apply_symm_apply] at this; exact this
              have hc_not : c ∉ ({a, b} : Finset (Fin q)) := by simp [hca, hcb]
              have hpc : p c = σ s0 c := by
                by_contra hne'; exact hc_not (hD ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩)
              rw [show σ s0 c = p a from (σ s0).apply_symm_apply (p a)] at hpc
              exact hca (p.injective hpc)
            have hpb_eq : p b = σ s0 a := by
              by_contra hne
              let c := (σ s0).symm (p b)
              have hca : c ≠ a := by
                intro h; apply hne; have := congrArg (σ s0) h; dsimp only [c] at this; rw [(σ s0).apply_symm_apply] at this; exact this
              have hcb : c ≠ b := by
                intro h; apply hpb_ne; have := congrArg (σ s0) h; dsimp only [c] at this; rw [(σ s0).apply_symm_apply] at this; exact this
              have hc_not : c ∉ ({a, b} : Finset (Fin q)) := by simp [hca, hcb]
              have hpc : p c = σ s0 c := by
                by_contra hne'; exact hc_not (hD ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩)
              rw [show σ s0 c = p b from (σ s0).apply_symm_apply (p b)] at hpc
              exact hcb (p.injective hpc)
            exact ⟨hpa_eq, hpb_eq⟩
          obtain ⟨a, b, hab, hD1_eq⟩ := Finset.card_eq_two.mp hD1
          obtain ⟨c, d, hcd, hD2_eq⟩ := Finset.card_eq_two.mp hD2
          have ⟨h1a, h1b⟩ := hD_swap (σ s1) a b hab hD1_eq
          have ⟨h2c, h2d⟩ := hD_swap (σ s2) c d hcd hD2_eq
          have h1_out : ∀ x, x ≠ a → x ≠ b → σ s1 x = σ s0 x := by
            intro x h1 h2; by_contra hne
            have : x ∈ ({a, b} : Finset (Fin q)) := hD1_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
            simp [h1, h2] at this
          have h2_out : ∀ x, x ≠ c → x ≠ d → σ s2 x = σ s0 x := by
            intro x h1 h2; by_contra hne
            have : x ∈ ({c, d} : Finset (Fin q)) := hD2_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
            simp [h1, h2] at this
          -- Show D1 ∪ D2 ⊆ D12!
          have hD1_ne_D2 : D1 ≠ D2 := by
            intro heq
            apply hs2_1; apply Equiv.ext; intro x
            by_cases hx : x ∈ D1
            · rw [hD1_eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              have hD2' : Finset.univ.filter (fun i : Fin q => σ s2 i ≠ σ s0 i) = {a, b} := by
                rw [← hD1_eq]; exact heq.symm
              have ⟨h2a, h2b⟩ := hD_swap (σ s2) a b hab hD2'
              rcases hx with rfl | rfl
              · exact h2a.trans h1a.symm
              · exact h2b.trans h1b.symm
            · have hx2 : x ∉ D2 := by rw [← heq]; exact hx
              have h1x : σ s1 x = σ s0 x := by
                by_contra hne; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
              have h2x : σ s2 x = σ s0 x := by
                by_contra hne; exact hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
              exact h2x.trans h1x.symm
          have hunion_sub : D1 ∪ D2 ⊆ D12 := by
            intro x hx
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases Finset.mem_union.mp hx with hx1 | hx2
            · by_cases hx2' : x ∈ D2
              · -- x in D1 ∩ D2: since D1 != D2, the other element of D1 != other element of D2!
                rw [hD1_eq] at hx1; rw [hD2_eq] at hx2'
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2'
                rcases hx1 with rfl | rfl <;> rcases hx2' with rfl | rfl
                · rw [h1a, h2c]; intro h; apply hD1_ne_D2; rw [hD1_eq, hD2_eq, (σ s0).injective h]
                · rw [h1a, h2d]; intro h; apply hD1_ne_D2; rw [hD1_eq, hD2_eq, (σ s0).injective h, Finset.pair_comm]
                · rw [h1b, h2c]; intro h; apply hD1_ne_D2; rw [hD1_eq, hD2_eq, (σ s0).injective h, Finset.pair_comm]
                · rw [h1b, h2d]; intro h; apply hD1_ne_D2; rw [hD1_eq, hD2_eq, (σ s0).injective h]
              · have h1x : σ s1 x ≠ σ s0 x := (Finset.mem_filter.mp hx1).2
                have h2x : σ s2 x = σ s0 x := by by_contra hne; exact hx2' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
                rw [h2x]; exact h1x
            · by_cases hx1' : x ∈ D1
              · rw [hD1_eq] at hx1'; rw [hD2_eq] at hx2
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx1' hx2
                rcases hx1' with rfl | rfl <;> rcases hx2 with rfl | rfl
                · rw [h1a, h2c]; intro h; apply hD1_ne_D2; rw [hD1_eq, hD2_eq, (σ s0).injective h]
                · rw [h1a, h2d]; intro h; apply hD1_ne_D2; rw [hD1_eq, hD2_eq, (σ s0).injective h, Finset.pair_comm]
                · rw [h1b, h2c]; intro h; apply hD1_ne_D2; rw [hD1_eq, hD2_eq, (σ s0).injective h, Finset.pair_comm]
                · rw [h1b, h2d]; intro h; apply hD1_ne_D2; rw [hD1_eq, hD2_eq, (σ s0).injective h]
              · have h2x : σ s2 x ≠ σ s0 x := (Finset.mem_filter.mp hx2).2
                have h1x : σ s1 x = σ s0 x := by by_contra hne; exact hx1' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
                rw [h1x]; exact h2x.symm
          have hcard_u : 3 ≤ (D1 ∪ D2).card := by
            have hlt : D1.card < (D1 ∪ D2).card := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq => by
                have hsub : D2 ⊆ D1 := heq ▸ Finset.subset_union_right
                exact hD1_ne_D2 (Finset.eq_of_subset_of_card_le hsub (by omega)).symm⟩)
            omega
          have hle12 := Finset.card_le_card hunion_sub
          omega
        obtain ⟨s1, s2, hs12⟩ := hex_pair
        obtain ⟨S, hsubS, hScard, hSreach⟩ := greedy_extend A V hV_closed _ {s1, s2} (le_refl _)
        have hSne : S.Nonempty := ⟨s1, hsubS (Finset.mem_insert_self _ _)⟩
        have hcard2 : ({s1, s2} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
        have hle_r : S.card ≤ r := by omega
        exact hbuild S hSne hle_r (hlift_reach S hSreach)

-- =========================================================================
-- PART 3: Bridge-Free 2-Switch Theorem (Connected Lift from Connected Table)
-- =========================================================================

private def adjWithout {n m : Nat} (src dst : Fin m → Fin n) (e : Fin m) (x y : Fin n) : Prop :=
  ∃ j : Fin m, j ≠ e ∧ ((src j = x ∧ dst j = y) ∨ (src j = y ∧ dst j = x))

private def joined {n m : Nat} (src dst : Fin m → Fin n) (s : Nat)
    (π : Fin m → Equiv.Perm (Fin s)) (x y : Fin n × Fin s) : Prop :=
  ∃ e, (x.1 = src e ∧ y.1 = dst e ∧ π e x.2 = y.2) ∨
    (y.1 = src e ∧ x.1 = dst e ∧ π e y.2 = x.2)

private lemma joined_symm {n m s : Nat} (src dst : Fin m → Fin n)
    (π : Fin m → Equiv.Perm (Fin s)) :
    ∀ x y, joined src dst s π x y → joined src dst s π y x := by
  rintro x y ⟨e, h | h⟩
  · exact ⟨e, Or.inr h⟩
  · exact ⟨e, Or.inl h⟩

-- Non-bridge lemma: if src e and dst e are connected in adjWithout e,
-- then in ANY lift π, deleting the single lifted edge {(src e, t), (dst e, π e t)}
-- still leaves (src e, t) and (dst e, π e t) connected!
private lemma non_bridge_bypass {n m s : Nat} (src dst : Fin m → Fin n)
    (π : Fin m → Equiv.Perm (Fin s)) (e : Fin m)
    (hcyc : Relation.ReflTransGen (adjWithout src dst e) (src e) (dst e))
    (t : Fin s) :
    let E' : (Fin n × Fin s) → (Fin n × Fin s) → Prop := fun x y =>
      ∃ j : Fin m, (x.1 = src j ∧ y.1 = dst j ∧ π j x.2 = y.2 ∧ ¬ (j = e ∧ x.2 = t)) ∨
        (y.1 = src j ∧ x.1 = dst j ∧ π j y.2 = x.2 ∧ ¬ (j = e ∧ y.2 = t))
    Relation.ReflTransGen E' (src e, t) (dst e, π e t) := by
  intro E'
  have hE'_symm : ∀ x y, E' x y → E' y x := by
    rintro x y ⟨j, h | h⟩
    · exact ⟨j, Or.inr h⟩
    · exact ⟨j, Or.inl h⟩
  -- Lift any adjWithout e walk x ~> y to a permutation σ : Equiv.Perm (Fin s)
  -- such that ∀ u, ReflTransGen E' (x, u) (y, σ u)!
  have hwalk : ∀ {x y : Fin n}, Relation.ReflTransGen (adjWithout src dst e) x y →
      ∃ σ : Equiv.Perm (Fin s), ∀ u : Fin s, Relation.ReflTransGen E' (x, u) (y, σ u) := by
    intro x y h
    induction h with
    | refl => exact ⟨Equiv.refl _, fun _ => Relation.ReflTransGen.refl⟩
    | tail _ hstep ih =>
      obtain ⟨σ, hσ⟩ := ih
      rcases hstep with ⟨j, hje, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · refine ⟨σ.trans (π j), fun u => (hσ u).trans (Relation.ReflTransGen.single ?_)⟩
        exact ⟨j, Or.inl ⟨rfl, rfl, rfl, fun h => hje h.1⟩⟩
      · refine ⟨σ.trans (π j).symm, fun u => (hσ u).trans (Relation.ReflTransGen.single ?_)⟩
        exact ⟨j, Or.inr ⟨rfl, rfl, (π j).apply_symm_apply _, fun h => hje h.1⟩⟩
  obtain ⟨σ, hσ⟩ := hwalk hcyc
  -- Let ρ = (π e).trans σ.symm : Equiv.Perm (Fin s), so π e u = σ (ρ u)!
  -- Wait: we want (src e, u) --e--> (dst e, π e u) --σ⁻¹--> (src e, σ⁻¹ (π e u))!
  let ρ : Equiv.Perm (Fin s) := (π e).trans σ.symm
  -- Find minimal L >= 1 with ρ^[L] t = t!
  have hper : ∃ L : Nat, 1 ≤ L ∧ (ρ^[L]) t = t := by
    have hcard : Fintype.card (Fin s) < Fintype.card (Fin (s + 1)) := by
      simp only [Fintype.card_fin]; omega
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (s + 1) => (ρ^[k.val]) t) hcard
    have hpow_inj : ∀ (a b : Nat), a ≤ b → (ρ^[b]) t = (ρ^[a]) t → (ρ^[b - a]) t = t := by
      intro a b hab heq'
      have h1 : (ρ^[a]) ((ρ^[b - a]) t) = (ρ^[a]) t := by
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hab]; exact heq'
      exact (ρ.bijective.injective.iterate a) h1
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨j.val - i.val, by omega, hpow_inj i.val j.val (le_of_lt hlt) heq.symm⟩
    · exact ⟨i.val - j.val, by omega, hpow_inj j.val i.val (le_of_lt hgt) heq⟩
  let L := Nat.find hper
  have hL_spec := Nat.find_spec hper
  have hL_min : ∀ k, k < L → ¬ (1 ≤ k ∧ (ρ^[k]) t = t) := fun k hlt => Nat.find_min hper hlt
  have hL1 : 1 ≤ L := hL_spec.1
  have hL_eq : (ρ^[L]) t = t := hL_spec.2
  -- Walk backward from (dst e, π e t) = (dst e, σ (ρ t)) to (src e, ρ t),
  -- then step by (e, ρ^k t) and σ⁻¹ for k = 1 .. L - 1 to reach (src e, ρ^L t) = (src e, t)!
  have hstep_walk : ∀ k : Nat, 1 ≤ k → k ≤ L →
      Relation.ReflTransGen E' (dst e, π e t) (src e, (ρ^[k]) t) := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ m ih =>
      intro _ hle
      by_cases hm0 : m = 0
      · subst hm0
        simp only [Nat.zero_add, Function.iterate_one]
        have h1 := reach_symm hE'_symm (hσ (ρ t))
        have heq_σ : σ (ρ t) = π e t := σ.apply_symm_apply (π e t)
        rw [heq_σ] at h1; exact h1
      · have hm_lt : m < L := by omega
        have hm_ne : (ρ^[m]) t ≠ t := fun h => hL_min m hm_lt ⟨by omega, h⟩
        have hprev := ih (by omega) (by omega)
        have hedge : E' (src e, (ρ^[m]) t) (dst e, π e ((ρ^[m]) t)) :=
          ⟨e, Or.inl ⟨rfl, rfl, rfl, fun h => hm_ne h.2⟩⟩
        have hback := reach_symm hE'_symm (hσ ((ρ^[m + 1]) t))
        have hiter : (ρ^[m + 1]) t = ρ ((ρ^[m]) t) := Function.iterate_succ_apply' ρ m t
        have heq_σ : σ ((ρ^[m + 1]) t) = π e ((ρ^[m]) t) := by
          rw [hiter]; exact σ.apply_symm_apply _
        rw [heq_σ] at hback
        exact hprev.trans ((Relation.ReflTransGen.single hedge).trans hback)
  have hfin := hstep_walk L hL1 (le_refl L)
  rw [hL_eq] at hfin
  exact reach_symm hE'_symm hfin

-- Build initial (f, π) realizing a scale-r table T!
private lemma build_init_lift {n m q d r : Nat} (src dst : Fin m → Fin n)
    (R : Fin m → Fin q → Fin q → Prop) (P : Fin n → Fin q → Nat)
    (hP : ∀ v, (∑ c, P v c) = d)
    (T : Fin m → Fin q → Fin q → Nat)
    (hTr : ∀ e i, (∑ j, T e i j) = r * P (src e) i)
    (hTc : ∀ e j, (∑ i, T e i j) = r * P (dst e) j)
    (hTR : ∀ e i j, 0 < T e i j → R e i j) :
    ∃ (π : Fin m → Equiv.Perm (Fin (r * d))) (f : Fin n → Fin (r * d) → Fin q),
      (∀ e t, R e (f (src e) t) (f (dst e) (π e t))) ∧
      (∀ v c, (Finset.univ.filter (fun t => f v t = c)).card = r * P v c) ∧
      (∀ e i j, (Finset.univ.filter (fun t => f (src e) t = i ∧ f (dst e) (π e t) = j)).card = T e i j) := by
    have hf_ex : ∀ v : Fin n, ∃ fv : Fin (r * d) → Fin q,
        ∀ c, (Finset.univ.filter (fun t => fv t = c)).card = r * P v c := by
      intro v
      have hsum : (∑ c : Fin q, r * P v c) = (Finset.univ : Finset (Fin (r * d))).card := by
        rw [← Finset.mul_sum, hP v, Finset.card_univ, Fintype.card_fin]
      -- Direct construction using Fintype.equivOfCardEq on Fin (r * d)!
      have hcard_sig : Fintype.card (Σ c : Fin q, Fin (r * P v c)) = Fintype.card (Fin (r * d)) := by
        rw [Fintype.card_sigma, Fintype.card_fin]; simp only [Fintype.card_fin]
        rw [← Finset.mul_sum, hP v]
      let eqv : (Σ c : Fin q, Fin (r * P v c)) ≃ Fin (r * d) := Fintype.equivOfCardEq hcard_sig
      refine ⟨fun t => (eqv.symm t).1, fun c => ?_⟩
      have hcard_f : (Finset.univ : Finset (Fin (r * P v c))).card = r * P v c := by
        rw [Finset.card_univ, Fintype.card_fin]
      rw [← hcard_f]
      refine Finset.card_bij (fun t ht =>
          have h1 : (eqv.symm t).1 = c := (Finset.mem_filter.mp ht).2
          ⟨(eqv.symm t).2.val, h1 ▸ (eqv.symm t).2.isLt⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro t1 ht1 t2 ht2 heq
        have h1 : (eqv.symm t1).1 = c := (Finset.mem_filter.mp ht1).2
        have h2 : (eqv.symm t2).1 = c := (Finset.mem_filter.mp ht2).2
        have hval : (eqv.symm t1).2.val = (eqv.symm t2).2.val := congrArg Fin.val heq
        apply eqv.symm.injective
        cases hs1 : eqv.symm t1 with
        | mk c1 y1 =>
          cases hs2 : eqv.symm t2 with
          | mk c2 y2 =>
            rw [hs1] at h1 hval; rw [hs2] at h2 hval; dsimp at h1 h2 hval
            subst h1; subst h2; congr 1; exact Fin.ext hval
      · intro y _
        refine ⟨eqv ⟨c, y⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; rw [eqv.symm_apply_apply]⟩, ?_⟩
        apply Fin.ext; dsimp only; rw [eqv.symm_apply_apply]
    let f : Fin n → Fin (r * d) → Fin q := fun v => Classical.choose (hf_ex v)
    have hf : ∀ v c, (Finset.univ.filter (fun t => f v t = c)).card = r * P v c :=
      fun v => Classical.choose_spec (hf_ex v)
    -- Construct π e for each e : Fin m!
    have hπ_ex : ∀ e : Fin m, ∃ πe : Equiv.Perm (Fin (r * d)),
        (∀ t, R e (f (src e) t) (f (dst e) (πe t))) ∧
        (∀ i j, (Finset.univ.filter (fun t => f (src e) t = i ∧ f (dst e) (πe t) = j)).card = T e i j) := by
      intro e
      have hsrc_c : ∀ i : Fin q, Fintype.card {t : Fin (r * d) // f (src e) t = i} =
          Fintype.card (Σ j : Fin q, Fin (T e i j)) := by
        intro i
        rw [Fintype.card_sigma]; simp only [Fintype.card_fin, hTr e i]
        rw [← hf (src e) i, Fintype.card_subtype]
      have hdst_c : ∀ j : Fin q, Fintype.card (Σ i : Fin q, Fin (T e i j)) =
          Fintype.card {s : Fin (r * d) // f (dst e) s = j} := by
        intro j
        rw [Fintype.card_sigma]; simp only [Fintype.card_fin, hTc e j]
        rw [← hf (dst e) j, Fintype.card_subtype]
      let eSrc : ∀ i, {t : Fin (r * d) // f (src e) t = i} ≃ (Σ j : Fin q, Fin (T e i j)) :=
        fun i => Fintype.equivOfCardEq (hsrc_c i)
      let eDst : ∀ j, (Σ i : Fin q, Fin (T e i j)) ≃ {s : Fin (r * d) // f (dst e) s = j} :=
        fun j => Fintype.equivOfCardEq (hdst_c j)
      let p1 : Fin (r * d) ≃ (Σ i : Fin q, {t : Fin (r * d) // f (src e) t = i}) :=
        (Equiv.sigmaFiberEquiv (f (src e))).symm
      let p2 : (Σ i : Fin q, {t : Fin (r * d) // f (src e) t = i}) ≃ (Σ i : Fin q, Σ j : Fin q, Fin (T e i j)) :=
        Equiv.sigmaCongrRight eSrc
      let p3 : (Σ i : Fin q, Σ j : Fin q, Fin (T e i j)) ≃ (Σ j : Fin q, Σ i : Fin q, Fin (T e i j)) :=
        { toFun := fun ⟨i, j, x⟩ => ⟨j, i, x⟩
          invFun := fun ⟨j, i, x⟩ => ⟨i, j, x⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let p4 : (Σ j : Fin q, Σ i : Fin q, Fin (T e i j)) ≃ (Σ j : Fin q, {s : Fin (r * d) // f (dst e) s = j}) :=
        Equiv.sigmaCongrRight eDst
      let p5 : (Σ j : Fin q, {s : Fin (r * d) // f (dst e) s = j}) ≃ Fin (r * d) :=
        Equiv.sigmaFiberEquiv (f (dst e))
      let πe : Equiv.Perm (Fin (r * d)) := p1.trans (p2.trans (p3.trans (p4.trans p5)))
      have hπe_dst : ∀ t, f (dst e) (πe t) = (eSrc (f (src e) t) ⟨t, rfl⟩).1 := by
        intro t
        dsimp only [πe, Equiv.trans_apply, p1, p2, p3, p4, p5]
        have h1 : ((Equiv.sigmaFiberEquiv (f (src e))).symm t) = ⟨f (src e) t, ⟨t, rfl⟩⟩ := rfl
        rw [h1]
        exact (eDst (eSrc (f (src e) t) ⟨t, rfl⟩).1 ⟨f (src e) t, (eSrc (f (src e) t) ⟨t, rfl⟩).2⟩).property
      refine ⟨πe, fun t => ?_, fun i j => ?_⟩
      · rw [hπe_dst t]
        have hpos : 0 < T e (f (src e) t) (eSrc (f (src e) t) ⟨t, rfl⟩).1 :=
          Nat.lt_of_le_of_lt (Nat.zero_le _) (eSrc (f (src e) t) ⟨t, rfl⟩).2.isLt
        exact hTR e _ _ hpos
      · have hcard_f : (Finset.univ : Finset (Fin (T e i j))).card = T e i j := by
          rw [Finset.card_univ, Fintype.card_fin]
        rw [← hcard_f]
        have heSrc_fst : ∀ t (hi : f (src e) t = i), (eSrc i ⟨t, hi⟩).1 = f (dst e) (πe t) := by
          intro t hi; cases hi; exact (hπe_dst t).symm
        refine Finset.card_bij (fun t ht =>
            have hi : f (src e) t = i := (Finset.mem_filter.mp ht).2.1
            have hj : f (dst e) (πe t) = j := (Finset.mem_filter.mp ht).2.2
            have hj' : (eSrc i ⟨t, hi⟩).1 = j := (heSrc_fst t hi).trans hj
            ⟨(eSrc i ⟨t, hi⟩).2.val, hj' ▸ (eSrc i ⟨t, hi⟩).2.isLt⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro t1 ht1 t2 ht2 heq
          have hi1 : f (src e) t1 = i := (Finset.mem_filter.mp ht1).2.1
          have hj1 : (eSrc i ⟨t1, hi1⟩).1 = j := (heSrc_fst t1 hi1).trans (Finset.mem_filter.mp ht1).2.2
          have hi2 : f (src e) t2 = i := (Finset.mem_filter.mp ht2).2.1
          have hj2 : (eSrc i ⟨t2, hi2⟩).1 = j := (heSrc_fst t2 hi2).trans (Finset.mem_filter.mp ht2).2.2
          have hval : (eSrc i ⟨t1, hi1⟩).2.val = (eSrc i ⟨t2, hi2⟩).2.val := congrArg Fin.val heq
          have hsub : (⟨t1, hi1⟩ : {t : Fin (r * d) // f (src e) t = i}) = ⟨t2, hi2⟩ := by
            apply (eSrc i).injective
            cases hs1 : eSrc i ⟨t1, hi1⟩ with
            | mk j1 y1 =>
              cases hs2 : eSrc i ⟨t2, hi2⟩ with
              | mk j2 y2 =>
                rw [hs1] at hj1 hval; rw [hs2] at hj2 hval; dsimp at hj1 hj2 hval
                subst hj1; subst hj2; congr 1; exact Fin.ext hval
          exact congrArg Subtype.val hsub
        · intro y _
          let t := (eSrc i).symm ⟨j, y⟩
          have ht_dst : f (dst e) (πe t.val) = j := by
            rw [← heSrc_fst t.val t.property]
            have h1 := (eSrc i).apply_symm_apply ⟨j, y⟩
            have h2 : eSrc i ⟨t.val, t.property⟩ = ⟨j, y⟩ := by simpa only [Subtype.coe_eta] using h1
            rw [h2]
          refine ⟨t.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.property, ht_dst⟩, ?_⟩
          apply Fin.ext; dsimp only
          have h1 := (eSrc i).apply_symm_apply ⟨j, y⟩
          have h2 : eSrc i ⟨t.val, t.property⟩ = ⟨j, y⟩ := by simpa only [Subtype.coe_eta] using h1
          rw [h2]
    exact ⟨fun e => Classical.choose (hπ_ex e), f,
      fun e => (Classical.choose_spec (hπ_ex e)).1,
      hf,
      fun e => (Classical.choose_spec (hπ_ex e)).2⟩

-- Bridge-Free 2-Switch Theorem: connected table T => possible r!
private lemma connected_of_table {n m q d r : Nat} (src dst : Fin m → Fin n)
    (hn : 0 < n) (hd : 0 < d) (hr : 0 < r) (hq : 0 < q)
    (h2ec : ∀ v : Fin n, ∃ e, (src e = v ∨ dst e = v) ∧
      Relation.ReflTransGen (adjWithout src dst e) (src e) (dst e))
    (R : Fin m → Fin q → Fin q → Prop) (P : Fin n → Fin q → Nat)
    (hP : ∀ v, (∑ c, P v c) = d)
    (T : Fin m → Fin q → Fin q → Nat)
    (hTr : ∀ e i, (∑ j, T e i j) = r * P (src e) i)
    (hTc : ∀ e j, (∑ i, T e i j) = r * P (dst e) j)
    (hTR : ∀ e i j, 0 < T e i j → R e i j)
    (hTconn : ∀ x y : Fin n × Fin q, 0 < P x.1 x.2 → 0 < P y.1 y.2 →
      Relation.ReflTransGen (fun u v : Fin n × Fin q => ∃ e,
        (u.1 = src e ∧ v.1 = dst e ∧ 0 < T e u.2 v.2) ∨
        (v.1 = src e ∧ u.1 = dst e ∧ 0 < T e v.2 u.2)) x y) :
    ∃ (π : Fin m → Equiv.Perm (Fin (r * d))) (f : Fin n → Fin (r * d) → Fin q),
      (∀ x y, Relation.ReflTransGen (joined src dst (r * d) π) x y) ∧
      (∀ e t, R e (f (src e) t) (f (dst e) (π e t))) ∧
      ∀ v c, (Finset.univ.filter (fun t => f v t = c)).card = r * P v c := by
  obtain ⟨π0, f, hR0, hf, hT0⟩ := build_init_lift src dst R P hP T hTr hTc hTR
  -- Minimize disconnCount π over all π realizing T with fixed f!
  let validPi (π : Fin m → Equiv.Perm (Fin (r * d))) : Prop :=
    (∀ e t, R e (f (src e) t) (f (dst e) (π e t))) ∧
    (∀ e i j, (Finset.univ.filter (fun t => f (src e) t = i ∧ f (dst e) (π e t) = j)).card = T e i j)
  let disconn (π : Fin m → Equiv.Perm (Fin (r * d))) : Nat :=
    (Finset.univ.filter (fun p : (Fin n × Fin (r * d)) × (Fin n × Fin (r * d)) =>
      ¬ Relation.ReflTransGen (joined src dst (r * d) π) p.1 p.2)).card
  have hmin : ∀ (cnt : Nat) (π : Fin m → Equiv.Perm (Fin (r * d))),
      validPi π → disconn π ≤ cnt →
      ∃ π' : Fin m → Equiv.Perm (Fin (r * d)), validPi π' ∧
        ∀ x y, Relation.ReflTransGen (joined src dst (r * d) π') x y := by
    intro cnt
    induction cnt with
    | zero =>
      intro π hval hcnt
      refine ⟨π, hval, fun x y => ?_⟩
      by_contra hnot
      have hpos : 0 < disconn π := Finset.card_pos.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩⟩
      omega
    | succ cnt ih =>
      intro π hval hcnt
      by_cases hsame : ∀ (v : Fin n) (t1 t2 : Fin (r * d)), f v t1 = f v t2 →
          Relation.ReflTransGen (joined src dst (r * d) π) (v, t1) (v, t2)
      · -- All same-color sheets at every vertex are connected -> lift is connected via hTconn!
        refine ⟨π, hval, fun ⟨v1, t1⟩ ⟨v2, t2⟩ => ?_⟩
        have hP1 : 0 < P v1 (f v1 t1) := by
          have hc : 0 < r * P v1 (f v1 t1) := by
            rw [← hf v1 (f v1 t1)]
            exact Finset.card_pos.mpr ⟨t1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          exact Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at hc; omega)
        have hP2 : 0 < P v2 (f v2 t2) := by
          have hc : 0 < r * P v2 (f v2 t2) := by
            rw [← hf v2 (f v2 t2)]
            exact Finset.card_pos.mpr ⟨t2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          exact Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at hc; omega)
        have hpath := hTconn (v1, f v1 t1) (v2, f v2 t2) hP1 hP2
        have hlift : ∀ {a b : Fin n × Fin q},
            Relation.ReflTransGen (fun u v : Fin n × Fin q => ∃ e,
              (u.1 = src e ∧ v.1 = dst e ∧ 0 < T e u.2 v.2) ∨
              (v.1 = src e ∧ u.1 = dst e ∧ 0 < T e v.2 u.2)) a b →
            ∀ ta tb, f a.1 ta = a.2 → f b.1 tb = b.2 →
              Relation.ReflTransGen (joined src dst (r * d) π) (a.1, ta) (b.1, tb) := by
          intro a b hp
          induction hp with
          | refl => intro ta tb h1 h2; exact hsame _ ta tb (h1.trans h2.symm)
          | @tail u w _ hstep ih' =>
            intro ta tw ha hw
            rcases hstep with ⟨e, ⟨hu1, hw1, hpos⟩ | ⟨hw1, hu1, hpos⟩⟩
            · rw [← hval.2 e u.2 w.2] at hpos
              obtain ⟨te, hte⟩ := Finset.card_pos.mp hpos
              have ⟨hfs, hfd⟩ := (Finset.mem_filter.mp hte).2
              have h1 : Relation.ReflTransGen (joined src dst (r * d) π) (a.1, ta) (u.1, te) :=
                ih' ta te ha (by rw [hu1]; exact hfs)
              have h2 : joined src dst (r * d) π (u.1, te) (w.1, π e te) :=
                ⟨e, Or.inl ⟨hu1, hw1, rfl⟩⟩
              have h3 : Relation.ReflTransGen (joined src dst (r * d) π) (w.1, π e te) (w.1, tw) :=
                hsame w.1 (π e te) tw (by rw [hw1, hfd]; rw [hw1] at hw; exact hw.symm)
              exact h1.trans ((Relation.ReflTransGen.single h2).trans h3)
            · rw [← hval.2 e w.2 u.2] at hpos
              obtain ⟨te, hte⟩ := Finset.card_pos.mp hpos
              have ⟨hfs, hfd⟩ := (Finset.mem_filter.mp hte).2
              have h1 : Relation.ReflTransGen (joined src dst (r * d) π) (a.1, ta) (u.1, π e te) :=
                ih' ta (π e te) ha (by rw [hu1]; exact hfd)
              have h2 : joined src dst (r * d) π (u.1, π e te) (w.1, te) :=
                ⟨e, Or.inr ⟨hw1, hu1, rfl⟩⟩
              have h3 : Relation.ReflTransGen (joined src dst (r * d) π) (w.1, te) (w.1, tw) :=
                hsame w.1 te tw (by rw [hw1, hfs]; rw [hw1] at hw; exact hw.symm)
              exact h1.trans ((Relation.ReflTransGen.single h2).trans h3)
        exact hlift hpath t1 t2 rfl rfl
      · -- Some (v, t1), (v, t2) with f v t1 = f v t2 are in DIFFERENT components!
        have hex_split : ∃ (v : Fin n) (t1 t2 : Fin (r * d)), f v t1 = f v t2 ∧
            ¬ Relation.ReflTransGen (joined src dst (r * d) π) (v, t1) (v, t2) := by
          by_contra hall; apply hsame; intro v t1 t2 hf'
          by_contra hn; exact hall ⟨v, t1, t2, hf', hn⟩
        obtain ⟨v, t1, t2, hfeq, hnot_reach⟩ := hex_split
        obtain ⟨e, hinc, hcyc⟩ := h2ec v
        -- Unify both orientations: let s1, s2 be the src-side sheet indices to swap in π e!
        have hswap_setup : ∃ (a1 a2 : Fin (r * d)),
            (f (src e) a1 = f (src e) a2 ∨ f (dst e) (π e a1) = f (dst e) (π e a2)) ∧
            ¬ Relation.ReflTransGen (joined src dst (r * d) π) (src e, a1) (src e, a2) := by
          rcases hinc with rfl | rfl
          · exact ⟨t1, t2, Or.inl hfeq, hnot_reach⟩
          · refine ⟨(π e).symm t1, (π e).symm t2, Or.inr (by simp [hfeq]), fun hr' => hnot_reach ?_⟩
            have h1 : joined src dst (r * d) π (dst e, t1) (src e, (π e).symm t1) :=
              ⟨e, Or.inr ⟨rfl, rfl, (π e).apply_symm_apply t1⟩⟩
            have h2 : joined src dst (r * d) π (src e, (π e).symm t2) (dst e, t2) :=
              ⟨e, Or.inl ⟨rfl, rfl, (π e).apply_symm_apply t2⟩⟩
            exact (Relation.ReflTransGen.single h1).trans (hr'.trans (Relation.ReflTransGen.single h2))
        obtain ⟨a1, a2, hcol_match, ha_disj⟩ := hswap_setup
        have ha_ne : a1 ≠ a2 := fun h => ha_disj (h ▸ Relation.ReflTransGen.refl)
        -- Define π' by swapping π e at a1 and a2: π' e = (Equiv.swap a1 a2).trans (π e)!
        let π' : Fin m → Equiv.Perm (Fin (r * d)) := fun j =>
          if j = e then (Equiv.swap a1 a2).trans (π e) else π j
        -- Verify validPi π'!
        have hval' : validPi π' := by
          constructor
          · intro j t
            by_cases hj : j = e
            · subst j; dsimp only [π']; rw [if_pos rfl, Equiv.trans_apply]
              by_cases ht1 : t = a1
              · subst t; rw [Equiv.swap_apply_left]
                rcases hcol_match with h | h
                · rw [h]; exact hval.1 e a2
                · rw [← h]; exact hval.1 e a1
              · by_cases ht2 : t = a2
                · subst t; rw [Equiv.swap_apply_right]
                  rcases hcol_match with h | h
                  · rw [← h]; exact hval.1 e a1
                  · rw [h]; exact hval.1 e a2
                · rw [Equiv.swap_apply_of_ne_of_ne ht1 ht2]; exact hval.1 e t
            · dsimp only [π']; rw [if_neg hj]; exact hval.1 j t
          · intro j ci cj
            by_cases hj : j = e
            · subst j
              have hπ'_e : ∀ t, π' e t = π e (Equiv.swap a1 a2 t) := fun t => by
                dsimp only [π']; rw [if_pos rfl, Equiv.trans_apply]
              rw [← hval.2 e ci cj]
              rcases hcol_match with hsrc_eq | hdst_eq
              · refine Finset.card_bij (fun t _ => Equiv.swap a1 a2 t) ?_ ?_ ?_
                · intro t ht
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hπ'_e] at ht ⊢
                  refine ⟨?_, ht.2⟩
                  by_cases ht1 : t = a1
                  · subst t; rw [Equiv.swap_apply_left, ← hsrc_eq]; exact ht.1
                  · by_cases ht2 : t = a2
                    · subst t; rw [Equiv.swap_apply_right, hsrc_eq]; exact ht.1
                    · rw [Equiv.swap_apply_of_ne_of_ne ht1 ht2]; exact ht.1
                · intro x _ y _ hxy; exact (Equiv.swap a1 a2).injective hxy
                · intro t ht
                  refine ⟨Equiv.swap a1 a2 t, ?_, Equiv.swap_apply_self _ _ _⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hπ'_e, Equiv.swap_apply_self] at ht ⊢
                  refine ⟨?_, ht.2⟩
                  by_cases ht1 : t = a1
                  · subst t; rw [Equiv.swap_apply_left, ← hsrc_eq]; exact ht.1
                  · by_cases ht2 : t = a2
                    · subst t; rw [Equiv.swap_apply_right, hsrc_eq]; exact ht.1
                    · rw [Equiv.swap_apply_of_ne_of_ne ht1 ht2]; exact ht.1
              · congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hπ'_e]
                by_cases ht1 : t = a1
                · subst t; rw [Equiv.swap_apply_left, ← hdst_eq]
                · by_cases ht2 : t = a2
                  · subst t; rw [Equiv.swap_apply_right, hdst_eq]
                  · rw [Equiv.swap_apply_of_ne_of_ne ht1 ht2]
            · have hπ'_j : ∀ t, π' j t = π j t := fun t => by dsimp only [π']; rw [if_neg hj]
              rw [← hval.2 j ci cj]; congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hπ'_j]
        -- Key: every old edge in joined π is reachable in joined π'!
        have hold_to_new : ∀ x y, joined src dst (r * d) π x y →
            Relation.ReflTransGen (joined src dst (r * d) π') x y := by
          -- First, bypass for (e, a1) stays inside comp(src e, a1) so NEVER uses (e, a2)!
          have hbyp : ∀ (a b : Fin (r * d)),
              (a = a1 ∧ b = a2 ∨ a = a2 ∧ b = a1) →
              Relation.ReflTransGen (joined src dst (r * d) π') (src e, a) (dst e, π e a) := by
            intro a b hab
            have hdisj_ab : ¬ Relation.ReflTransGen (joined src dst (r * d) π) (src e, a) (src e, b) := by
              rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ha_disj
              · exact fun h => ha_disj (reach_symm (joined_symm src dst π) h)
            have hbp := non_bridge_bypass src dst π e hcyc a
            -- Show every edge along hbp avoids BOTH (e, a) AND (e, b) (because it stays in comp(src e, a))!
            have hwalk_comp : ∀ z, Relation.ReflTransGen (fun x y =>
                ∃ j : Fin m, (x.1 = src j ∧ y.1 = dst j ∧ π j x.2 = y.2 ∧ ¬ (j = e ∧ x.2 = a)) ∨
                  (y.1 = src j ∧ x.1 = dst j ∧ π j y.2 = x.2 ∧ ¬ (j = e ∧ y.2 = a))) (src e, a) z →
                Relation.ReflTransGen (joined src dst (r * d) π) (src e, a) z ∧
                Relation.ReflTransGen (joined src dst (r * d) π') (src e, a) z := by
              intro z hz
              induction hz with
              | refl => exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
              | @tail u w _ hstep ih' =>
                have hstep_old : joined src dst (r * d) π u w := by
                  rcases hstep with ⟨j, ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩⟩
                  · exact ⟨j, Or.inl ⟨h1, h2, h3⟩⟩
                  · exact ⟨j, Or.inr ⟨h1, h2, h3⟩⟩
                refine ⟨ih'.1.tail hstep_old, ih'.2.tail ?_⟩
                rcases hstep with ⟨j, ⟨h1, h2, h3, hnot⟩ | ⟨h1, h2, h3, hnot⟩⟩
                · refine ⟨j, Or.inl ⟨h1, h2, ?_⟩⟩
                  by_cases hje : j = e
                  · subst j; dsimp only [π']; rw [if_pos rfl, Equiv.trans_apply]
                    have hu_nea : u.2 ≠ a := fun h => hnot ⟨rfl, h⟩
                    have hu_neb : u.2 ≠ b := by
                      intro h; apply hdisj_ab
                      have hu_eq : u = (src e, b) := Prod.ext h1 h
                      rw [← hu_eq]; exact ih'.1
                    have hne1 : u.2 ≠ a1 := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu_nea; exact hu_neb
                    have hne2 : u.2 ≠ a2 := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu_neb; exact hu_nea
                    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; exact h3
                  · dsimp only [π']; rw [if_neg hje]; exact h3
                · refine ⟨j, Or.inr ⟨h1, h2, ?_⟩⟩
                  by_cases hje : j = e
                  · subst j; dsimp only [π']; rw [if_pos rfl, Equiv.trans_apply]
                    have hw_nea : w.2 ≠ a := fun h => hnot ⟨rfl, h⟩
                    have hw_neb : w.2 ≠ b := by
                      intro h; apply hdisj_ab
                      have hw_eq : w = (src e, b) := Prod.ext h1 h
                      rw [← hw_eq]; exact ih'.1.tail hstep_old
                    have hne1 : w.2 ≠ a1 := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hw_nea; exact hw_neb
                    have hne2 : w.2 ≠ a2 := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hw_neb; exact hw_nea
                    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; exact h3
                  · dsimp only [π']; rw [if_neg hje]; exact h3
            exact (hwalk_comp (dst e, π e a) hbp).2
          intro x y hxy
          rcases hxy with ⟨j, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
          · by_cases hje : j = e
            · subst j
              by_cases hx1 : x.2 = a1
              · have hx_eq : x = (src e, a1) := Prod.ext h1 hx1
                have hy_eq : y = (dst e, π e a1) := Prod.ext h2 (by rw [← h3, hx1])
                rw [hx_eq, hy_eq]; exact hbyp a1 a2 (Or.inl ⟨rfl, rfl⟩)
              · by_cases hx2 : x.2 = a2
                · have hx_eq : x = (src e, a2) := Prod.ext h1 hx2
                  have hy_eq : y = (dst e, π e a2) := Prod.ext h2 (by rw [← h3, hx2])
                  rw [hx_eq, hy_eq]; exact hbyp a2 a1 (Or.inr ⟨rfl, rfl⟩)
                · refine Relation.ReflTransGen.single ⟨e, Or.inl ⟨h1, h2, ?_⟩⟩
                  dsimp only [π']; rw [if_pos rfl, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hx1 hx2]; exact h3
            · refine Relation.ReflTransGen.single ⟨j, Or.inl ⟨h1, h2, ?_⟩⟩
              dsimp only [π']; rw [if_neg hje]; exact h3
          · by_cases hje : j = e
            · subst j
              by_cases hy1 : y.2 = a1
              · have hy_eq : y = (src e, a1) := Prod.ext h1 hy1
                have hx_eq : x = (dst e, π e a1) := Prod.ext h2 (by rw [← h3, hy1])
                rw [hx_eq, hy_eq]; exact reach_symm (joined_symm src dst π') (hbyp a1 a2 (Or.inl ⟨rfl, rfl⟩))
              · by_cases hy2 : y.2 = a2
                · have hy_eq : y = (src e, a2) := Prod.ext h1 hy2
                  have hx_eq : x = (dst e, π e a2) := Prod.ext h2 (by rw [← h3, hy2])
                  rw [hx_eq, hy_eq]; exact reach_symm (joined_symm src dst π') (hbyp a2 a1 (Or.inr ⟨rfl, rfl⟩))
                · refine Relation.ReflTransGen.single ⟨e, Or.inr ⟨h1, h2, ?_⟩⟩
                  dsimp only [π']; rw [if_pos rfl, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hy1 hy2]; exact h3
            · refine Relation.ReflTransGen.single ⟨j, Or.inr ⟨h1, h2, ?_⟩⟩
              dsimp only [π']; rw [if_neg hje]; exact h3
        have hreach_mono : ∀ x y, Relation.ReflTransGen (joined src dst (r * d) π) x y →
            Relation.ReflTransGen (joined src dst (r * d) π') x y := by
          intro x y h
          induction h with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih' => exact ih'.trans (hold_to_new _ _ hstep)
        -- AND now (src e, a1) IS connected to (src e, a2) in joined π'!
        have hnew_conn : Relation.ReflTransGen (joined src dst (r * d) π') (src e, a1) (src e, a2) := by
          have h1 : joined src dst (r * d) π' (src e, a1) (dst e, π e a2) := by
            refine ⟨e, Or.inl ⟨rfl, rfl, ?_⟩⟩
            dsimp only [π']; rw [if_pos rfl, Equiv.trans_apply, Equiv.swap_apply_left]
          have h2 : Relation.ReflTransGen (joined src dst (r * d) π') (dst e, π e a2) (src e, a2) :=
            hreach_mono _ _ (Relation.ReflTransGen.single ⟨e, Or.inr ⟨rfl, rfl, rfl⟩⟩)
          exact (Relation.ReflTransGen.single h1).trans h2
        -- Therefore disconn π' < disconn π!
        have hlt_disc : disconn π' < disconn π := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hr =>
            (Finset.mem_filter.mp hp).2 (hreach_mono p.1 p.2 hr)⟩, fun heq => ?_⟩
          have hmem : ((src e, a1), (src e, a2)) ∈ Finset.univ.filter
              (fun p : (Fin n × Fin (r * d)) × (Fin n × Fin (r * d)) =>
                ¬ Relation.ReflTransGen (joined src dst (r * d) π) p.1 p.2) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_disj⟩
          rw [← heq] at hmem
          exact (Finset.mem_filter.mp hmem).2 hnew_conn
        exact ih π' hval' (by omega)
  obtain ⟨π', hval', hconn'⟩ := hmin (disconn π0) π0 ⟨hR0, hT0⟩ (le_refl _)
  exact ⟨π', f, hconn', hval'.1, hf⟩

-- =========================================================================
-- PART 4: Main Theorem for L-lib-2360
-- =========================================================================

private lemma main_2360 (n m q d : Nat) (src dst : Fin m → Fin n)
    (hn : 0 < n) (hd : 0 < d) (_hloopless : ∀ e, src e ≠ dst e)
    (h2ec : ∀ v : Fin n, ∃ e, (src e = v ∨ dst e = v) ∧
      Relation.ReflTransGen (adjWithout src dst e) (src e) (dst e))
    (R : Fin m → Fin q → Fin q → Prop) (P : Fin n → Fin q → Nat)
    (hP : ∀ v, (∑ c, P v c) = d)
    (hq : 2 ≤ q) (k : Nat) (hk : 0 < k)
    (hposs_k : ∃ (π : Fin m → Equiv.Perm (Fin (k * d))) (f : Fin n → Fin (k * d) → Fin q),
      (∀ x y, Relation.ReflTransGen (joined src dst (k * d) π) x y) ∧
      (∀ e t, R e (f (src e) t) (f (dst e) (π e t))) ∧
      ∀ v c, (Finset.univ.filter (fun t => f v t = c)).card = k * P v c)
    (r : Nat) (hr : min k (max 2 (q - 1)) ≤ r) :
    ∃ (π : Fin m → Equiv.Perm (Fin (r * d))) (f : Fin n → Fin (r * d) → Fin q),
      (∀ x y, Relation.ReflTransGen (joined src dst (r * d) π) x y) ∧
      (∀ e t, R e (f (src e) t) (f (dst e) (π e t))) ∧
      ∀ v c, (Finset.univ.filter (fun t => f v t = c)).card = r * P v c := by
  have hr_pos : 0 < r := by omega
  obtain ⟨πk, fk, hconn_k, hRk, hfk⟩ := hposs_k
  -- Extract scale-k edge count tables Mk e i j!
  let Mk : Fin m → Fin q → Fin q → Nat := fun e i j =>
    (Finset.univ.filter (fun t : Fin (k * d) => fk (src e) t = i ∧ fk (dst e) (πk e t) = j)).card
  have hMk_r : ∀ e i, (∑ j, Mk e i j) = k * P (src e) i := by
    intro e i
    rw [← hfk (src e) i]
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin q)) : Set (Fin q))
        (fun j => Finset.univ.filter (fun t : Fin (k * d) => fk (src e) t = i ∧ fk (dst e) (πk e t) = j)) := by
      intro j1 _ j2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro t h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext t
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨_, h1, _⟩ => h1, fun h1 => ⟨fk (dst e) (πk e t), h1, rfl⟩⟩
  have hMk_c : ∀ e j, (∑ i, Mk e i j) = k * P (dst e) j := by
    intro e j
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin q)) : Set (Fin q))
        (fun i => Finset.univ.filter (fun t : Fin (k * d) => fk (src e) t = i ∧ fk (dst e) (πk e t) = j)) := by
      intro i1 _ i2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro t h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    rw [← Finset.card_biUnion hdisj, ← hfk (dst e) j]
    refine Finset.card_bij (fun t _ => πk e t) ?_ ?_ ?_
    · intro t ht
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩
    · intro t1 _ t2 _ heq; exact (πk e).injective heq
    · intro s hs
      refine ⟨(πk e).symm s, ?_, (πk e).apply_symm_apply s⟩
      refine Finset.mem_biUnion.mpr ⟨fk (src e) ((πk e).symm s), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_⟩⟩
      rw [(πk e).apply_symm_apply]; exact (Finset.mem_filter.mp hs).2
  have hMk_R : ∀ e i j, 0 < Mk e i j → R e i j := by
    intro e i j hpos
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
    have ⟨h1, h2⟩ := (Finset.mem_filter.mp ht).2
    rw [← h1, ← h2]; exact hRk e t
  -- For each edge e, decompose Mk e into k scale-1 tables and select scale-r table T e!
  have hTe_ex : ∀ e : Fin m, ∃ Te : Fin q → Fin q → Nat,
      (∀ i, (∑ j, Te i j) = r * P (src e) i) ∧
      (∀ j, (∑ i, Te i j) = r * P (dst e) j) ∧
      (∀ i j, 0 < Te i j → R e i j) ∧
      (∀ i j, 0 < Mk e i j →
        Relation.ReflTransGen (fun u v : Fin q ⊕ Fin q => match u, v with
          | Sum.inl a, Sum.inr b => 0 < Te a b
          | Sum.inr b, Sum.inl a => 0 < Te a b
          | _, _ => False) (Sum.inl i) (Sum.inr j)) := by
    intro e
    obtain ⟨A, hAr, hAc, hAsum⟩ := decomp_table (P (src e)) (P (dst e)) k (Mk e) (hMk_r e) (hMk_c e)
    have ha_pos : ∃ i, 0 < P (src e) i := by
      have hd' : (∑ i, P (src e) i) ≠ 0 := by rw [hP (src e)]; omega
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd'
      exact ⟨i, Nat.pos_of_ne_zero hi⟩
    obtain ⟨Te, hTr, hTc, hTsup, hTreach⟩ := select_tables hq hk (P (src e)) (P (dst e)) ha_pos A hAr hAc hr
    refine ⟨Te, hTr, hTc, fun i j hp => ?_, fun i j hp => ?_⟩
    · obtain ⟨s, hs⟩ := hTsup i j hp
      apply hMk_R e i j
      rw [← hAsum i j]
      exact lt_of_lt_of_le hs (Finset.single_le_sum (f := fun s' => A s' i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))
    · rw [← hAsum i j] at hp
      obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hp)
      exact hTreach (Sum.inl i) (Sum.inr j)
        (Relation.ReflTransGen.single ⟨s, Finset.mem_univ s, Nat.pos_of_ne_zero hs⟩)
  let T : Fin m → Fin q → Fin q → Nat := fun e => Classical.choose (hTe_ex e)
  have hT_spec : ∀ e, (∀ i, (∑ j, T e i j) = r * P (src e) i) ∧
      (∀ j, (∑ i, T e i j) = r * P (dst e) j) ∧
      (∀ i j, 0 < T e i j → R e i j) ∧
      (∀ i j, 0 < Mk e i j →
        Relation.ReflTransGen (fun u v : Fin q ⊕ Fin q => match u, v with
          | Sum.inl a, Sum.inr b => 0 < T e a b
          | Sum.inr b, Sum.inl a => 0 < T e a b
          | _, _ => False) (Sum.inl i) (Sum.inr j)) := fun e => Classical.choose_spec (hTe_ex e)
  -- Show color-vertex graph of T is connected on {(v, c) | 0 < P v c}!
  have hTconn : ∀ x y : Fin n × Fin q, 0 < P x.1 x.2 → 0 < P y.1 y.2 →
      Relation.ReflTransGen (fun u v : Fin n × Fin q => ∃ e,
        (u.1 = src e ∧ v.1 = dst e ∧ 0 < T e u.2 v.2) ∨
        (v.1 = src e ∧ u.1 = dst e ∧ 0 < T e v.2 u.2)) x y := by
    intro ⟨vx, cx⟩ ⟨vy, cy⟩ hPx hPy
    have hcx : 0 < (Finset.univ.filter (fun t => fk vx t = cx)).card := by rw [hfk vx cx]; exact Nat.mul_pos hk hPx
    have hcy : 0 < (Finset.univ.filter (fun t => fk vy t = cy)).card := by rw [hfk vy cy]; exact Nat.mul_pos hk hPy
    obtain ⟨tx, htx⟩ := Finset.card_pos.mp hcx
    obtain ⟨ty, hty⟩ := Finset.card_pos.mp hcy
    have hfx : fk vx tx = cx := (Finset.mem_filter.mp htx).2
    have hfy : fk vy ty = cy := (Finset.mem_filter.mp hty).2
    -- Lift any edge e's bipartite path in T e to a path in the global color-vertex graph!
    have hlift_e : ∀ (e : Fin m) (u v : Fin q ⊕ Fin q),
        Relation.ReflTransGen (fun a b : Fin q ⊕ Fin q => match a, b with
          | Sum.inl i, Sum.inr j => 0 < T e i j
          | Sum.inr j, Sum.inl i => 0 < T e i j
          | _, _ => False) u v →
        Relation.ReflTransGen (fun a b : Fin n × Fin q => ∃ e',
          (a.1 = src e' ∧ b.1 = dst e' ∧ 0 < T e' a.2 b.2) ∨
          (b.1 = src e' ∧ a.1 = dst e' ∧ 0 < T e' b.2 a.2))
          (Sum.elim (fun i => (src e, i)) (fun j => (dst e, j)) u)
          (Sum.elim (fun i => (src e, i)) (fun j => (dst e, j)) v) := by
      intro e u v hp
      induction hp with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a b _ hstep ih' =>
        refine ih'.tail ?_
        cases a <;> cases b
        · exact False.elim hstep
        · exact ⟨e, Or.inl ⟨rfl, rfl, hstep⟩⟩
        · exact ⟨e, Or.inr ⟨rfl, rfl, hstep⟩⟩
        · exact False.elim hstep
    -- Project the lift walk (vx, tx) ~> (vy, ty) to a global T-walk!
    have hproj : ∀ {a b : Fin n × Fin (k * d)},
        Relation.ReflTransGen (joined src dst (k * d) πk) a b →
        Relation.ReflTransGen (fun u v : Fin n × Fin q => ∃ e,
          (u.1 = src e ∧ v.1 = dst e ∧ 0 < T e u.2 v.2) ∨
          (v.1 = src e ∧ u.1 = dst e ∧ 0 < T e v.2 u.2))
          (a.1, fk a.1 a.2) (b.1, fk b.1 b.2) := by
      intro a b hp
      induction hp with
      | refl => exact Relation.ReflTransGen.refl
      | @tail u w _ hstep ih' =>
        refine ih'.trans ?_
        rcases hstep with ⟨e, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
        · have hpos : 0 < Mk e (fk u.1 u.2) (fk w.1 w.2) := by
            refine Finset.card_pos.mpr ⟨u.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
            · rw [← h1]
            · rw [h3, ← h2]
          have hbp := (hT_spec e).2.2.2 _ _ hpos
          have hl := hlift_e e (Sum.inl (fk u.1 u.2)) (Sum.inr (fk w.1 w.2)) hbp
          simpa only [Sum.elim_inl, Sum.elim_inr, ← h1, ← h2] using hl
        · have hpos : 0 < Mk e (fk w.1 w.2) (fk u.1 u.2) := by
            refine Finset.card_pos.mpr ⟨w.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
            · rw [← h1]
            · rw [h3, ← h2]
          have hbp := (hT_spec e).2.2.2 _ _ hpos
          have hl := hlift_e e (Sum.inl (fk w.1 w.2)) (Sum.inr (fk u.1 u.2)) hbp
          have hsym_g : ∀ p1 p2 : Fin n × Fin q,
              (∃ e', (p1.1 = src e' ∧ p2.1 = dst e' ∧ 0 < T e' p1.2 p2.2) ∨
                (p2.1 = src e' ∧ p1.1 = dst e' ∧ 0 < T e' p2.2 p1.2)) →
              (∃ e', (p2.1 = src e' ∧ p1.1 = dst e' ∧ 0 < T e' p2.2 p1.2) ∨
                (p1.1 = src e' ∧ p2.1 = dst e' ∧ 0 < T e' p1.2 p2.2)) := by
            rintro p1 p2 ⟨e', h | h⟩; exact ⟨e', Or.inr h⟩; exact ⟨e', Or.inl h⟩
          have hl' := reach_symm hsym_g hl
          simpa only [Sum.elim_inl, Sum.elim_inr, ← h1, ← h2] using hl'
    have hres := hproj (hconn_k (vx, tx) (vy, ty))
    rwa [hfx, hfy] at hres
  exact connected_of_table src dst hn hd hr_pos (by omega) h2ec R P hP T
    (fun e => (hT_spec e).1) (fun e => (hT_spec e).2.1) (fun e => (hT_spec e).2.2.1) hTconn


-- =========================================================================
-- PART 5: Companion Theorem L-lib-2334 (q = 3 characterization + r >= 2)
-- =========================================================================

private lemma main_2334 (n m d : Nat) (src dst : Fin m → Fin n)
    (hn : 0 < n) (hd : 0 < d) (hloop : ∀ e, src e ≠ dst e)
    (h2ec : ∀ v : Fin n, ∃ e, (src e = v ∨ dst e = v) ∧
      Relation.ReflTransGen (adjWithout src dst e) (src e) (dst e))
    (_τ : Fin m → Equiv.Perm (Fin 3)) (R : Fin m → Fin 3 → Fin 3 → Prop)
    (P : Fin n → Fin 3 → Nat) (_hτ : ∀ e i, ¬ R e i (_τ e i))
    (hP : ∀ v, (∑ c, P v c) = d) :
    let tab := fun (e : Fin m) (T : Fin 3 → Fin 3 → Nat) =>
      (∀ i, (∑ j, T i j) = P (src e) i ∧ (∑ j, T j i) = P (dst e) i) ∧
      (∀ i j, 0 < T i j → R e i j)
    let active := fun (e : Fin m) (i j : Fin 3) =>
      ∃ T, tab e T ∧ 0 < T i j
    let link := fun (x y : Fin n × Fin 3) => ∃ e,
      (x.1 = src e ∧ y.1 = dst e ∧ active e x.2 y.2) ∨
      (y.1 = src e ∧ x.1 = dst e ∧ active e y.2 x.2)
    let possible := fun (r : Nat) => ∃ (π : Fin m → Equiv.Perm (Fin (r * d)))
      (f : Fin n → Fin (r * d) → Fin 3),
      (∀ x y, Relation.ReflTransGen (joined src dst (r * d) π) x y) ∧
      (∀ e t, R e (f (src e) t) (f (dst e) (π e t))) ∧
      ∀ v c, (Finset.univ.filter (fun t => f v t = c)).card = r * P v c
    ((∃ r : Nat, 0 < r ∧ possible r) ↔
      (∀ e, ∃ T, tab e T) ∧ (∀ x y : Fin n × Fin 3,
        0 < P x.1 x.2 → 0 < P y.1 y.2 → Relation.ReflTransGen link x y)) ∧
    ((∃ r : Nat, 0 < r ∧ possible r) → ∀ r : Nat, 2 ≤ r → possible r) := by
  intro tab active link possible
  constructor
  · constructor
    · rintro ⟨r, hr, πr, fr, hconn_r, hRr, hfr⟩
      let Mr : Fin m → Fin 3 → Fin 3 → Nat := fun e i j =>
        (Finset.univ.filter (fun t : Fin (r * d) => fr (src e) t = i ∧ fr (dst e) (πr e t) = j)).card
      have hMr_r : ∀ e i, (∑ j, Mr e i j) = r * P (src e) i := by
        intro e i
        rw [← hfr (src e) i]
        have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))
            (fun j => Finset.univ.filter (fun t : Fin (r * d) => fr (src e) t = i ∧ fr (dst e) (πr e t) = j)) := by
          intro j1 _ j2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro t h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
        rw [← Finset.card_biUnion hdisj]
        congr 1; ext t
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨_, h1, _⟩ => h1, fun h1 => ⟨fr (dst e) (πr e t), h1, rfl⟩⟩
      have hMr_c : ∀ e j, (∑ i, Mr e i j) = r * P (dst e) j := by
        intro e j
        have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))
            (fun i => Finset.univ.filter (fun t : Fin (r * d) => fr (src e) t = i ∧ fr (dst e) (πr e t) = j)) := by
          intro i1 _ i2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro t h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
        rw [← Finset.card_biUnion hdisj, ← hfr (dst e) j]
        refine Finset.card_bij (fun t _ => πr e t) ?_ ?_ ?_
        · intro t ht; obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ht
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩
        · intro t1 _ t2 _ heq; exact (πr e).injective heq
        · intro s hs
          refine ⟨(πr e).symm s, ?_, (πr e).apply_symm_apply s⟩
          refine Finset.mem_biUnion.mpr ⟨fr (src e) ((πr e).symm s), Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_⟩⟩
          rw [(πr e).apply_symm_apply]; exact (Finset.mem_filter.mp hs).2
      have hMr_R : ∀ e i j, 0 < Mr e i j → R e i j := by
        intro e i j hpos
        obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp ht).2
        rw [← h1, ← h2]; exact hRr e t
      have hdec : ∀ e, ∃ A : Fin r → Fin 3 → Fin 3 → Nat,
          (∀ s, tab e (A s)) ∧ (∀ i j, (∑ s, A s i j) = Mr e i j) := by
        intro e
        obtain ⟨A, hAr, hAc, hAsum⟩ := decomp_table (P (src e)) (P (dst e)) r (Mr e) (hMr_r e) (hMr_c e)
        refine ⟨A, fun s => ⟨fun i => ⟨hAr s i, hAc s i⟩, fun i j hp => ?_⟩, hAsum⟩
        apply hMr_R e i j
        rw [← hAsum i j]
        exact lt_of_lt_of_le hp (Finset.single_le_sum (f := fun s' => A s' i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))
      have hMr_act : ∀ e i j, 0 < Mr e i j → active e i j := by
        intro e i j hpos
        obtain ⟨A, hAtab, hAsum⟩ := hdec e
        rw [← hAsum i j] at hpos
        obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
        exact ⟨A s, hAtab s, Nat.pos_of_ne_zero hs⟩
      refine ⟨fun e => by obtain ⟨A, hAtab, _⟩ := hdec e; exact ⟨A ⟨0, hr⟩, hAtab ⟨0, hr⟩⟩, ?_⟩
      intro ⟨vx, cx⟩ ⟨vy, cy⟩ hPx hPy
      have hcx : 0 < (Finset.univ.filter (fun t => fr vx t = cx)).card := by rw [hfr vx cx]; exact Nat.mul_pos hr hPx
      have hcy : 0 < (Finset.univ.filter (fun t => fr vy t = cy)).card := by rw [hfr vy cy]; exact Nat.mul_pos hr hPy
      obtain ⟨tx, htx⟩ := Finset.card_pos.mp hcx
      obtain ⟨ty, hty⟩ := Finset.card_pos.mp hcy
      have hfx : fr vx tx = cx := (Finset.mem_filter.mp htx).2
      have hfy : fr vy ty = cy := (Finset.mem_filter.mp hty).2
      have hproj : ∀ {a b : Fin n × Fin (r * d)},
          Relation.ReflTransGen (joined src dst (r * d) πr) a b →
          Relation.ReflTransGen link (a.1, fr a.1 a.2) (b.1, fr b.1 b.2) := by
        intro a b hp
        induction hp with
        | refl => exact Relation.ReflTransGen.refl
        | @tail u w _ hstep ih =>
          refine ih.tail ?_
          rcases hstep with ⟨e, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
          · refine ⟨e, Or.inl ⟨h1, h2, hMr_act e _ _ ?_⟩⟩
            refine Finset.card_pos.mpr ⟨u.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
            · rw [← h1]
            · rw [h3, ← h2]
          · refine ⟨e, Or.inr ⟨h1, h2, hMr_act e _ _ ?_⟩⟩
            refine Finset.card_pos.mpr ⟨w.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
            · rw [← h1]
            · rw [h3, ← h2]
      have hres := hproj (hconn_r (vx, tx) (vy, ty))
      rwa [hfx, hfy] at hres
    · rintro ⟨htab_ex, hlink_conn⟩
      refine ⟨9, by omega, ?_⟩
      let pick : Fin m → Fin 3 × Fin 3 → Fin 3 → Fin 3 → Nat := fun e p =>
        if h : active e p.1 p.2 then Classical.choose h else Classical.choose (htab_ex e)
      have hpick_tab : ∀ e p, tab e (pick e p) := by
        intro e p; dsimp only [pick]; split_ifs with h
        · exact (Classical.choose_spec h).1
        · exact Classical.choose_spec (htab_ex e)
      have hpick_pos : ∀ e i j, active e i j → 0 < pick e (i, j) i j := by
        intro e i j h; dsimp only [pick]; rw [dif_pos h]; exact (Classical.choose_spec h).2
      let T9 : Fin m → Fin 3 → Fin 3 → Nat := fun e a b => ∑ p : Fin 3 × Fin 3, pick e p a b
      have hT9_r : ∀ e a, (∑ b, T9 e a b) = 9 * P (src e) a := by
        intro e a; dsimp only [T9]
        rw [Finset.sum_comm]
        have : ∀ p : Fin 3 × Fin 3, (∑ b, pick e p a b) = P (src e) a := fun p => ((hpick_tab e p).1 a).1
        simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
      have hT9_c : ∀ e b, (∑ a, T9 e a b) = 9 * P (dst e) b := by
        intro e b; dsimp only [T9]
        rw [Finset.sum_comm]
        have : ∀ p : Fin 3 × Fin 3, (∑ a, pick e p a b) = P (dst e) b := fun p => ((hpick_tab e p).1 b).2
        simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
      have hT9_R : ∀ e a b, 0 < T9 e a b → R e a b := by
        intro e a b hpos; dsimp only [T9] at hpos
        obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
        exact (hpick_tab e p).2 a b (Nat.pos_of_ne_zero hp)
      have hT9_act : ∀ e a b, active e a b → 0 < T9 e a b := by
        intro e a b hact; dsimp only [T9]
        exact lt_of_lt_of_le (hpick_pos e a b hact)
          (Finset.single_le_sum (f := fun p : Fin 3 × Fin 3 => pick e p a b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (a, b)))
      have hT9_conn : ∀ x y : Fin n × Fin 3, 0 < P x.1 x.2 → 0 < P y.1 y.2 →
          Relation.ReflTransGen (fun u v : Fin n × Fin 3 => ∃ e,
            (u.1 = src e ∧ v.1 = dst e ∧ 0 < T9 e u.2 v.2) ∨
            (v.1 = src e ∧ u.1 = dst e ∧ 0 < T9 e v.2 u.2)) x y := by
        intro x y hPx hPy
        apply rtg_mono _ (hlink_conn x y hPx hPy)
        rintro u v ⟨e, ⟨h1, h2, hact⟩ | ⟨h1, h2, hact⟩⟩
        · exact ⟨e, Or.inl ⟨h1, h2, hT9_act e _ _ hact⟩⟩
        · exact ⟨e, Or.inr ⟨h1, h2, hT9_act e _ _ hact⟩⟩
      exact connected_of_table src dst hn hd (by omega) (by omega) h2ec R P hP T9 hT9_r hT9_c hT9_R hT9_conn
  · rintro ⟨k, hk, hpk⟩ r hr
    exact main_2360 n m 3 d src dst hn hd hloop h2ec R P hP (by omega) k hk hpk r (by omega)

end PEqualNP.Outside.L_lib_2334_aux

theorem PEqualNP.Outside.L_lib_2334 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (n m d : Nat) (src dst : Fin m → Fin n), 0 < n → 0 < d → (∀ e, src e ≠ dst e) →
      let adjWithout := fun (e : Fin m) (x y : Fin n) =>
        ∃ j : Fin m, j ≠ e ∧ ((src j = x ∧ dst j = y) ∨ (src j = y ∧ dst j = x))
      (∀ v : Fin n, ∃ e, (src e = v ∨ dst e = v) ∧
        Relation.ReflTransGen (adjWithout e) (src e) (dst e)) →
      let joined := fun (s : Nat) (π : Fin m → Equiv.Perm (Fin s))
          (x y : Fin n × Fin s) =>
        ∃ e, (x.1 = src e ∧ y.1 = dst e ∧ π e x.2 = y.2) ∨
          (y.1 = src e ∧ x.1 = dst e ∧ π e y.2 = x.2)
      ∀ (τ : Fin m → Equiv.Perm (Fin 3)) (R : Fin m → Fin 3 → Fin 3 → Prop)
        (P : Fin n → Fin 3 → Nat), (∀ e i, ¬ R e i (τ e i)) → (∀ v, (∑ c, P v c) = d) →
        let tab := fun (e : Fin m) (T : Fin 3 → Fin 3 → Nat) =>
          (∀ i, (∑ j, T i j) = P (src e) i ∧ (∑ j, T j i) = P (dst e) i) ∧
          (∀ i j, 0 < T i j → R e i j)
        let active := fun (e : Fin m) (i j : Fin 3) =>
          ∃ T, tab e T ∧ 0 < T i j
        let link := fun (x y : Fin n × Fin 3) => ∃ e,
          (x.1 = src e ∧ y.1 = dst e ∧ active e x.2 y.2) ∨
          (y.1 = src e ∧ x.1 = dst e ∧ active e y.2 x.2)
        let possible := fun (r : Nat) => ∃ (π : Fin m → Equiv.Perm (Fin (r*d)))
          (f : Fin n → Fin (r*d) → Fin 3),
          (∀ x y, Relation.ReflTransGen (joined (r*d) π) x y) ∧
          (∀ e t, R e (f (src e) t) (f (dst e) (π e t))) ∧
          ∀ v c, (Finset.univ.filter (fun t => f v t = c)).card = r * P v c
        ((∃ r : Nat, 0 < r ∧ possible r) ↔
          (∀ e, ∃ T, tab e T) ∧ (∀ x y : Fin n × Fin 3,
            0 < P x.1 x.2 → 0 < P y.1 y.2 → Relation.ReflTransGen link x y)) ∧
        ((∃ r : Nat, 0 < r ∧ possible r) → ∀ r : Nat, 2 ≤ r → possible r) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  dsimp only
  intro n m d src dst hn hd hloop h2ec τ R P hτ hP
  have hmain := PEqualNP.Outside.L_lib_2334_aux.main_2334 n m d src dst hn hd hloop h2ec τ R P hτ hP
  dsimp only at hmain
  have hposs_iff : ∀ r : Nat,
      (∃ (π : Fin m → Equiv.Perm (Fin (r * d))) (f : Fin n → Fin (r * d) → Fin 3),
        (∀ x y, Relation.ReflTransGen (PEqualNP.Outside.L_lib_2334_aux.joined src dst (r * d) π) x y) ∧
        (∀ e t, R e (f (src e) t) (f (dst e) (π e t))) ∧
        ∀ v c, (Finset.univ.filter (fun t => f v t = c)).card = r * P v c) ↔
      (∃ (π : Fin m → Equiv.Perm (Fin (r * d))) (f : Fin n → Fin (r * d) → Fin 3),
        (∀ x y, Relation.ReflTransGen (PEqualNP.Outside.L_lib_2334_aux.joined src dst (r * d) π) x y) ∧
        (∀ e t, R e (f (src e) t) (f (dst e) (π e t))) ∧
        ∀ v c, (@Finset.filter (Fin (r * d)) (fun t => f v t = c) (fun _ => instDecidableEqFin _ _ _) Finset.univ).card = r * P v c) := by
    intro r
    constructor <;> rintro ⟨π, f, h1, h2, h3⟩ <;> refine ⟨π, f, h1, h2, fun v c => ?_⟩ <;> convert h3 v c
  constructor
  · constructor
    · rintro ⟨r, hr, hpr⟩; exact hmain.1.mp ⟨r, hr, (hposs_iff r).mp hpr⟩
    · intro h; obtain ⟨r, hr, hpr⟩ := hmain.1.mpr h; exact ⟨r, hr, (hposs_iff r).mpr hpr⟩
  · rintro ⟨k, hk, hpk⟩ r hr
    exact (hposs_iff r).mpr (hmain.2 ⟨k, hk, (hposs_iff k).mp hpk⟩ r hr)
