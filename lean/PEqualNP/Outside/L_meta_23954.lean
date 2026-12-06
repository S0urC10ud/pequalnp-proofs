import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

namespace PEqualNP.Outside.L_meta_23954

private def dcEdge (u v : Fin 4) : Bool :=
  decide (v.val ≠ u.val ∧ v.val ≠ (u.val + 1) % 4)

private lemma pair_card_le2 (a b : Fin 8) : ({a, b} : Finset (Fin 8)).card ≤ 2 := by
  calc ({a, b} : Finset (Fin 8)).card ≤ ({b} : Finset (Fin 8)).card + 1 := Finset.card_insert_le a {b}
    _ = 2 := by simp

private lemma sdiff_card_le2 (a b : Fin 8) (N : Finset (Fin 8)) :
    (({a, b} : Finset (Fin 8)) \ N).card ≤ 2 :=
  le_trans (Finset.card_le_card Finset.sdiff_subset) (pair_card_le2 a b)

private lemma inter_card_le2 (a b : Fin 8) (N : Finset (Fin 8)) :
    (({a, b} : Finset (Fin 8)) ∩ N).card ≤ 2 :=
  le_trans (Finset.card_le_card Finset.inter_subset_left) (pair_card_le2 a b)

private lemma castAdd_ne_natAdd (u v : Fin 4) : Fin.castAdd 4 u ≠ Fin.natAdd 4 v := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private lemma dc_exists_nonedge_R (u : Fin 4) : ∃ v : Fin 4, dcEdge u v = false :=
  ⟨u, by simp [dcEdge]⟩

private lemma dc_exists_edge_R (u : Fin 4) : ∃ v : Fin 4, dcEdge u v = true := by
  fin_cases u <;> [exact ⟨2, by decide⟩; exact ⟨3, by decide⟩; exact ⟨0, by decide⟩; exact ⟨1, by decide⟩]

private lemma dc_exists_nonedge_L (v : Fin 4) : ∃ u : Fin 4, dcEdge u v = false :=
  ⟨v, by simp [dcEdge]⟩

private lemma dc_exists_edge_L (v : Fin 4) : ∃ u : Fin 4, dcEdge u v = true := by
  fin_cases v <;> [exact ⟨2, by decide⟩; exact ⟨3, by decide⟩; exact ⟨0, by decide⟩; exact ⟨1, by decide⟩]

private lemma dc_unique_nonedges_R (u1 u2 : Fin 4)
    (h : ∀ v : Fin 4, dcEdge u1 v = false → dcEdge u2 v = false) : u1 = u2 := by
  fin_cases u1 <;> fin_cases u2 <;> first | rfl | (exfalso; revert h; decide)

private lemma dc_unique_nonedges_L (v1 v2 : Fin 4)
    (h : ∀ u : Fin 4, dcEdge u v1 = false → dcEdge u v2 = false) : v1 = v2 := by
  fin_cases v1 <;> fin_cases v2 <;> first | rfl | (exfalso; revert h; decide)

private lemma main_proof :
∀ (N : Finset (Fin 8)) (H α β : Finset (Fin 8) → Bool),
  N.Nonempty → Nᶜ.Nonempty → H ∅ = false →
  (∀ S T : Finset (Fin 8), S ⊆ T → T.card ≤ 2 → H S = true → H T = true) →
  (∀ S T : Finset (Fin 8), S ⊆ T → T.card ≤ 2 → α S = true → α T = true) →
  (∀ S T : Finset (Fin 8), S ⊆ T → T.card ≤ 2 → β S = true → β T = true) →
  (∀ S : Finset (Fin 8), S.card ≤ 2 → β S = true → α S = true) →
  (N.card = 2 → ∀ a ∈ N, ∀ b ∈ N, H {a} = H {b}) →
  ((∀ a, a ∉ N → α {a} = false) → ∀ a b c d, a ∉ N → b ∉ N → c ∉ N → d ∉ N →
      α {a, b} = true → α {c, b} = true → α {c, d} = true → α {a, d} = true) →
  ¬ (∀ u v : Fin 4,
      decide (v.val ≠ u.val ∧ v.val ≠ (u.val + 1) % 4) =
        (β ({Fin.castAdd 4 u, Fin.natAdd 4 v} \ N) ||
          (!H ({Fin.castAdd 4 u, Fin.natAdd 4 v} ∩ N) && α ({Fin.castAdd 4 u, Fin.natAdd 4 v} \ N)))) := by
  intro N H α β hNne hNcne hH0 hHm hαm hβm hβα _ _ hEq
  -- Step 1: β ∅ = false
  have hβ0 : β ∅ = false := by
    cases h : β ∅
    · rfl
    · exfalso
      have h00 := hEq 0 0
      have hβt : β ({Fin.castAdd 4 (0 : Fin 4), Fin.natAdd 4 (0 : Fin 4)} \ N) = true :=
        hβm ∅ _ (Finset.empty_subset _) (sdiff_card_le2 _ _ N) h
      rw [hβt] at h00
      simp at h00
  -- Step 2: ∀ a ∉ N, β {a} = false
  have hβ1 : ∀ a : Fin 8, a ∉ N → β {a} = false := by
    intro a haN
    cases h : β {a}
    · rfl
    · exfalso
      by_cases ha4 : a.val < 4
      · let u : Fin 4 := ⟨a.val, ha4⟩
        have hau : Fin.castAdd 4 u = a := Fin.ext rfl
        have h0 := hEq u u
        have hsub : {a} ⊆ ({Fin.castAdd 4 u, Fin.natAdd 4 u} \ N) := by
          rw [Finset.singleton_subset_iff, Finset.mem_sdiff, hau]
          exact ⟨by simp, haN⟩
        have hβt := hβm {a} _ hsub (sdiff_card_le2 _ _ N) h
        rw [hβt] at h0; simp at h0
      · let v : Fin 4 := ⟨a.val - 4, by omega⟩
        have hav : Fin.natAdd 4 v = a := Fin.ext (by simp [v]; omega)
        have h0 := hEq v v
        have hsub : {a} ⊆ ({Fin.castAdd 4 v, Fin.natAdd 4 v} \ N) := by
          rw [Finset.singleton_subset_iff, Finset.mem_sdiff, hav]
          exact ⟨by simp, haN⟩
        have hβt := hβm {a} _ hsub (sdiff_card_le2 _ _ N) h
        rw [hβt] at h0; simp at h0
  -- Helper: split Fin 8 into L (castAdd 4 u) or R (natAdd 4 v)
  have hsplit8 : ∀ x : Fin 8, (∃ u : Fin 4, Fin.castAdd 4 u = x) ∨ (∃ v : Fin 4, Fin.natAdd 4 v = x) := by
    intro x
    by_cases h : x.val < 4
    · exact Or.inl ⟨⟨x.val, h⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨x.val - 4, by omega⟩, Fin.ext (by simp; omega)⟩
  -- Helper: evaluate sdiff and inter for u_L, v_R
  have hsdiff_NN : ∀ u v : Fin 4, Fin.castAdd 4 u ∈ N → Fin.natAdd 4 v ∈ N →
      ({Fin.castAdd 4 u, Fin.natAdd 4 v} : Finset (Fin 8)) \ N = ∅ := by
    intro u v hu hv
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_and]
    rintro (rfl | rfl) <;> [exact fun h => h hu; exact fun h => h hv]
  have hsdiff_NcNc : ∀ u v : Fin 4, Fin.castAdd 4 u ∉ N → Fin.natAdd 4 v ∉ N →
      ({Fin.castAdd 4 u, Fin.natAdd 4 v} : Finset (Fin 8)) ∩ N = ∅ := by
    intro u v hu hv
    ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_and]
    rintro (rfl | rfl) <;> [exact hu; exact hv]
  have hsdiff_NNc : ∀ u v : Fin 4, Fin.castAdd 4 u ∈ N → Fin.natAdd 4 v ∉ N →
      ({Fin.castAdd 4 u, Fin.natAdd 4 v} : Finset (Fin 8)) \ N = {Fin.natAdd 4 v} ∧
      ({Fin.castAdd 4 u, Fin.natAdd 4 v} : Finset (Fin 8)) ∩ N = {Fin.castAdd 4 u} := by
    intro u v hu hv
    constructor
    · ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hx⟩
        · exact absurd hu hx
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, hv⟩
    · ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hx⟩
        · rfl
        · exact absurd hx hv
      · rintro rfl; exact ⟨Or.inl rfl, hu⟩
  have hsdiff_NcN : ∀ u v : Fin 4, Fin.castAdd 4 u ∉ N → Fin.natAdd 4 v ∈ N →
      ({Fin.castAdd 4 u, Fin.natAdd 4 v} : Finset (Fin 8)) \ N = {Fin.castAdd 4 u} ∧
      ({Fin.castAdd 4 u, Fin.natAdd 4 v} : Finset (Fin 8)) ∩ N = {Fin.natAdd 4 v} := by
    intro u v hu hv
    constructor
    · ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hx⟩
        · rfl
        · exact absurd hv hx
      · rintro rfl; exact ⟨Or.inl rfl, hu⟩
    · ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hx⟩
        · exact absurd hx hu
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, hv⟩
  -- Now split on α ∅!
  cases hα0 : α ∅
  · -- Case 2: α ∅ = false
    -- Sub-fact: no edge inside N × N
    have hno_NN : ∀ u v : Fin 4, Fin.castAdd 4 u ∈ N → Fin.natAdd 4 v ∈ N → dcEdge u v = false := by
      intro u v hu hv
      have h := hEq u v
      rw [hsdiff_NN u v hu hv, hβ0, hα0] at h
      simpa [dcEdge] using h
    -- Split on whether ∃ a ∉ N, α {a} = true
    by_cases hexα : ∃ a : Fin 8, a ∉ N ∧ α {a} = true
    · rcases hexα with ⟨a, haN, hαa⟩
      rcases hsplit8 a with ⟨u0, rfl⟩ | ⟨v0, rfl⟩
      · -- u0_L ∉ N, α {u0_L} = true
        -- Every non-edge v of u0 must lie in N, and have H {v_R} = true!
        have hv_in : ∀ v : Fin 4, dcEdge u0 v = false →
            Fin.natAdd 4 v ∈ N ∧ H {Fin.natAdd 4 v} = true := by
          intro v hne
          by_cases hvN : Fin.natAdd 4 v ∈ N
          · have h := hEq u0 v
            rcases hsdiff_NcN u0 v haN hvN with ⟨hsd, hin⟩
            rw [hsd, hin, hβ1 _ haN, hαa] at h
            change dcEdge u0 v = _ at h
            rw [hne] at h
            simp only [Bool.false_or, Bool.and_true, Bool.false_eq, Bool.not_eq_false'] at h
            exact ⟨hvN, h⟩
          · exfalso
            have h := hEq u0 v
            rw [hsdiff_NcNc u0 v haN hvN, hH0] at h
            have hsub : {Fin.castAdd 4 u0} ⊆ ({Fin.castAdd 4 u0, Fin.natAdd 4 v} \ N) := by
              rw [Finset.singleton_subset_iff, Finset.mem_sdiff]; exact ⟨by simp, haN⟩
            have hαt := hαm _ _ hsub (sdiff_card_le2 _ _ N) hαa
            rw [hαt] at h
            change dcEdge u0 v = _ at h
            rw [hne] at h
            simp at h
        -- Every u ≠ u0 must have u_L ∈ N!
        have hall_L : ∀ u : Fin 4, u ≠ u0 → Fin.castAdd 4 u ∈ N := by
          intro u hu_ne
          by_contra huN
          apply hu_ne
          apply (dc_unique_nonedges_R u0 u ?_).symm
          intro v hne
          rcases hv_in v hne with ⟨hvN, hHv⟩
          have h := hEq u v
          rcases hsdiff_NcN u v huN hvN with ⟨hsd, hin⟩
          rw [hsd, hin, hβ1 _ huN, hHv] at h
          simpa [dcEdge] using h
        -- Pick non-edge v1 = u0 of u0 (in N), and edge u1 of v1; u1 ≠ u0 so u1_L ∈ N -> edge in N!
        have hv1N : Fin.natAdd 4 u0 ∈ N := (hv_in u0 (by simp [dcEdge])).1
        rcases dc_exists_edge_L u0 with ⟨u1, hu1e⟩
        have hu1_ne : u1 ≠ u0 := by
          intro heq; subst heq; simp [dcEdge] at hu1e
        have hu1N := hall_L u1 hu1_ne
        have hcontra := hno_NN u1 u0 hu1N hv1N
        rw [hu1e] at hcontra; cases hcontra
      · -- Symmetric: v0_R ∉ N, α {v0_R} = true
        have hu_in : ∀ u : Fin 4, dcEdge u v0 = false →
            Fin.castAdd 4 u ∈ N ∧ H {Fin.castAdd 4 u} = true := by
          intro u hne
          by_cases huN : Fin.castAdd 4 u ∈ N
          · have h := hEq u v0
            rcases hsdiff_NNc u v0 huN haN with ⟨hsd, hin⟩
            rw [hsd, hin, hβ1 _ haN, hαa] at h
            change dcEdge u v0 = _ at h
            rw [hne] at h
            simp only [Bool.false_or, Bool.and_true, Bool.false_eq, Bool.not_eq_false'] at h
            exact ⟨huN, h⟩
          · exfalso
            have h := hEq u v0
            rw [hsdiff_NcNc u v0 huN haN, hH0] at h
            have hsub : {Fin.natAdd 4 v0} ⊆ ({Fin.castAdd 4 u, Fin.natAdd 4 v0} \ N) := by
              rw [Finset.singleton_subset_iff, Finset.mem_sdiff]; exact ⟨by simp, haN⟩
            have hαt := hαm _ _ hsub (sdiff_card_le2 _ _ N) hαa
            rw [hαt] at h
            change dcEdge u v0 = _ at h
            rw [hne] at h
            simp at h
        have hall_R : ∀ v : Fin 4, v ≠ v0 → Fin.natAdd 4 v ∈ N := by
          intro v hv_ne
          by_contra hvN
          apply hv_ne
          apply (dc_unique_nonedges_L v0 v ?_).symm
          intro u hne
          rcases hu_in u hne with ⟨huN, hHu⟩
          have h := hEq u v
          rcases hsdiff_NNc u v huN hvN with ⟨hsd, hin⟩
          rw [hsd, hin, hβ1 _ hvN, hHu] at h
          simpa [dcEdge] using h
        have hu1N : Fin.castAdd 4 v0 ∈ N := (hu_in v0 (by simp [dcEdge])).1
        rcases dc_exists_edge_R v0 with ⟨v1, hv1e⟩
        have hv1_ne : v1 ≠ v0 := by
          intro heq; subst heq; simp [dcEdge] at hv1e
        have hv1N := hall_R v1 hv1_ne
        have hcontra := hno_NN v0 v1 hu1N hv1N
        rw [hv1e] at hcontra; cases hcontra
    · -- Subcase 2b: ∀ a ∉ N, α {a} = false! Then any x ∈ N has NO edges!
      push_neg at hexα
      rcases hNne with ⟨x, hxN⟩
      rcases hsplit8 x with ⟨u, rfl⟩ | ⟨v, rfl⟩
      · rcases dc_exists_edge_R u with ⟨v, hve⟩
        by_cases hvN : Fin.natAdd 4 v ∈ N
        · have h := hno_NN u v hxN hvN; rw [hve] at h; cases h
        · have h := hEq u v
          rcases hsdiff_NNc u v hxN hvN with ⟨hsd, hin⟩
          have hαv : α {Fin.natAdd 4 v} = false := by
            have := hexα (Fin.natAdd 4 v) hvN
            cases hv2 : α {Fin.natAdd 4 v}
            · rfl
            · exact absurd hv2 this
          rw [hsd, hin, hβ1 _ hvN, hαv] at h
          change dcEdge u v = _ at h
          rw [hve] at h; simp at h
      · rcases dc_exists_edge_L v with ⟨u, hue⟩
        by_cases huN : Fin.castAdd 4 u ∈ N
        · have h := hno_NN u v huN hxN; rw [hue] at h; cases h
        · have h := hEq u v
          rcases hsdiff_NcN u v huN hxN with ⟨hsd, hin⟩
          have hαu : α {Fin.castAdd 4 u} = false := by
            have := hexα (Fin.castAdd 4 u) huN
            cases hu2 : α {Fin.castAdd 4 u}
            · rfl
            · exact absurd hu2 this
          rw [hsd, hin, hβ1 _ huN, hαu] at h
          change dcEdge u v = _ at h
          rw [hue] at h; simp at h
  · -- Case 1: α ∅ = true!
    -- For ANY S of card ≤ 2, α S = true
    have hα_all : ∀ S : Finset (Fin 8), S.card ≤ 2 → α S = true :=
      fun S hS => hαm ∅ S (Finset.empty_subset S) hS hα0
    -- Pick any x ∈ Nᶜ
    rcases hNcne with ⟨x, hxNc⟩
    have hxN : x ∉ N := Finset.mem_compl.mp hxNc
    rcases hsplit8 x with ⟨u0, rfl⟩ | ⟨v0, rfl⟩
    · -- u0_L ∉ N; non-edge v0 = u0 has v0_R ∈ N and H {v0_R} = true!
      have hv0N : Fin.natAdd 4 u0 ∈ N := by
        by_contra hvN
        have h := hEq u0 u0
        rw [hsdiff_NcNc u0 u0 hxN hvN, hH0, hα_all _ (sdiff_card_le2 _ _ N)] at h
        simp at h
      have hHv0 : H {Fin.natAdd 4 u0} = true := by
        have h := hEq u0 u0
        rcases hsdiff_NcN u0 u0 hxN hv0N with ⟨hsd, hin⟩
        rw [hsd, hin, hβ1 _ hxN, hα_all _ (by simp)] at h
        change dcEdge u0 u0 = _ at h
        have hne : dcEdge u0 u0 = false := by simp [dcEdge]
        rw [hne] at h
        simpa [Bool.false_or, Bool.and_true] using h
      -- Now for ANY edge u1 of v0 = u0, H ({u1_L, v0_R} ∩ N) = true and β ({u1_L, v0_R} \ N) = false!
      rcases dc_exists_edge_L u0 with ⟨u1, hu1e⟩
      have h := hEq u1 u0
      have hHin : H ({Fin.castAdd 4 u1, Fin.natAdd 4 u0} ∩ N) = true := by
        apply hHm {Fin.natAdd 4 u0} _ _ (inter_card_le2 _ _ N) hHv0
        rw [Finset.singleton_subset_iff, Finset.mem_inter]; exact ⟨by simp, hv0N⟩
      have hβout : β ({Fin.castAdd 4 u1, Fin.natAdd 4 u0} \ N) = false := by
        by_cases hu1N : Fin.castAdd 4 u1 ∈ N
        · rw [hsdiff_NN u1 u0 hu1N hv0N]; exact hβ0
        · rw [(hsdiff_NcN u1 u0 hu1N hv0N).1]; exact hβ1 _ hu1N
      rw [hHin, hβout] at h
      change dcEdge u1 u0 = _ at h
      rw [hu1e] at h; simp at h
    · -- Symmetric: v0_R ∉ N; non-edge u0 = v0 has u0_L ∈ N and H {u0_L} = true!
      have hu0N : Fin.castAdd 4 v0 ∈ N := by
        by_contra huN
        have h := hEq v0 v0
        rw [hsdiff_NcNc v0 v0 huN hxN, hH0, hα_all _ (sdiff_card_le2 _ _ N)] at h
        simp at h
      have hHu0 : H {Fin.castAdd 4 v0} = true := by
        have h := hEq v0 v0
        rcases hsdiff_NNc v0 v0 hu0N hxN with ⟨hsd, hin⟩
        rw [hsd, hin, hβ1 _ hxN, hα_all _ (by simp)] at h
        simp at h
        exact h
      rcases dc_exists_edge_R v0 with ⟨v1, hv1e⟩
      have h := hEq v0 v1
      have hHin : H ({Fin.castAdd 4 v0, Fin.natAdd 4 v1} ∩ N) = true := by
        apply hHm {Fin.castAdd 4 v0} _ _ (inter_card_le2 _ _ N) hHu0
        rw [Finset.singleton_subset_iff, Finset.mem_inter]; exact ⟨by simp, hu0N⟩
      have hβout : β ({Fin.castAdd 4 v0, Fin.natAdd 4 v1} \ N) = false := by
        by_cases hv1N : Fin.natAdd 4 v1 ∈ N
        · rw [hsdiff_NN v0 v1 hu0N hv1N]; exact hβ0
        · rw [(hsdiff_NNc v0 v1 hu0N hv1N).1]; exact hβ1 _ hv1N
      rw [hHin, hβout] at h
      change dcEdge v0 v1 = _ at h
      rw [hv1e] at h; simp at h

end PEqualNP.Outside.L_meta_23954

theorem PEqualNP.Outside.L_meta_23954 :
∀ (N : Finset (Fin 8)) (H α β : Finset (Fin 8) → Bool),
  N.Nonempty → Nᶜ.Nonempty → H ∅ = false →
  (∀ S T : Finset (Fin 8), S ⊆ T → T.card ≤ 2 → H S = true → H T = true) →
  (∀ S T : Finset (Fin 8), S ⊆ T → T.card ≤ 2 → α S = true → α T = true) →
  (∀ S T : Finset (Fin 8), S ⊆ T → T.card ≤ 2 → β S = true → β T = true) →
  (∀ S : Finset (Fin 8), S.card ≤ 2 → β S = true → α S = true) →
  (N.card = 2 → ∀ a ∈ N, ∀ b ∈ N, H {a} = H {b}) →
  ((∀ a, a ∉ N → α {a} = false) → ∀ a b c d, a ∉ N → b ∉ N → c ∉ N → d ∉ N →
      α {a, b} = true → α {c, b} = true → α {c, d} = true → α {a, d} = true) →
  ¬ (∀ u v : Fin 4,
      decide (v.val ≠ u.val ∧ v.val ≠ (u.val + 1) % 4) =
        (β ({Fin.castAdd 4 u, Fin.natAdd 4 v} \ N) ||
          (!H ({Fin.castAdd 4 u, Fin.natAdd 4 v} ∩ N) && α ({Fin.castAdd 4 u, Fin.natAdd 4 v} \ N)))) := PEqualNP.Outside.L_meta_23954.main_proof
