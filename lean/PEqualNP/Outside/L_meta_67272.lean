import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67272 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48926455597 (6 * i.val + j.val)) C) := by
  refine ⟨{ gates := [⟨.or, [0, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [15, 12]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [17, 12]⟩, ⟨.and, [14, 6]⟩, ⟨.and, [13, 7]⟩, ⟨.and, [16, 9]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [18, 11]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [24, 21]⟩, ⟨.or, [25, 22]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 8]⟩], output := 28 }, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
