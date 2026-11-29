import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67780 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 27 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 38217545707 (6 * i.val + j.val)) C) := by
  refine ⟨{ gates := [⟨.or, [1, 11]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [17, 12]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [20, 16]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [23, 11]⟩, ⟨.and, [18, 19]⟩, ⟨.and, [21, 22]⟩, ⟨.and, [4, 24]⟩, ⟨.or, [25, 26]⟩, ⟨.or, [28, 27]⟩], output := 29 }, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
