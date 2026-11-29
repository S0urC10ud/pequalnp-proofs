import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70312 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999298 (5 * i.val + j.val)) C) := by
  refine ⟨{ gates := [⟨.or, [6, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [2, 12]⟩, ⟨.and, [3, 13]⟩, ⟨.and, [4, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [20, 17]⟩, ⟨.or, [21, 18]⟩, ⟨.or, [22, 19]⟩], output := 23 }, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
