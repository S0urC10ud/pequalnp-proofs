import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70519 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16223265 (5 * i.val + j.val)) C) := by
  refine ⟨{ gates := [⟨.or, [3, 4]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [11, 6]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [15, 5]⟩], output := 16 }, ?_, by decide +kernel, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
