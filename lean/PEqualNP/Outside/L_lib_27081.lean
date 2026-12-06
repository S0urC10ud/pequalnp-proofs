import Mathlib.Data.Nat.Notation

theorem PEqualNP.Outside.L_lib_27081 : (let N : List (List ℕ) := [[1, 5], [3, 5], [1, 3, 4], [4, 5, 6], [0, 6, 7], [2, 6], [2, 4, 7], [0, 1, 2, 3, 4, 5, 6, 8], [0, 1, 2, 3, 4, 5, 6, 7]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  let A : ℕ → Prop := fun v => ∃ i, p i = v
  let B : ℕ → Prop := fun v => ∃ j, q j = v
  have hA0 : A 0 := ⟨0, hp0⟩
  have hB2 : B 2 := ⟨0, hq0⟩
  have hAB : ∀ v, A v → B v → False := fun v ⟨i, hi⟩ ⟨j, hj⟩ => hdisj i j (hi.trans hj.symm)
  have stepA : ∀ v, A v → ∃ w ∈ ([[1, 5], [3, 5], [1, 3, 4], [4, 5, 6], [0, 6, 7], [2, 6], [2, 4, 7], [0, 1, 2, 3, 4, 5, 6, 8], [0, 1, 2, 3, 4, 5, 6, 7]] : List (List ℕ)).getD v [], A w := by
    rintro v ⟨i, rfl⟩; exact ⟨p (i + 1), (hstep i).1, i + 1, rfl⟩
  have stepB : ∀ v, B v → ∃ w ∈ ([[1, 5], [3, 5], [1, 3, 4], [4, 5, 6], [0, 6, 7], [2, 6], [2, 4, 7], [0, 1, 2, 3, 4, 5, 6, 8], [0, 1, 2, 3, 4, 5, 6, 7]] : List (List ℕ)).getD v [], B w := by
    rintro v ⟨j, rfl⟩; exact ⟨q (j + 1), (hstep j).2, j + 1, rfl⟩
  rcases stepA 0 hA0 with ⟨u, hu, hAu⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · have hA1 : A 1 := hAu
    rcases stepA 1 hA1 with ⟨u, hu, hAu⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · have hA3 : A 3 := hAu
      have hB4 : B 4 := by
        rcases stepB 2 hB2 with ⟨u, hu, hBu⟩
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact (hAB 1 hA1 hBu).elim
        · exact (hAB 3 hA3 hBu).elim
        · exact hBu
      rcases stepA 3 hA3 with ⟨u, hu, hAu⟩
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · exact hAB 4 hAu hB4
      · have hA5 : A 5 := hAu
        have hA6 : A 6 := by
          rcases stepA 5 hA5 with ⟨u, hu, hAu⟩
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact (hAB 2 hAu hB2).elim
          · exact hAu
        have hB7 : B 7 := by
          rcases stepB 4 hB4 with ⟨u, hu, hBu⟩
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl
          · exact (hAB 0 hA0 hBu).elim
          · exact (hAB 6 hA6 hBu).elim
          · exact hBu
        rcases stepA 6 hA6 with ⟨u, hu, hAu⟩
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact hAB 2 hAu hB2
        · exact hAB 4 hAu hB4
        · exact hAB 7 hAu hB7
      · have hA6 : A 6 := hAu
        have hA7 : A 7 := by
          rcases stepA 6 hA6 with ⟨u, hu, hAu⟩
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl
          · exact (hAB 2 hAu hB2).elim
          · exact (hAB 4 hAu hB4).elim
          · exact hAu
        rcases stepB 4 hB4 with ⟨u, hu, hBu⟩
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact hAB 0 hA0 hBu
        · exact hAB 6 hA6 hBu
        · exact hAB 7 hA7 hBu
    · have hA5 : A 5 := hAu
      have hA6 : A 6 := by
        rcases stepA 5 hA5 with ⟨u, hu, hAu⟩
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact (hAB 2 hAu hB2).elim
        · exact hAu
      rcases stepA 6 hA6 with ⟨u, hu, hAu⟩
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · exact hAB 2 hAu hB2
      · have hA4 : A 4 := hAu
        have hB3 : B 3 := by
          rcases stepB 2 hB2 with ⟨u, hu, hBu⟩
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl
          · exact (hAB 1 hA1 hBu).elim
          · exact hBu
          · exact (hAB 4 hA4 hBu).elim
        rcases stepB 3 hB3 with ⟨u, hu, hBu⟩
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact hAB 4 hA4 hBu
        · exact hAB 5 hA5 hBu
        · exact hAB 6 hA6 hBu
      · have hA7 : A 7 := hAu
        rcases stepB 2 hB2 with ⟨u, hu, hBu⟩
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact hAB 1 hA1 hBu
        · have hB3 : B 3 := hBu
          have hB4 : B 4 := by
            rcases stepB 3 hB3 with ⟨u, hu, hBu⟩
            simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl
            · exact hBu
            · exact (hAB 5 hA5 hBu).elim
            · exact (hAB 6 hA6 hBu).elim
          rcases stepB 4 hB4 with ⟨u, hu, hBu⟩
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl
          · exact hAB 0 hA0 hBu
          · exact hAB 6 hA6 hBu
          · exact hAB 7 hA7 hBu
        · have hB4 : B 4 := hBu
          rcases stepB 4 hB4 with ⟨u, hu, hBu⟩
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl
          · exact hAB 0 hA0 hBu
          · exact hAB 6 hA6 hBu
          · exact hAB 7 hA7 hBu
  · have hA5 : A 5 := hAu
    have hA6 : A 6 := by
      rcases stepA 5 hA5 with ⟨u, hu, hAu⟩
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact (hAB 2 hAu hB2).elim
      · exact hAu
    rcases stepA 6 hA6 with ⟨u, hu, hAu⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact hAB 2 hAu hB2
    · have hA4 : A 4 := hAu
      rcases stepB 2 hB2 with ⟨u, hu, hBu⟩
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · have hB1 : B 1 := hBu
        have hB3 : B 3 := by
          rcases stepB 1 hB1 with ⟨u, hu, hBu⟩
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hBu
          · exact (hAB 5 hA5 hBu).elim
        rcases stepB 3 hB3 with ⟨u, hu, hBu⟩
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact hAB 4 hA4 hBu
        · exact hAB 5 hA5 hBu
        · exact hAB 6 hA6 hBu
      · have hB3 : B 3 := hBu
        rcases stepB 3 hB3 with ⟨u, hu, hBu⟩
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact hAB 4 hA4 hBu
        · exact hAB 5 hA5 hBu
        · exact hAB 6 hA6 hBu
      · exact hAB 4 hA4 hBu
    · have hA7 : A 7 := hAu
      rcases stepB 2 hB2 with ⟨u, hu, hBu⟩
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · have hB1 : B 1 := hBu
        have hB3 : B 3 := by
          rcases stepB 1 hB1 with ⟨u, hu, hBu⟩
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hBu
          · exact (hAB 5 hA5 hBu).elim
        have hB4 : B 4 := by
          rcases stepB 3 hB3 with ⟨u, hu, hBu⟩
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl
          · exact hBu
          · exact (hAB 5 hA5 hBu).elim
          · exact (hAB 6 hA6 hBu).elim
        rcases stepB 4 hB4 with ⟨u, hu, hBu⟩
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact hAB 0 hA0 hBu
        · exact hAB 6 hA6 hBu
        · exact hAB 7 hA7 hBu
      · have hB3 : B 3 := hBu
        have hB4 : B 4 := by
          rcases stepB 3 hB3 with ⟨u, hu, hBu⟩
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl
          · exact hBu
          · exact (hAB 5 hA5 hBu).elim
          · exact (hAB 6 hA6 hBu).elim
        rcases stepB 4 hB4 with ⟨u, hu, hBu⟩
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact hAB 0 hA0 hBu
        · exact hAB 6 hA6 hBu
        · exact hAB 7 hA7 hBu
      · have hB4 : B 4 := hBu
        rcases stepB 4 hB4 with ⟨u, hu, hBu⟩
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact hAB 0 hA0 hBu
        · exact hAB 6 hA6 hBu
        · exact hAB 7 hA7 hBu
