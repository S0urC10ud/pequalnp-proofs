import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_254


namespace Red

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def wireStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def runGates (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl wireStep w

private lemma wires_eq_runGates (C : Circuit) (x : List Bool) :
    C.wires x = runGates C.gates x := rfl

private lemma runGates_nil (w : List Bool) : runGates [] w = w := rfl

private lemma runGates_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    runGates (g :: gs) w = runGates gs (wireStep w g) := rfl

private lemma runGates_append (gs₁ gs₂ : List Gate) (w : List Bool) :
    runGates (gs₁ ++ gs₂) w = runGates gs₂ (runGates gs₁ w) := by
  simp [runGates, List.foldl_append]

private lemma runGates_length (gs : List Gate) (w : List Bool) :
    (runGates gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [runGates]
  | cons g gs ih =>
    rw [runGates_cons, ih]
    simp [wireStep]
    omega

private lemma getD_append_left (w₁ w₂ : List Bool) (i : ℕ) (hi : i < w₁.length) :
    (w₁ ++ w₂).getD i false = w₁.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_runGates_prefix (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (runGates gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [runGates_cons, ih]
    · exact getD_append_left w _ i hi
    · simp [wireStep]; omega

private lemma getD_wireStep_last (w : List Bool) (g : Gate) :
    (wireStep w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [wireStep, List.getD_eq_getElem?_getD]

private lemma getD_of_ge_length (w : List Bool) (i : ℕ) (hi : w.length ≤ i) :
    w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

private def listLe (w₁ w₂ : List Bool) : Prop :=
  w₁.length = w₂.length ∧ ∀ i : ℕ, w₁.getD i false = true → w₂.getD i false = true

private lemma gateOp_eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (l₁ l₂ : List Bool) (hlen : l₁.length = l₂.length)
    (hle : ∀ i : ℕ, l₁.getD i false = true → l₂.getD i false = true) :
    op.eval l₁ = true → op.eval l₂ = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_eq_true, id_eq]
    intro h b hb
    rcases List.mem_iff_getElem.mp hb with ⟨k, hk, rfl⟩
    have hk₁ : k < l₁.length := hlen ▸ hk
    have h1 : l₁.getD k false = true := by
      have : l₁[k] = true := h l₁[k] (List.getElem_mem hk₁)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₁] using this
    have h2 := hle k h1
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using h2
  · simp only [GateOp.eval, List.any_eq_true, id_eq]
    rintro ⟨b, hb, rfl⟩
    rcases List.mem_iff_getElem.mp hb with ⟨k, hk, hval⟩
    have hk₂ : k < l₂.length := hlen ▸ hk
    have h1 : l₁.getD k false = true := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using hval
    have h2 := hle k h1
    have h2' : l₂[k] = true := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₂] using h2
    exact ⟨true, h2' ▸ List.getElem_mem hk₂, rfl⟩

private lemma wireStep_mono (g : Gate) (hop : g.op = GateOp.and ∨ g.op = GateOp.or)
    (w₁ w₂ : List Bool) (hle : listLe w₁ w₂) :
    listLe (wireStep w₁ g) (wireStep w₂ g) := by
  refine ⟨by simp [wireStep, hle.1], ?_⟩
  intro i hi
  by_cases hlt : i < w₁.length
  · unfold wireStep at hi ⊢
    rw [getD_append_left w₁ _ i hlt] at hi
    rw [getD_append_left w₂ _ i (hle.1 ▸ hlt)]
    exact hle.2 i hi
  · by_cases heq : i = w₁.length
    · subst heq
      rw [getD_wireStep_last] at hi
      rw [hle.1, getD_wireStep_last]
      refine gateOp_eval_mono g.op hop _ _ (by simp) ?_ hi
      intro k hk
      by_cases hkg : k < g.inputs.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hkg, Option.map_some, Option.getD_some] at hk ⊢
        exact hle.2 g.inputs[k] hk
      · rw [getD_of_ge_length _ k (by simp; omega)] at hk
        exact absurd hk (by decide)
    · have hge : (wireStep w₁ g).length ≤ i := by simp [wireStep]; omega
      rw [getD_of_ge_length _ i hge] at hi
      exact absurd hi (by decide)

private lemma runGates_mono (gs : List Gate)
    (hmono : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (w₁ w₂ : List Bool) (hle : listLe w₁ w₂) :
    listLe (runGates gs w₁) (runGates gs w₂) := by
  induction gs generalizing w₁ w₂ with
  | nil => exact hle
  | cons g gs ih =>
    rw [runGates_cons, runGates_cons]
    exact ih (fun g' hg' => hmono g' (List.mem_cons_of_mem g hg'))
      (wireStep w₁ g) (wireStep w₂ g)
      (wireStep_mono g (hmono g (List.mem_cons_self ..)) w₁ w₂ hle)

private lemma listLe_ofFn {n : ℕ} (x y : Fin n → Bool)
    (hxy : ∀ i : Fin n, x i = true → y i = true) :
    listLe (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp, ?_⟩
  intro k hk
  by_cases hkn : k < n
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hkn, ↓reduceDIte,
      Option.getD_some] at hk ⊢
    exact hxy ⟨k, hkn⟩ hk
  · rw [getD_of_ge_length _ k (by simp; omega)] at hk
    exact absurd hk (by decide)

private def isNotGate (g : Gate) : Bool :=
  decide (g.op.eval [true] = false)

private lemma isNotGate_iff (g : Gate) (hfit : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    isNotGate g = true ↔ g.op = GateOp.not := by
  simp only [isNotGate, decide_eq_true_eq]
  rcases hfit with h | h | h <;> rw [h] <;> simp [GateOp.eval]

private lemma not_isNotGate_iff (g : Gate)
    (hfit : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    isNotGate g = false ↔ g.op = GateOp.and ∨ g.op = GateOp.or := by
  simp only [isNotGate, decide_eq_false_iff_not]
  rcases hfit with h | h | h <;> rw [h] <;> simp [GateOp.eval]

private lemma split_first_not (gs : List Gate)
    (hpos : 0 < (gs.filter isNotGate).length) :
    ∃ (pre suf : List Gate) (g : Gate),
      gs = pre ++ g :: suf ∧
      (∀ g' ∈ pre, isNotGate g' = false) ∧
      isNotGate g = true := by
  induction gs with
  | nil => simp at hpos
  | cons g gs ih =>
    by_cases hg : isNotGate g = true
    · exact ⟨[], gs, g, rfl, by simp, hg⟩
    · have hgf : isNotGate g = false := Bool.eq_false_iff.mpr hg
      simp only [List.filter_cons, hgf, Bool.false_eq_true, ↓reduceIte] at hpos
      rcases ih hpos with ⟨pre, suf, g₀, hgs, hpre, hg₀⟩
      refine ⟨g :: pre, suf, g₀, by simp [hgs], ?_, hg₀⟩
      intro g' hg'
      rcases List.mem_cons.mp hg' with rfl | hmem
      · exact hgf
      · exact hpre g' hmem

private lemma filter_not_replace_const (pre suf : List Gate) (g c : Gate)
    (hg : isNotGate g = true) (hc : isNotGate c = false) :
    ((pre ++ c :: suf).filter isNotGate).length + 1 =
      ((pre ++ g :: suf).filter isNotGate).length := by
  simp [List.filter_append, hg, hc]
  omega

private lemma chain_mono {n L : ℕ} (E : Fin (L + 1) → Fin n → Bool)
    (hE : ∀ (t : Fin L) (i : Fin n),
      E ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ i = true →
      E ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ i = true)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ L) (i : Fin n) :
    E ⟨a, Nat.lt_succ_of_le (hab.trans hb)⟩ i = true →
    E ⟨b, Nat.lt_succ_of_le hb⟩ i = true := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha
    exact id
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; exact id
    · have hab' : a ≤ b := by omega
      have hb' : b < L := by omega
      intro ha
      have hmid := ih hab' (Nat.le_of_lt hb') ha
      exact hE ⟨b, hb'⟩ i hmid

private lemma halving_aux {n L : ℕ} (E : Fin (L + 1) → Fin n → Bool)
    (hE : ∀ (t : Fin L) (i : Fin n),
      E ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ i = true →
      E ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ i = true)
    (P : (Fin n → Bool) → Prop) :
    ∀ (T s a b : ℕ) (h₀ : Fin n → Bool) (C : Circuit)
      (hab : a + 2 ^ T ≤ b) (hb : b ≤ L),
      (∀ i : Fin n, h₀ i = true → E ⟨a, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right a _) (hab.trans hb))⟩ i = true) →
      ¬ P h₀ →
      FanInTwo C →
      C.size ≤ s →
      (C.gates.filter isNotGate).length ≤ T →
      (∀ x : Fin n → Bool, (∀ i, h₀ i = true → x i = true) → P x → C.eval (List.ofFn x) = true) →
      (∀ x : Fin n → Bool, (∀ i, h₀ i = true → x i = true) →
        (∀ i, x i = true → E ⟨b, by omega⟩ i = true) → ¬ P x → C.eval (List.ofFn x) = false) →
      ∃ (t : Fin L) (h : Fin n → Bool) (M : Circuit),
        (∀ i : Fin n, h i = true → E ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ i = true) ∧
        ¬ P h ∧
        Monotone2 M ∧
        M.size ≤ s + T ∧
        (∀ x : Fin n → Bool, (∀ i, h i = true → x i = true) → P x → M.eval (List.ofFn x) = true) ∧
        (∀ x : Fin n → Bool, (∀ i, h i = true → x i = true) →
          (∀ i, x i = true → E ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ i = true) →
          ¬ P x → M.eval (List.ofFn x) = false) := by
  intro T
  induction T with
  | zero =>
    intro s a b h₀ C hab hb hh₀ hPh₀ hfit hsize hnot hpos hneg
    have haL : a < L := by simp at hab; omega
    have hM : Monotone2 C := by
      intro g hg
      have hfg := hfit g hg
      have hnf : isNotGate g = false := by
        by_contra hne
        have hgt : isNotGate g = true := by cases h : isNotGate g <;> simp_all
        have hmem : g ∈ C.gates.filter isNotGate := List.mem_filter.mpr ⟨hg, hgt⟩
        have hpos' : 0 < (C.gates.filter isNotGate).length := List.length_pos_of_mem hmem
        omega
      have hop := (not_isNotGate_iff g hfg.1).mp hnf
      refine ⟨?_, hfg.2⟩
      rcases hop with h1 | h2
      · exact Or.inl h1
      · exact Or.inr h2
    refine ⟨⟨a, haL⟩, h₀, C, hh₀, hPh₀, hM, by omega, hpos, ?_⟩
    intro x hx hxa1 hPx
    refine hneg x hx (fun i hi => chain_mono E hE (a + 1) b (by simp at hab; omega) hb i (hxa1 i hi)) hPx
  | succ T ih =>
    intro s a b h₀ C hab hb hh₀ hPh₀ hfit hsize hnot hpos hneg
    by_cases hnot0 : (C.gates.filter isNotGate).length = 0
    · have hpow : a + 2 ^ T ≤ b := by
        have : 2 ^ T ≤ 2 ^ (T + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ T)
        omega
      rcases ih s a b h₀ C hpow hb hh₀ hPh₀ hfit hsize (by omega) hpos hneg with
        ⟨t, h, M, h1, h2, h3, h4, h5, h6⟩
      exact ⟨t, h, M, h1, h2, h3, by omega, h5, h6⟩
    · rcases split_first_not C.gates (Nat.pos_of_ne_zero hnot0) with ⟨pre, suf, g, hCg, hpre, hgnot⟩
      have hfit_g : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
        (hfit g (by rw [hCg]; simp)).1
      have hg_op : g.op = GateOp.not := (isNotGate_iff g hfit_g).mp hgnot
      have hpre_mono : ∀ g' ∈ pre, g'.op = GateOp.and ∨ g'.op = GateOp.or := by
        intro g' hg'
        have hf' := (hfit g' (by rw [hCg]; simp [hg'])).1
        exact (not_isNotGate_iff g' hf').mp (hpre g' hg')
      let m : ℕ := a + 2 ^ T
      have hm_le_b : m ≤ b := by
        have h1 : 2 ^ (T + 1) = 2 ^ T + 2 ^ T := by rw [Nat.pow_succ]; omega
        have h2 : a + 2 ^ T ≤ a + (2 ^ T + 2 ^ T) := Nat.add_le_add_left (Nat.le_add_right _ _) a
        exact h2.trans (h1 ▸ hab)
      have hm_le_L : m ≤ L := hm_le_b.trans hb
      -- Check whether gate `g` has an input wire in `pre`
      cases hgin : g.inputs with
      | nil =>
        -- `g` always evaluates to `!(false) = true`, replace with constant `true` = `⟨GateOp.and, []⟩`
        let cTrue : Gate := ⟨GateOp.and, []⟩
        let C₁ : Circuit := ⟨pre ++ cTrue :: suf, C.output⟩
        have heval_eq : ∀ x : Fin n → Bool, C₁.eval (List.ofFn x) = C.eval (List.ofFn x) := by
          intro x
          unfold Circuit.eval
          rw [wires_eq_runGates, wires_eq_runGates, hCg]
          change (runGates (pre ++ cTrue :: suf) (List.ofFn x)).getD C.output false =
            (runGates (pre ++ g :: suf) (List.ofFn x)).getD C.output false
          rw [runGates_append, runGates_append, runGates_cons, runGates_cons]
          have hstep : wireStep (runGates pre (List.ofFn x)) cTrue =
              wireStep (runGates pre (List.ofFn x)) g := by
            simp [wireStep, cTrue, hg_op, hgin, GateOp.eval]
          rw [hstep]
        have hfit₁ : FanInTwo C₁ := by
          intro g' hg'
          simp only [C₁, List.mem_append, List.mem_cons] at hg'
          rcases hg' with h1 | rfl | h2
          · exact hfit g' (by rw [hCg]; simp [h1])
          · exact ⟨Or.inl rfl, by simp [cTrue]⟩
          · exact hfit g' (by rw [hCg]; simp [h2])
        have hsize₁ : C₁.size ≤ s := by
          have : C₁.size = C.size := by simp [Circuit.size, C₁, hCg]
          omega
        have hnot₁ : (C₁.gates.filter isNotGate).length ≤ T := by
          have hc : isNotGate cTrue = false := by decide
          have h := filter_not_replace_const pre suf g cTrue hgnot hc
          rw [← hCg] at h
          change (C₁.gates.filter isNotGate).length + 1 = _ at h
          omega
        rcases ih s a m h₀ C₁ (by omega) hm_le_L hh₀ hPh₀ hfit₁ hsize₁ hnot₁
            (fun x hx hPx => by rw [heval_eq]; exact hpos x hx hPx)
            (fun x hx hxm hPx => by
              rw [heval_eq]
              exact hneg x hx (fun i hi => chain_mono E hE m b hm_le_b hb i (hxm i hi)) hPx) with
          ⟨t, h, M, h1, h2, h3, h4, h5, h6⟩
        exact ⟨t, h, M, h1, h2, h3, by omega, h5, h6⟩
      | cons u rest =>
        let valU : (Fin n → Bool) → Bool := fun x => (runGates pre (List.ofFn x)).getD u false
        have hvalU_mono : ∀ x y : Fin n → Bool, (∀ i, x i = true → y i = true) →
            valU x = true → valU y = true := by
          intro x y hxy hx
          exact (runGates_mono pre hpre_mono (List.ofFn x) (List.ofFn y) (listLe_ofFn x y hxy)).2 u hx
        have hg_eval_valU : ∀ x : Fin n → Bool,
            g.op.eval (g.inputs.map fun i => (runGates pre (List.ofFn x)).getD i false) = !(valU x) := by
          intro x
          simp [hg_op, hgin, GateOp.eval, valU]
        by_cases hcase1 : ∃ h' : Fin n → Bool,
            (∀ i, h₀ i = true → h' i = true) ∧
            (∀ i, h' i = true → E ⟨m, Nat.lt_succ_of_le hm_le_L⟩ i = true) ∧
            ¬ P h' ∧ valU h' = true
        · -- CASE 1: move up to h' and interval [m, b], replace g with constant false = ⟨GateOp.or, []⟩
          rcases hcase1 with ⟨h', hh'₀, hh'm, hPh', hvalh'⟩
          let cFalse : Gate := ⟨GateOp.or, []⟩
          let C₁ : Circuit := ⟨pre ++ cFalse :: suf, C.output⟩
          have heval_eq : ∀ x : Fin n → Bool, (∀ i, h' i = true → x i = true) →
              C₁.eval (List.ofFn x) = C.eval (List.ofFn x) := by
            intro x hx
            have hux : valU x = true := hvalU_mono h' x hx hvalh'
            unfold Circuit.eval
            rw [wires_eq_runGates, wires_eq_runGates, hCg]
            change (runGates (pre ++ cFalse :: suf) (List.ofFn x)).getD C.output false =
              (runGates (pre ++ g :: suf) (List.ofFn x)).getD C.output false
            rw [runGates_append, runGates_append, runGates_cons, runGates_cons]
            have hstep : wireStep (runGates pre (List.ofFn x)) cFalse =
                wireStep (runGates pre (List.ofFn x)) g := by
              unfold wireStep
              rw [hg_eval_valU x, hux]
              rfl
            rw [hstep]
          have hfit₁ : FanInTwo C₁ := by
            intro g' hg'
            simp only [C₁, List.mem_append, List.mem_cons] at hg'
            rcases hg' with h1 | rfl | h2
            · exact hfit g' (by rw [hCg]; simp [h1])
            · exact ⟨Or.inr (Or.inl rfl), by simp [cFalse]⟩
            · exact hfit g' (by rw [hCg]; simp [h2])
          have hsize₁ : C₁.size ≤ s := by
            have : C₁.size = C.size := by simp [Circuit.size, C₁, hCg]
            omega
          have hnot₁ : (C₁.gates.filter isNotGate).length ≤ T := by
            have hc : isNotGate cFalse = false := by decide
            have h := filter_not_replace_const pre suf g cFalse hgnot hc
            rw [← hCg] at h
            change (C₁.gates.filter isNotGate).length + 1 = _ at h
            omega
          have hmb : m + 2 ^ T ≤ b := by
            have : 2 ^ (T + 1) = 2 ^ T + 2 ^ T := by rw [Nat.pow_succ]; omega
            omega
          rcases ih s m b h' C₁ hmb hb hh'm hPh' hfit₁ hsize₁ hnot₁
              (fun x hx hPx => by
                rw [heval_eq x hx]
                exact hpos x (fun i hi => hx i (hh'₀ i hi)) hPx)
              (fun x hx hxb hPx => by
                rw [heval_eq x hx]
                exact hneg x (fun i hi => hx i (hh'₀ i hi)) hxb hPx) with
            ⟨t, h, M, h1, h2, h3, h4, h5, h6⟩
          exact ⟨t, h, M, h1, h2, h3, by omega, h5, h6⟩
        · -- CASE 2: on [h₀, E m], ¬ P x → valU x = false!
          have hcase2 : ∀ x : Fin n → Bool,
              (∀ i, h₀ i = true → x i = true) →
              (∀ i, x i = true → E ⟨m, Nat.lt_succ_of_le hm_le_L⟩ i = true) →
              ¬ P x → valU x = false := by
            intro x hx hxm hPx
            by_contra hne
            have htrue : valU x = true := by cases h : valU x <;> simp_all
            exact hcase1 ⟨x, hx, hxm, hPx, htrue⟩
          let cTrue : Gate := ⟨GateOp.and, []⟩
          let Ctrue : Circuit := ⟨pre ++ cTrue :: suf, C.output⟩
          have htrue_eq : ∀ x : Fin n → Bool, valU x = false →
              Ctrue.eval (List.ofFn x) = C.eval (List.ofFn x) := by
            intro x hux
            unfold Circuit.eval
            rw [wires_eq_runGates, wires_eq_runGates, hCg]
            change (runGates (pre ++ cTrue :: suf) (List.ofFn x)).getD C.output false =
              (runGates (pre ++ g :: suf) (List.ofFn x)).getD C.output false
            rw [runGates_append, runGates_append, runGates_cons, runGates_cons]
            have hstep : wireStep (runGates pre (List.ofFn x)) cTrue =
                wireStep (runGates pre (List.ofFn x)) g := by
              unfold wireStep
              rw [hg_eval_valU x, hux]
              rfl
            rw [hstep]
          by_cases hu_lt : u < n + pre.length
          · -- Append OR(C.output, u) to Ctrue
            let gOr : Gate := ⟨GateOp.or, [C.output, u]⟩
            let C₂ : Circuit := ⟨Ctrue.gates ++ [gOr], n + Ctrue.gates.length⟩
            have heval₂ : ∀ x : Fin n → Bool,
                C₂.eval (List.ofFn x) = (Ctrue.eval (List.ofFn x) || valU x) := by
              intro x
              unfold Circuit.eval
              rw [wires_eq_runGates, wires_eq_runGates]
              change (runGates (Ctrue.gates ++ [gOr]) (List.ofFn x)).getD (n + Ctrue.gates.length) false = _
              rw [runGates_append, runGates_cons, runGates_nil]
              have hlen : (runGates Ctrue.gates (List.ofFn x)).length = n + Ctrue.gates.length := by
                rw [runGates_length, List.length_ofFn]
              rw [← hlen, getD_wireStep_last]
              have hu_read : (runGates Ctrue.gates (List.ofFn x)).getD u false = valU x := by
                change (runGates (pre ++ cTrue :: suf) (List.ofFn x)).getD u false = valU x
                rw [runGates_append]
                have hlenpre : (runGates pre (List.ofFn x)).length = n + pre.length := by
                  rw [runGates_length, List.length_ofFn]
                exact getD_runGates_prefix (cTrue :: suf) _ u (by rw [hlenpre]; exact hu_lt)
              simp only [gOr, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
                id_eq, Bool.or_false]
              rw [hu_read]
            have hfit₂ : FanInTwo C₂ := by
              intro g' hg'
              simp only [C₂, Ctrue, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg'
              rcases hg' with (h1 | rfl | h2) | rfl
              · exact hfit g' (by rw [hCg]; simp [h1])
              · exact ⟨Or.inl rfl, by simp [cTrue]⟩
              · exact hfit g' (by rw [hCg]; simp [h2])
              · exact ⟨Or.inr (Or.inl rfl), by simp [gOr]⟩
            have hsize₂ : C₂.size ≤ s + 1 := by
              have : C₂.size = C.size + 1 := by simp [Circuit.size, C₂, Ctrue, hCg]; omega
              omega
            have hnot₂ : (C₂.gates.filter isNotGate).length ≤ T := by
              have hc : isNotGate cTrue = false := rfl
              have hor : isNotGate gOr = false := rfl
              have h := filter_not_replace_const pre suf g cTrue hgnot hc
              rw [← hCg] at h
              have hlen₂ : (C₂.gates.filter isNotGate).length = (Ctrue.gates.filter isNotGate).length := by
                simp [C₂, List.filter_append, hor]
              rw [hlen₂]
              change (Ctrue.gates.filter isNotGate).length + 1 = _ at h
              omega
            rcases ih (s + 1) a m h₀ C₂ (by omega) hm_le_L hh₀ hPh₀ hfit₂ hsize₂ hnot₂
                (fun x hx hPx => by
                  rw [heval₂ x]
                  cases hux : valU x
                  · rw [htrue_eq x hux, hpos x hx hPx]; rfl
                  · simp)
                (fun x hx hxm hPx => by
                  have hux := hcase2 x hx hxm hPx
                  rw [heval₂ x, hux, htrue_eq x hux,
                    hneg x hx (fun i hi => chain_mono E hE m b hm_le_b hb i (hxm i hi)) hPx]
                  rfl) with
              ⟨t, h, M, h1, h2, h3, h4, h5, h6⟩
            exact ⟨t, h, M, h1, h2, h3, by omega, h5, h6⟩
          · -- u ≥ n + pre.length, so valU x = false ALWAYS! Ctrue already equals C everywhere!
            have hvalU_false : ∀ x : Fin n → Bool, valU x = false := by
              intro x
              have hlenpre : (runGates pre (List.ofFn x)).length = n + pre.length := by
                rw [runGates_length, List.length_ofFn]
              exact getD_of_ge_length _ u (by omega)
            have hfit₁ : FanInTwo Ctrue := by
              intro g' hg'
              simp only [Ctrue, List.mem_append, List.mem_cons] at hg'
              rcases hg' with h1 | rfl | h2
              · exact hfit g' (by rw [hCg]; simp [h1])
              · exact ⟨Or.inl rfl, by simp [cTrue]⟩
              · exact hfit g' (by rw [hCg]; simp [h2])
            have hsize₁ : Ctrue.size ≤ s := by
              have : Ctrue.size = C.size := by simp [Circuit.size, Ctrue, hCg]
              omega
            have hnot₁ : (Ctrue.gates.filter isNotGate).length ≤ T := by
              have hc : isNotGate cTrue = false := by decide
              have h := filter_not_replace_const pre suf g cTrue hgnot hc
              rw [← hCg] at h
              change (Ctrue.gates.filter isNotGate).length + 1 = _ at h
              omega
            rcases ih s a m h₀ Ctrue (by omega) hm_le_L hh₀ hPh₀ hfit₁ hsize₁ hnot₁
                (fun x hx hPx => by rw [htrue_eq x (hvalU_false x)]; exact hpos x hx hPx)
                (fun x hx hxm hPx => by
                  rw [htrue_eq x (hvalU_false x)]
                  exact hneg x hx (fun i hi => chain_mono E hE m b hm_le_b hb i (hxm i hi)) hPx) with
              ⟨t, h, M, h1, h2, h3, h4, h5, h6⟩
            exact ⟨t, h, M, h1, h2, h3, by omega, h5, h6⟩


section Substitution

private lemma pair_lt_tri {v : ℕ} (i j : Fin v) (hij : (i : ℕ) < (j : ℕ)) :
    (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ) < v * (v - 1) / 2 := by
  have hjv : (j : ℕ) + 1 ≤ v := j.isLt
  have h1 : (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ) < (j : ℕ) * ((j : ℕ) - 1) / 2 + (j : ℕ) :=
    Nat.add_lt_add_left hij _
  have heven : 2 ∣ (j : ℕ) * ((j : ℕ) - 1) := by
    rcases Nat.even_or_odd (j : ℕ) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * ((j : ℕ) - 1), ?_⟩; rw [hk]; ring
    · refine ⟨(j : ℕ) * k, ?_⟩
      have : (j : ℕ) - 1 = 2 * k := by omega
      rw [this]; ring
  have hstep : (j : ℕ) * ((j : ℕ) - 1) / 2 + (j : ℕ) = ((j : ℕ) + 1) * (j : ℕ) / 2 := by
    rcases heven with ⟨q, hq⟩
    have hq1 : (j : ℕ) * ((j : ℕ) - 1) / 2 = q := by omega
    have hq2 : ((j : ℕ) + 1) * (j : ℕ) = 2 * (q + (j : ℕ)) := by
      have hj1 : 1 ≤ (j : ℕ) := by omega
      have : ((j : ℕ) + 1) * (j : ℕ) = (j : ℕ) * ((j : ℕ) - 1) + 2 * (j : ℕ) := by
        cases hjj : (j : ℕ) with
        | zero => omega
        | succ m => simp [Nat.add_mul, Nat.mul_add]; ring
      omega
    omega
  have hmono : ((j : ℕ) + 1) * (j : ℕ) / 2 ≤ v * (v - 1) / 2 := by
    apply Nat.div_le_div_right
    exact Nat.mul_le_mul hjv (by omega)
  omega

private lemma tri_inj {v : ℕ} (i₁ j₁ i₂ j₂ : Fin v) (h1 : (i₁ : ℕ) < (j₁ : ℕ))
    (h2 : (i₂ : ℕ) < (j₂ : ℕ))
    (heq : (j₁ : ℕ) * ((j₁ : ℕ) - 1) / 2 + (i₁ : ℕ) = (j₂ : ℕ) * ((j₂ : ℕ) - 1) / 2 + (i₂ : ℕ)) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hj : (j₁ : ℕ) = (j₂ : ℕ) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (j₁ : ℕ) + 1 ≤ (j₂ : ℕ) := hlt
      have hbound : (j₁ : ℕ) * ((j₁ : ℕ) - 1) / 2 + (i₁ : ℕ) < (j₂ : ℕ) * ((j₂ : ℕ) - 1) / 2 := by
        have := pair_lt_tri (v := (j₂ : ℕ)) ⟨i₁.val, by omega⟩ ⟨j₁.val, hlt⟩ h1
        simpa using this
      omega
    · have hbound : (j₂ : ℕ) * ((j₂ : ℕ) - 1) / 2 + (i₂ : ℕ) < (j₁ : ℕ) * ((j₁ : ℕ) - 1) / 2 := by
        have := pair_lt_tri (v := (j₁ : ℕ)) ⟨i₂.val, by omega⟩ ⟨j₂.val, hgt⟩ h2
        simpa using this
      omega
  have hi : (i₁ : ℕ) = (i₂ : ℕ) := by rw [hj] at heq; omega
  exact ⟨Fin.ext hi, Fin.ext hj⟩

-- Substitute each input wire i < n of a Monotone2 circuit M₀ with either an input wire < m,
-- constant true (wire m), or constant false (wire m + 1). Adds exactly 2 constant gates!
private def substCircuit (n m : ℕ) (wireMap : ℕ → ℕ) (M₀ : Circuit) : Circuit :=
  let cTrue : Gate := ⟨GateOp.and, []⟩
  let cFalse : Gate := ⟨GateOp.or, []⟩
  let remap : ℕ → ℕ := fun idx =>
    if idx < n then wireMap idx
    else if idx < n + M₀.gates.length then m + 2 + (idx - n)
    else m + 1
  let shiftedGates : List Gate := M₀.gates.map fun g => ⟨g.op, g.inputs.map remap⟩
  ⟨cTrue :: cFalse :: shiftedGates, remap M₀.output⟩

private lemma substCircuit_monotone2 (n m : ℕ) (wireMap : ℕ → ℕ) (M₀ : Circuit)
    (hM₀ : Monotone2 M₀) : Monotone2 (substCircuit n m wireMap M₀) := by
  intro g hg
  simp only [substCircuit, List.mem_cons, List.mem_map] at hg
  rcases hg with rfl | rfl | ⟨g₀, hg₀, rfl⟩
  · exact ⟨Or.inl rfl, by simp⟩
  · exact ⟨Or.inr rfl, by simp⟩
  · have h := hM₀ g₀ hg₀
    exact ⟨h.1, by simp [h.2]⟩

private lemma substCircuit_size (n m : ℕ) (wireMap : ℕ → ℕ) (M₀ : Circuit) :
    (substCircuit n m wireMap M₀).size = M₀.size + 2 := by
  simp [Circuit.size, substCircuit]

private lemma substCircuit_eval (n m : ℕ) (wireMap : ℕ → ℕ) (M₀ : Circuit)
    (x : Fin n → Bool) (y : Fin m → Bool)
    (hmap : ∀ idx : ℕ, idx < n →
      ((List.ofFn y ++ [true, false]).getD (wireMap idx) false = (List.ofFn x).getD idx false) ∧
      wireMap idx < m + 2) :
    (substCircuit n m wireMap M₀).eval (List.ofFn y) = M₀.eval (List.ofFn x) := by
  let remap : ℕ → ℕ := fun idx =>
    if idx < n then wireMap idx
    else if idx < n + M₀.gates.length then m + 2 + (idx - n)
    else m + 1
  let baseY : List Bool := List.ofFn y ++ [true, false]
  have hbaseY_len : baseY.length = m + 2 := by simp [baseY]
  have hbaseY_step : runGates [⟨GateOp.and, []⟩, ⟨GateOp.or, []⟩] (List.ofFn y) = baseY := by
    simp [runGates, wireStep, GateOp.eval, baseY]
  have hbaseY_false : baseY.getD (m + 1) false = false := by
    simp [baseY, List.getD_eq_getElem?_getD, List.getElem?_append_right]
  have hprefix : ∀ (gs : List Gate) (hgs : gs.length ≤ M₀.gates.length),
      ∀ k : ℕ, k < n + gs.length →
        (runGates (gs.map fun g => ⟨g.op, g.inputs.map remap⟩) baseY).getD (remap k) false =
          (runGates gs (List.ofFn x)).getD k false := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil =>
      intro _ k hk
      simp only [List.length_nil, Nat.add_zero] at hk
      simp only [List.map_nil, runGates_nil, remap, hk, ↓reduceIte]
      exact (hmap k hk).1
    | append_singleton gs g ih =>
      intro hgs k hk
      have hgs' : gs.length ≤ M₀.gates.length := by simp at hgs; omega
      have hlen_gs : (runGates gs (List.ofFn x)).length = n + gs.length := by
        rw [runGates_length, List.length_ofFn]
      have hlen_mgs : (runGates (gs.map fun g => ⟨g.op, g.inputs.map remap⟩) baseY).length =
          m + 2 + gs.length := by
        rw [runGates_length, hbaseY_len, List.length_map]
      simp only [List.map_append, List.map_singleton, runGates_append, runGates_cons, runGates_nil]
      by_cases hkn : k < n + gs.length
      · have hrm_lt : remap k < m + 2 + gs.length := by
          dsimp only [remap]
          split_ifs with h1 h2
          · have := (hmap k h1).2; omega
          · omega
          · omega
        unfold wireStep
        rw [getD_append_left _ _ (remap k) (by omega)]
        rw [getD_append_left _ _ k (by omega)]
        exact ih hgs' k hkn
      · have hk_eq : k = n + gs.length := by simp at hk; omega
        subst hk_eq
        have hrm_eq : remap (n + gs.length) = m + 2 + gs.length := by
          have h1 : ¬ (n + gs.length < n) := by omega
          have h2 : n + gs.length < n + M₀.gates.length := by simp at hgs; omega
          simp [remap, h1, h2]
        rw [hrm_eq, ← hlen_mgs, getD_wireStep_last, ← hlen_gs, getD_wireStep_last]
        congr 1
        rw [List.map_map]
        apply List.map_congr_left
        intro idx _
        dsimp only [Function.comp]
        by_cases hidx : idx < n + gs.length
        · exact ih hgs' idx hidx
        · have hrhs : (runGates gs (List.ofFn x)).getD idx false = false :=
            getD_of_ge_length _ idx (by omega)
          rw [hrhs]
          dsimp only [remap]
          split_ifs with h1 h2
          · omega
          · exact getD_of_ge_length _ _ (by rw [hlen_mgs]; omega)
          · rw [getD_runGates_prefix _ baseY (m + 1) (by omega), hbaseY_false]
  unfold Circuit.eval
  rw [wires_eq_runGates, wires_eq_runGates]
  have hsplit : (substCircuit n m wireMap M₀).gates =
      [⟨GateOp.and, []⟩, ⟨GateOp.or, []⟩] ++ (M₀.gates.map fun g => ⟨g.op, g.inputs.map remap⟩) := rfl
  rw [hsplit, runGates_append, hbaseY_step]
  change (runGates (M₀.gates.map fun g => ⟨g.op, g.inputs.map remap⟩) baseY).getD (remap M₀.output) false =
    (runGates M₀.gates (List.ofFn x)).getD M₀.output false
  by_cases hout : M₀.output < n + M₀.gates.length
  · exact hprefix M₀.gates le_rfl M₀.output hout
  · have hlen_x : (runGates M₀.gates (List.ofFn x)).length = n + M₀.gates.length := by
      rw [runGates_length, List.length_ofFn]
    rw [getD_of_ge_length _ M₀.output (by omega)]
    have h1 : ¬ M₀.output < n := by omega
    have hrm : remap M₀.output = m + 1 := by simp [remap, h1, hout]
    rw [hrm, getD_runGates_prefix _ baseY (m + 1) (by omega), hbaseY_false]

end Substitution

private theorem edge_filtration_reduction : ∀ (v w L k s size_cap T : ℕ) (B : Fin L → Fin w → Fin v) (C : PEqualNP.CircuitLowerBounds.Circuit), 1 ≤ s → s < k → 2 ^ T ≤ L → (∀ t : Fin L, ∀ a b : Fin w, (a : ℕ) < (b : ℕ) → (B t a : ℕ) < (B t b : ℕ)) → (∀ t₁ t₂ : Fin L, t₁ ≠ t₂ → ∀ a₁ b₁ a₂ b₂ : Fin w, a₁ ≠ b₁ → B t₁ a₁ = B t₂ a₂ → B t₁ b₁ = B t₂ b₂ → False) → (∀ t : Fin L, ∀ a b : Fin w, a ≠ b → ∀ S : Finset (Fin v), S.card = s → (∀ z ∈ S, ∀ c : Fin w, B t c ≠ z) → (∀ z ∈ S, ∃ t₁ : Fin L, (t₁ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B t₁ c₁ = B t a ∧ B t₁ c₂ = z)) → (∀ z ∈ S, ∃ t₂ : Fin L, (t₂ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B t₂ c₁ = B t b ∧ B t₂ c₂ = z)) → (∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → ∃ t₃ : Fin L, (t₃ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B t₃ c₁ = z₁ ∧ B t₃ c₂ = z₂)) → False) → PEqualNP.MetaComplexity.FanInTwo C → C.size ≤ size_cap → (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T → (∀ x : Fin (v * (v - 1) / 2) → Bool, (C.eval (List.ofFn x) = true ↔ (∃ K : Finset (Fin v), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) → ∃ M : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ size_cap + T + 3 ∧ (∀ y : Fin (w * (w - 1) / 2) → Bool, (∃ K : Finset (Fin w), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → M.eval (List.ofFn y) = true) ∧ (∀ y : Fin (w * (w - 1) / 2) → Bool, (¬ ∃ K : Finset (Fin w), K.card = k - s + 1 ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → M.eval (List.ofFn y) = false) := by
  classical
  intro v w L k s size_cap T B C hs hsk h2T hBmono hBdisj hBfree hfit hsize hnot hC
  let n : ℕ := v * (v - 1) / 2
  let m : ℕ := w * (w - 1) / 2
  let edgeIdx : Fin v → Fin v → ℕ := fun i j => (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)
  let edgeIdxW : Fin w → Fin w → ℕ := fun a b => (b : ℕ) * ((b : ℕ) - 1) / 2 + (a : ℕ)
  -- E t marks all edge indices belonging to some block u < t
  let E : Fin (L + 1) → Fin n → Bool := fun t idx =>
    decide (∃ u : Fin L, (u : ℕ) < (t : ℕ) ∧ ∃ a b : Fin w, (a : ℕ) < (b : ℕ) ∧
      edgeIdx (B u a) (B u b) = (idx : ℕ))
  let P : (Fin n → Bool) → Prop := fun x =>
    ∃ K : Finset (Fin v), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
      (List.ofFn x).getD (edgeIdx i j) false = true
  have hE : ∀ (t : Fin L) (idx : Fin n),
      E ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ idx = true →
      E ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ idx = true := by
    intro t idx h
    simp only [E, decide_eq_true_eq] at h ⊢
    rcases h with ⟨u, hu, a, b, hab, heq⟩
    exact ⟨u, Nat.lt_succ_of_lt hu, a, b, hab, heq⟩
  have hP0 : ¬ P (fun _ => false) := by
    rintro ⟨K, hKcard, hKedge⟩
    have h2le : 2 ≤ K.card := by omega
    rcases Finset.one_lt_card.mp (by omega : 1 < K.card) with ⟨i, hi, j, hj, hij⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have h1 := hKedge i hi j hj hlt
      have hlt_n := PEqualNP.Outside.L_clb_254.Red.pair_lt_tri i j hlt
      simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt_n] at h1
    · have h1 := hKedge j hj i hi hgt
      have hlt_n := PEqualNP.Outside.L_clb_254.Red.pair_lt_tri j i hgt
      simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt_n] at h1
  have hhalve := PEqualNP.Outside.L_clb_254.Red.halving_aux E hE P T size_cap 0 L (fun _ => false) C
    (by omega) le_rfl (fun _ hi => absurd hi (by decide)) hP0 hfit hsize hnot
    (fun x _ hPx => (hC x).mpr hPx)
    (fun x _ _ hPx => Bool.eq_false_iff.mpr (fun h => hPx ((hC x).mp h)))
  rcases hhalve with ⟨t, h, M₀, hhE, hPh, hM₀mono, hM₀size, hM₀pos, hM₀neg⟩
  -- Define wireMap for block t and base vector h
  let wireMap : ℕ → ℕ := fun idx =>
    if hidx : idx < n then
      if h ⟨idx, hidx⟩ = true then m
      else if hex : ∃ a b : Fin w, (a : ℕ) < (b : ℕ) ∧ edgeIdx (B t a) (B t b) = idx then
        let a := Classical.choose hex
        let b := Classical.choose (Classical.choose_spec hex)
        edgeIdxW a b
      else m + 1
    else m + 1
  let M : PEqualNP.CircuitLowerBounds.Circuit :=
    PEqualNP.Outside.L_clb_254.Red.substCircuit n m wireMap M₀
  -- For any y, define the lifted vector xOf y on Fin n
  let xOf : (Fin m → Bool) → (Fin n → Bool) := fun y idx =>
    if h idx = true then true
    else if hex : ∃ a b : Fin w, (a : ℕ) < (b : ℕ) ∧ edgeIdx (B t a) (B t b) = (idx : ℕ) then
      let a := Classical.choose hex
      let b := Classical.choose (Classical.choose_spec hex)
      (List.ofFn y).getD (edgeIdxW a b) false
    else false
  have hB_inj : Function.Injective (B t) := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hBmono t a b hlt; omega
    · have := hBmono t b a hgt; omega
  have hMeval : ∀ y : Fin m → Bool, M.eval (List.ofFn y) = M₀.eval (List.ofFn (xOf y)) := by
    intro y
    refine PEqualNP.Outside.L_clb_254.Red.substCircuit_eval n m wireMap M₀ (xOf y) y ?_
    intro idx hidx
    have hxget : (List.ofFn (xOf y)).getD idx false = xOf y ⟨idx, hidx⟩ := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hidx]
    rw [hxget]
    dsimp only [wireMap, xOf]
    rw [dif_pos hidx]
    by_cases hh1 : h ⟨idx, hidx⟩ = true
    · rw [if_pos hh1, if_pos hh1]
      refine ⟨?_, by omega⟩
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
    · rw [if_neg hh1, if_neg hh1]
      by_cases hex : ∃ a b : Fin w, (a : ℕ) < (b : ℕ) ∧ edgeIdx (B t a) (B t b) = idx
      · rw [dif_pos hex, dif_pos hex]
        let a := Classical.choose hex
        let b := Classical.choose (Classical.choose_spec hex)
        have hspec : (a : ℕ) < (b : ℕ) ∧ edgeIdx (B t a) (B t b) = idx :=
          Classical.choose_spec (Classical.choose_spec hex)
        have hlt_m : edgeIdxW a b < m := PEqualNP.Outside.L_clb_254.Red.pair_lt_tri a b hspec.1
        refine ⟨?_, Nat.lt_trans hlt_m (by omega)⟩
        exact PEqualNP.Outside.L_clb_254.Red.getD_append_left (List.ofFn y) [true, false] (edgeIdxW a b)
          (by simp [hlt_m])
      · rw [dif_neg hex, dif_neg hex]
        refine ⟨?_, by omega⟩
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
  have hxOf_ge_h : ∀ (y : Fin m → Bool) (idx : Fin n), h idx = true → xOf y idx = true := by
    intro y idx hh1
    simp [xOf, hh1]
  have hxOf_le_E : ∀ (y : Fin m → Bool) (idx : Fin n),
      xOf y idx = true → E ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ idx = true := by
    intro y idx hx1
    dsimp only [xOf] at hx1
    by_cases hh1 : h idx = true
    · exact hE t idx (hhE idx hh1)
    · rw [if_neg hh1] at hx1
      by_cases hex : ∃ a b : Fin w, (a : ℕ) < (b : ℕ) ∧ edgeIdx (B t a) (B t b) = (idx : ℕ)
      · rcases hex with ⟨a, b, hab, heq⟩
        simp only [E, decide_eq_true_eq]
        exact ⟨t, Nat.lt_succ_self t.val, a, b, hab, heq⟩
      · rw [dif_neg hex] at hx1
        exact absurd hx1 (by decide)
  have hxOf_on_Bt : ∀ (y : Fin m → Bool) (a b : Fin w), (a : ℕ) < (b : ℕ) →
      (List.ofFn y).getD (edgeIdxW a b) false = true →
      (List.ofFn (xOf y)).getD (edgeIdx (B t a) (B t b)) false = true := by
    intro y a b hab hy
    have hBab : (B t a : ℕ) < (B t b : ℕ) := hBmono t a b hab
    have hlt_n : edgeIdx (B t a) (B t b) < n := PEqualNP.Outside.L_clb_254.Red.pair_lt_tri (B t a) (B t b) hBab
    rw [show (List.ofFn (xOf y)).getD (edgeIdx (B t a) (B t b)) false =
        xOf y ⟨edgeIdx (B t a) (B t b), hlt_n⟩ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt_n]]
    dsimp only [xOf]
    by_cases hh1 : h ⟨edgeIdx (B t a) (B t b), hlt_n⟩ = true
    · simp [hh1]
    · rw [if_neg hh1]
      have hex : ∃ a' b' : Fin w, (a' : ℕ) < (b' : ℕ) ∧
          edgeIdx (B t a') (B t b') = edgeIdx (B t a) (B t b) := ⟨a, b, hab, rfl⟩
      rw [dif_pos hex]
      let a' := Classical.choose hex
      let b' := Classical.choose (Classical.choose_spec hex)
      have hspec : (a' : ℕ) < (b' : ℕ) ∧
          edgeIdx (B t a') (B t b') = edgeIdx (B t a) (B t b) :=
        Classical.choose_spec (Classical.choose_spec hex)
      have hpair := PEqualNP.Outside.L_clb_254.Red.tri_inj (B t a') (B t b') (B t a) (B t b)
        (hBmono t a' b' hspec.1) hBab hspec.2
      have ha' : a' = a := hB_inj hpair.1
      have hb' : b' = b := hB_inj hpair.2
      change (List.ofFn y).getD (edgeIdxW a' b') false = true
      rw [ha', hb']
      exact hy
  have hxOf_edge_cases : ∀ (y : Fin m → Bool) (i j : Fin v), (i : ℕ) < (j : ℕ) →
      (List.ofFn (xOf y)).getD (edgeIdx i j) false = true →
      (List.ofFn h).getD (edgeIdx i j) false = true ∨
      ∃ a b : Fin w, (a : ℕ) < (b : ℕ) ∧ B t a = i ∧ B t b = j ∧
        (List.ofFn y).getD (edgeIdxW a b) false = true := by
    intro y i j hij hx1
    have hlt_n : edgeIdx i j < n := PEqualNP.Outside.L_clb_254.Red.pair_lt_tri i j hij
    rw [show (List.ofFn (xOf y)).getD (edgeIdx i j) false = xOf y ⟨edgeIdx i j, hlt_n⟩ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt_n]] at hx1
    rw [show (List.ofFn h).getD (edgeIdx i j) false = h ⟨edgeIdx i j, hlt_n⟩ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt_n]]
    dsimp only [xOf] at hx1
    by_cases hh1 : h ⟨edgeIdx i j, hlt_n⟩ = true
    · exact Or.inl hh1
    · rw [if_neg hh1] at hx1
      by_cases hex : ∃ a b : Fin w, (a : ℕ) < (b : ℕ) ∧ edgeIdx (B t a) (B t b) = edgeIdx i j
      · rw [dif_pos hex] at hx1
        let a := Classical.choose hex
        let b := Classical.choose (Classical.choose_spec hex)
        have hspec : (a : ℕ) < (b : ℕ) ∧ edgeIdx (B t a) (B t b) = edgeIdx i j :=
          Classical.choose_spec (Classical.choose_spec hex)
        have hpair := PEqualNP.Outside.L_clb_254.Red.tri_inj (B t a) (B t b) i j
          (hBmono t a b hspec.1) hij hspec.2
        exact Or.inr ⟨a, b, hspec.1, hpair.1, hpair.2, hx1⟩
      · rw [dif_neg hex] at hx1
        exact absurd hx1 (by decide)
  have hh_earlier : ∀ i j : Fin v, (i : ℕ) < (j : ℕ) →
      (List.ofFn h).getD (edgeIdx i j) false = true →
      ∃ u : Fin L, (u : ℕ) < (t : ℕ) ∧ ∃ c₁ c₂ : Fin w, B u c₁ = i ∧ B u c₂ = j := by
    intro i j hij hh1
    have hlt_n : edgeIdx i j < n := PEqualNP.Outside.L_clb_254.Red.pair_lt_tri i j hij
    have hh1' : h ⟨edgeIdx i j, hlt_n⟩ = true := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt_n] using hh1
    have hEt := hhE ⟨edgeIdx i j, hlt_n⟩ hh1'
    simp only [E, decide_eq_true_eq] at hEt
    rcases hEt with ⟨u, hu, c₁, c₂, hc, heq⟩
    have hpair := PEqualNP.Outside.L_clb_254.Red.tri_inj (B u c₁) (B u c₂) i j
      (hBmono u c₁ c₂ hc) hij heq
    exact ⟨u, hu, c₁, c₂, hpair.1, hpair.2⟩
  refine ⟨M, PEqualNP.Outside.L_clb_254.Red.substCircuit_monotone2 n m wireMap M₀ hM₀mono, ?_, ?_, ?_⟩
  · have hsz : M.size = M₀.size + 2 := PEqualNP.Outside.L_clb_254.Red.substCircuit_size n m wireMap M₀
    omega
  · -- Forward: y has a k-clique → M.eval (List.ofFn y) = true
    rintro y ⟨K, hKcard, hKedge⟩
    rw [hMeval y]
    refine hM₀pos (xOf y) (hxOf_ge_h y) ?_
    refine ⟨K.image (B t), by rw [Finset.card_image_of_injective K hB_inj, hKcard], ?_⟩
    intro i hi j hj hij
    rcases Finset.mem_image.mp hi with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hj with ⟨b, hb, rfl⟩
    have hab : (a : ℕ) < (b : ℕ) := by
      by_contra hge
      have hle : (b : ℕ) ≤ (a : ℕ) := Nat.le_of_not_lt hge
      rcases eq_or_lt_of_le hle with heq | hlt
      · have : b = a := Fin.ext heq; subst this; omega
      · have := hBmono t b a hlt; omega
    exact hxOf_on_Bt y a b hab (hKedge a ha b hb hab)
  · -- Backward: y has NO (k - s + 1)-clique → M.eval (List.ofFn y) = false
    intro y hnoY
    rw [hMeval y]
    refine hM₀neg (xOf y) (hxOf_ge_h y) (hxOf_le_E y) ?_
    rintro ⟨K, hKcard, hKedge⟩
    let Bimg : Finset (Fin v) := Finset.univ.image (B t)
    let Kin : Finset (Fin v) := K ∩ Bimg
    let Kout : Finset (Fin v) := K \ Bimg
    have hsplit_card : Kin.card + Kout.card = k := by
      rw [Finset.card_inter_add_card_sdiff, hKcard]
    -- Helper: any edge of xOf y with at least one endpoint outside Bimg must be an edge of h (hence earlier block < t)
    have hedge_out : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → (i ∉ Bimg ∨ j ∉ Bimg) →
        ∃ u : Fin L, (u : ℕ) < (t : ℕ) ∧ ∃ c₁ c₂ : Fin w, B u c₁ = i ∧ B u c₂ = j := by
      intro i hi j hj hij hout
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · rcases hxOf_edge_cases y i j hlt (hKedge i hi j hj hlt) with hh1 | ⟨a, b, _, rfl, rfl, _⟩
        · exact hh_earlier i j hlt hh1
        · rcases hout with h1 | h2
          · exact absurd (Finset.mem_image_of_mem (B t) (Finset.mem_univ a)) h1
          · exact absurd (Finset.mem_image_of_mem (B t) (Finset.mem_univ b)) h2
      · rcases hxOf_edge_cases y j i hgt (hKedge j hj i hi hgt) with hh1 | ⟨a, b, _, rfl, rfl, _⟩
        · rcases hh_earlier j i hgt hh1 with ⟨u, hu, c₁, c₂, h1, h2⟩
          exact ⟨u, hu, c₂, c₁, h2, h1⟩
        · rcases hout with h1 | h2
          · exact absurd (Finset.mem_image_of_mem (B t) (Finset.mem_univ b)) h1
          · exact absurd (Finset.mem_image_of_mem (B t) (Finset.mem_univ a)) h2
    -- First show 2 ≤ Kin.card (else K is a k-clique in h!)
    have hKin2 : 2 ≤ Kin.card := by
      by_contra hlt2
      apply hPh
      refine ⟨K, hKcard, ?_⟩
      intro i hi j hj hij
      rcases hxOf_edge_cases y i j hij (hKedge i hi j hj hij) with hh1 | ⟨a, b, hab, rfl, rfl, _⟩
      · exact hh1
      · have hia : B t a ∈ Kin := Finset.mem_inter.mpr ⟨hi, Finset.mem_image_of_mem (B t) (Finset.mem_univ a)⟩
        have hib : B t b ∈ Kin := Finset.mem_inter.mpr ⟨hj, Finset.mem_image_of_mem (B t) (Finset.mem_univ b)⟩
        have hne : B t a ≠ B t b := fun heq => by have := hB_inj heq; omega
        have h2 : 2 ≤ Kin.card := by
          have hsub : ({B t a, B t b} : Finset (Fin v)) ⊆ Kin := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have := Finset.card_le_card hsub
          rwa [Finset.card_pair hne] at this
        omega
    -- Now show Kout.card < s (else locally-s-clique-free contradiction!)
    have hKout_lt : Kout.card < s := by
      by_contra hge
      have hsle : s ≤ Kout.card := Nat.le_of_not_lt hge
      rcases Finset.exists_subset_card_eq hsle with ⟨S, hSKout, hScard⟩
      rcases Finset.one_lt_card.mp (by omega : 1 < Kin.card) with ⟨va, hva, vb, hvb, hvab⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hva).2 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hvb).2 with ⟨b, _, rfl⟩
      have hab : a ≠ b := fun heq => hvab (congrArg (B t) heq)
      have haK : B t a ∈ K := (Finset.mem_inter.mp hva).1
      have hbK : B t b ∈ K := (Finset.mem_inter.mp hvb).1
      refine hBfree t a b hab S hScard ?_ ?_ ?_ ?_
      · intro z hz c hc
        have hzout : z ∈ Kout := hSKout hz
        have hnotin : z ∉ Bimg := (Finset.mem_sdiff.mp hzout).2
        exact hnotin (hc ▸ Finset.mem_image_of_mem (B t) (Finset.mem_univ c))
      · intro z hz
        have hzK : z ∈ K := (Finset.mem_sdiff.mp (hSKout hz)).1
        have hznot : z ∉ Bimg := (Finset.mem_sdiff.mp (hSKout hz)).2
        have hne : B t a ≠ z := fun heq => hznot (heq ▸ (Finset.mem_inter.mp hva).2)
        exact hedge_out (B t a) haK z hzK hne (Or.inr hznot)
      · intro z hz
        have hzK : z ∈ K := (Finset.mem_sdiff.mp (hSKout hz)).1
        have hznot : z ∉ Bimg := (Finset.mem_sdiff.mp (hSKout hz)).2
        have hne : B t b ≠ z := fun heq => hznot (heq ▸ (Finset.mem_inter.mp hvb).2)
        exact hedge_out (B t b) hbK z hzK hne (Or.inr hznot)
      · intro z₁ hz₁ z₂ hz₂ hz12
        have hz1K : z₁ ∈ K := (Finset.mem_sdiff.mp (hSKout hz₁)).1
        have hz2K : z₂ ∈ K := (Finset.mem_sdiff.mp (hSKout hz₂)).1
        have hz1not : z₁ ∉ Bimg := (Finset.mem_sdiff.mp (hSKout hz₁)).2
        exact hedge_out z₁ hz1K z₂ hz2K hz12 (Or.inl hz1not)
    -- So Kin.card ≥ k - s + 1! Pull back Kin to Fin w!
    let Kpre : Finset (Fin w) := Finset.univ.filter (fun a : Fin w => B t a ∈ Kin)
    have hKpre_img : Kpre.image (B t) = Kin := by
      ext z
      simp only [Finset.mem_image, Kpre, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hz
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hz).2 with ⟨a, _, rfl⟩
        exact ⟨a, hz, rfl⟩
    have hKpre_card : k - s + 1 ≤ Kpre.card := by
      have hcard : Kpre.card = Kin.card := by
        rw [← Finset.card_image_of_injective Kpre hB_inj, hKpre_img]
      omega
    rcases Finset.exists_subset_card_eq hKpre_card with ⟨Kw, hKwSub, hKwCard⟩
    apply hnoY
    refine ⟨Kw, hKwCard, ?_⟩
    intro a ha b hb hab
    have haK : B t a ∈ K := (Finset.mem_inter.mp (Finset.mem_filter.mp (hKwSub ha)).2).1
    have hbK : B t b ∈ K := (Finset.mem_inter.mp (Finset.mem_filter.mp (hKwSub hb)).2).1
    have hBab : (B t a : ℕ) < (B t b : ℕ) := hBmono t a b hab
    rcases hxOf_edge_cases y (B t a) (B t b) hBab (hKedge (B t a) haK (B t b) hbK hBab) with
      hh1 | ⟨a', b', _, ha', hb', hy'⟩
    · rcases hh_earlier (B t a) (B t b) hBab hh1 with ⟨u, hu, c₁, c₂, hc₁, hc₂⟩
      have hut : t ≠ u := fun heq => by subst heq; exact Nat.lt_irrefl _ hu
      have hab_ne : a ≠ b := fun heq => by subst heq; omega
      exact False.elim (hBdisj t u hut a b c₁ c₂ hab_ne hc₁.symm hc₂.symm)
    · have ha_eq : a' = a := hB_inj ha'
      have hb_eq : b' = b := hB_inj hb'
      rwa [ha_eq, hb_eq] at hy'

end Red


namespace Mono

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- Section 1: Pure-ℕ arithmetic and combinatorial bounds

private lemma factorial_le_pow : ∀ k : ℕ, k.factorial ≤ k ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (k + 1) ?_
    exact le_trans ih (Nat.pow_le_pow_left (Nat.le_succ k) k)

private lemma choose_ratio_le {n k : ℕ} (hkn : k ≤ n) :
    ∀ t : ℕ, t ≤ k → n ^ t * (n - t).choose (k - t) ≤ k ^ t * n.choose k := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have hnt_pos : 0 < n - t := by omega
    have hnk_step : n * (k - t) ≤ k * (n - t) := by
      zify [show t ≤ k by omega, show t ≤ n by omega]
      nlinarith
    have hchoose_eq : (n - t) * (n - (t + 1)).choose (k - (t + 1)) =
        (k - t) * (n - t).choose (k - t) := by
      have h1 : n - t = (n - (t + 1)) + 1 := by omega
      have h2 : k - t = (k - (t + 1)) + 1 := by omega
      have hsub1 : (n - (t + 1)) - (k - (t + 1)) = n - k := by omega
      have hsub2 : (n - t) - (k - t) = n - k := by omega
      have hpos_f : 0 < (k - (t + 1)).factorial * (n - k).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      have hlhs : ((n - t) * (n - (t + 1)).choose (k - (t + 1))) *
          ((k - (t + 1)).factorial * (n - k).factorial) = (n - t).factorial := by
        have hm := Nat.choose_mul_factorial_mul_factorial (by omega : k - (t + 1) ≤ n - (t + 1))
        rw [hsub1] at hm
        calc
          ((n - t) * (n - (t + 1)).choose (k - (t + 1))) *
              ((k - (t + 1)).factorial * (n - k).factorial)
              = (n - t) * ((n - (t + 1)).choose (k - (t + 1)) * (k - (t + 1)).factorial * (n - k).factorial) := by ring
          _ = (n - t) * (n - (t + 1)).factorial := by rw [hm]
          _ = (n - t).factorial := by rw [h1, Nat.factorial_succ]
      have hrhs : ((k - t) * (n - t).choose (k - t)) *
          ((k - (t + 1)).factorial * (n - k).factorial) = (n - t).factorial := by
        have hm := Nat.choose_mul_factorial_mul_factorial (by omega : k - t ≤ n - t)
        rw [hsub2] at hm
        have hf : (k - t) * (k - (t + 1)).factorial = (k - t).factorial := by
          rw [h2, Nat.factorial_succ]
        calc
          ((k - t) * (n - t).choose (k - t)) * ((k - (t + 1)).factorial * (n - k).factorial)
              = (n - t).choose (k - t) * ((k - t) * (k - (t + 1)).factorial) * (n - k).factorial := by ring
          _ = (n - t).choose (k - t) * (k - t).factorial * (n - k).factorial := by rw [hf]
          _ = (n - t).factorial := hm
      exact Nat.eq_of_mul_eq_mul_right hpos_f (hlhs.trans hrhs.symm)
    have hmul : (n - t) * (n ^ (t + 1) * (n - (t + 1)).choose (k - (t + 1))) ≤
        (n - t) * (k ^ (t + 1) * n.choose k) := by
      calc
        (n - t) * (n ^ (t + 1) * (n - (t + 1)).choose (k - (t + 1)))
            = n * n ^ t * ((n - t) * (n - (t + 1)).choose (k - (t + 1))) := by
              rw [pow_succ']; ring
        _ = n * n ^ t * ((k - t) * (n - t).choose (k - t)) := by rw [hchoose_eq]
        _ = (n * (k - t)) * (n ^ t * (n - t).choose (k - t)) := by ring
        _ ≤ (k * (n - t)) * (k ^ t * n.choose k) :=
              Nat.mul_le_mul hnk_step (ih (by omega))
        _ = (n - t) * (k ^ (t + 1) * n.choose k) := by rw [pow_succ']; ring
    exact Nat.le_of_mul_le_mul_left hmul hnt_pos

private lemma choose_sub_antitone {n k r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (h2k : r₂ ≤ k) (hkn : k ≤ n) :
    (n - r₂).choose (k - r₂) ≤ (n - r₁).choose (k - r₁) := by
  have hdiff2 : (n - r₂) - (k - r₂) = n - k := by omega
  have hdiff1 : (n - r₁) - (k - r₁) = n - k := by omega
  rw [← Nat.choose_symm (by omega : k - r₂ ≤ n - r₂), hdiff2]
  rw [← Nat.choose_symm (by omega : k - r₁ ≤ n - r₁), hdiff1]
  exact Nat.choose_le_choose (n - k) (by omega)

-- Section 2: Uniform Erdős–Rado Sunflower Lemma and non-uniform wrapper

private def IsSunflower {α : Type*} [DecidableEq α] (𝒮 : Finset (Finset α)) (Y : Finset α) : Prop :=
  ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, A ≠ B → A ∩ B = Y

private lemma exists_max_disjoint {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) :
    ∃ 𝒟 ⊆ ℱ,
      (∀ A ∈ 𝒟, ∀ B ∈ 𝒟, A ≠ B → Disjoint A B) ∧
      ∀ C ∈ ℱ, C.Nonempty → ∃ D ∈ 𝒟, ¬ Disjoint C D := by
  classical
  let Good : Finset (Finset (Finset α)) :=
    ℱ.powerset.filter (fun 𝒟 => ∀ A ∈ 𝒟, ∀ B ∈ 𝒟, A ≠ B → Disjoint A B)
  have hne : Good.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun _ h => nomatch h⟩⟩
  rcases Finset.exists_max_image Good Finset.card hne with ⟨𝒟, h𝒟G, hmax⟩
  rcases Finset.mem_filter.mp h𝒟G with ⟨h𝒟sub, h𝒟disj⟩
  refine ⟨𝒟, Finset.mem_powerset.mp h𝒟sub, h𝒟disj, ?_⟩
  intro C hCℱ hCne
  by_contra hnone
  push Not at hnone
  have hCnot : C ∉ 𝒟 := by
    intro hC𝒟
    rcases hCne with ⟨x, hx⟩
    exact Finset.disjoint_left.mp (hnone C hC𝒟) hx hx
  have hmemG : insert C 𝒟 ∈ Good := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hCℱ (Finset.mem_powerset.mp h𝒟sub)), ?_⟩
    intro A hA B hB hAB
    rcases Finset.mem_insert.mp hA with rfl | hA' <;>
      rcases Finset.mem_insert.mp hB with rfl | hB'
    · exact absurd rfl hAB
    · exact hnone B hB'
    · exact (hnone A hA').symm
    · exact h𝒟disj A hA' B hB' hAB
  have hle := hmax (insert C 𝒟) hmemG
  rw [Finset.card_insert_of_notMem hCnot] at hle
  omega

private lemma erdos_rado_uniform {α : Type*} [DecidableEq α] :
    ∀ (r p : ℕ) (ℱ : Finset (Finset α)),
      1 ≤ p →
      (∀ A ∈ ℱ, A.card = r) →
      r.factorial * p ^ r < ℱ.card →
      ∃ 𝒮 ⊆ ℱ, ∃ Y : Finset α, 𝒮.card = p ∧ IsSunflower 𝒮 Y := by
  classical
  intro r
  induction r with
  | zero =>
    intro p ℱ _ hcard hgt
    have hsub : ℱ ⊆ {∅} := by
      intro A hA
      exact Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (hcard A hA))
    have hle : ℱ.card ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
    simp only [Nat.factorial_zero, pow_zero, mul_one] at hgt
    omega
  | succ r ih =>
    intro p ℱ hp hcard hgt
    rcases exists_max_disjoint ℱ with ⟨𝒟, h𝒟sub, h𝒟disj, h𝒟max⟩
    by_cases hDbig : p ≤ 𝒟.card
    · rcases Finset.exists_subset_card_eq hDbig with ⟨𝒮, h𝒮𝒟, h𝒮card⟩
      refine ⟨𝒮, Finset.Subset.trans h𝒮𝒟 h𝒟sub, ∅, h𝒮card, ?_⟩
      intro A hA B hB hAB
      exact Finset.disjoint_iff_inter_eq_empty.mp (h𝒟disj A (h𝒮𝒟 hA) B (h𝒮𝒟 hB) hAB)
    · have hDlt : 𝒟.card ≤ p := by omega
      let U : Finset α := 𝒟.biUnion id
      have hUcard : U.card ≤ p * (r + 1) := by
        calc
          U.card ≤ ∑ D ∈ 𝒟, D.card := Finset.card_biUnion_le
          _ = ∑ _D ∈ 𝒟, (r + 1) := Finset.sum_congr rfl (fun D hD => hcard D (h𝒟sub hD))
          _ = 𝒟.card * (r + 1) := by simp
          _ ≤ p * (r + 1) := Nat.mul_le_mul_right (r + 1) hDlt
      have hcov : ℱ ⊆ U.biUnion (fun x => ℱ.filter (fun A => x ∈ A)) := by
        intro A hA
        have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hcard A hA]; omega)
        rcases h𝒟max A hA hAne with ⟨D, hD𝒟, hndisj⟩
        rcases Finset.not_disjoint_iff.mp hndisj with ⟨x, hxA, hxD⟩
        exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_biUnion.mpr ⟨D, hD𝒟, hxD⟩,
          Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
      have hex_x : ∃ x ∈ U, r.factorial * p ^ r < (ℱ.filter (fun A => x ∈ A)).card := by
        by_contra hnone
        push Not at hnone
        have hle : ℱ.card ≤ (r + 1).factorial * p ^ (r + 1) := by
          calc
            ℱ.card ≤ (U.biUnion (fun x => ℱ.filter (fun A => x ∈ A))).card := Finset.card_le_card hcov
            _ ≤ ∑ x ∈ U, (ℱ.filter (fun A => x ∈ A)).card := Finset.card_biUnion_le
            _ ≤ ∑ _x ∈ U, (r.factorial * p ^ r) := Finset.sum_le_sum hnone
            _ = U.card * (r.factorial * p ^ r) := by simp
            _ ≤ (p * (r + 1)) * (r.factorial * p ^ r) := Nat.mul_le_mul_right _ hUcard
            _ = (r + 1).factorial * p ^ (r + 1) := by rw [Nat.factorial_succ, pow_succ']; ring
        omega
      rcases hex_x with ⟨x, _, hxbig⟩
      let ℱx : Finset (Finset α) := ℱ.filter (fun A => x ∈ A)
      let ℱ' : Finset (Finset α) := ℱx.image (fun A => A.erase x)
      have hinj : Set.InjOn (fun A : Finset α => A.erase x) (↑ℱx : Set (Finset α)) := by
        intro A hA B hB heq
        dsimp only at heq
        have hxA : x ∈ A := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
        have hxB : x ∈ B := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
        rw [← Finset.insert_erase hxA, ← Finset.insert_erase hxB, heq]
      have hℱ'card : ℱ'.card = ℱx.card := Finset.card_image_of_injOn hinj
      have hℱ'sz : ∀ B ∈ ℱ', B.card = r := by
        intro B hB
        rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
        rcases Finset.mem_filter.mp hA with ⟨hAℱ, hxA⟩
        rw [Finset.card_erase_of_mem hxA, hcard A hAℱ]; omega
      have hℱ'gt : r.factorial * p ^ r < ℱ'.card := by
        rw [hℱ'card]; exact hxbig
      rcases ih p ℱ' hp hℱ'sz hℱ'gt with ⟨𝒮', h𝒮'sub, Y', h𝒮'card, h𝒮'sf⟩
      have hxnot : ∀ A' ∈ 𝒮', x ∉ A' := by
        intro A' hA'
        rcases Finset.mem_image.mp (h𝒮'sub hA') with ⟨A, _, rfl⟩
        exact Finset.notMem_erase x A
      let 𝒮 : Finset (Finset α) := 𝒮'.image (insert x)
      have h𝒮sub : 𝒮 ⊆ ℱ := by
        intro A hA
        rcases Finset.mem_image.mp hA with ⟨A', hA', rfl⟩
        rcases Finset.mem_image.mp (h𝒮'sub hA') with ⟨A₀, hA₀, rfl⟩
        rcases Finset.mem_filter.mp hA₀ with ⟨hA₀ℱ, hxA₀⟩
        rwa [Finset.insert_erase hxA₀]
      have hinj2 : Set.InjOn (insert x) (↑𝒮' : Set (Finset α)) := by
        intro A' hA' B' hB' heq
        have hxA' : x ∉ A' := hxnot A' (Finset.mem_coe.mp hA')
        have hxB' : x ∉ B' := hxnot B' (Finset.mem_coe.mp hB')
        have h1 := congrArg (fun S => S.erase x) heq
        rwa [Finset.erase_insert hxA', Finset.erase_insert hxB'] at h1
      refine ⟨𝒮, h𝒮sub, insert x Y', by rw [Finset.card_image_of_injOn hinj2, h𝒮'card], ?_⟩
      intro A hA B hB hAB
      rcases Finset.mem_image.mp hA with ⟨A', hA', rfl⟩
      rcases Finset.mem_image.mp hB with ⟨B', hB', rfl⟩
      have hne' : A' ≠ B' := fun h => hAB (congrArg (insert x) h)
      rw [← Finset.insert_inter_distrib, h𝒮'sf A' hA' B' hB' hne']

private lemma erdos_rado_le {α : Type*} [DecidableEq α] (l p : ℕ) (hl : 1 ≤ l) (hp : 2 ≤ p)
    (ℱ : Finset (Finset α))
    (hsz : ∀ A ∈ ℱ, 1 ≤ A.card ∧ A.card ≤ l)
    (hcard : l * l.factorial * p ^ l < ℱ.card) :
    ∃ 𝒮 ⊆ ℱ, ∃ Y : Finset α, 𝒮.card = p ∧ IsSunflower 𝒮 Y ∧ ∀ A ∈ 𝒮, Y ⊂ A := by
  classical
  have hcov : ℱ ⊆ (Finset.Icc 1 l).biUnion (fun r => ℱ.filter (fun A => A.card = r)) := by
    intro A hA
    have h1 := hsz A hA
    exact Finset.mem_biUnion.mpr ⟨A.card, Finset.mem_Icc.mpr h1, Finset.mem_filter.mpr ⟨hA, rfl⟩⟩
  have hex_r : ∃ r ∈ Finset.Icc 1 l, l.factorial * p ^ l < (ℱ.filter (fun A => A.card = r)).card := by
    by_contra hnone
    push Not at hnone
    have hle : ℱ.card ≤ l * l.factorial * p ^ l := by
      calc
        ℱ.card ≤ ((Finset.Icc 1 l).biUnion (fun r => ℱ.filter (fun A => A.card = r))).card :=
              Finset.card_le_card hcov
        _ ≤ ∑ r ∈ Finset.Icc 1 l, (ℱ.filter (fun A => A.card = r)).card := Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ Finset.Icc 1 l, (l.factorial * p ^ l) := Finset.sum_le_sum hnone
        _ = (Finset.Icc 1 l).card * (l.factorial * p ^ l) := by simp
        _ = l * l.factorial * p ^ l := by simp [Nat.card_Icc]; ring
    omega
  rcases hex_r with ⟨r, hrIcc, hrbig⟩
  have hrl : r ≤ l := (Finset.mem_Icc.mp hrIcc).2
  have hrf_le : r.factorial * p ^ r ≤ l.factorial * p ^ l :=
    Nat.mul_le_mul (Nat.factorial_le hrl) (Nat.pow_le_pow_right (by omega) hrl)
  rcases erdos_rado_uniform r p (ℱ.filter (fun A => A.card = r)) (by omega)
      (fun A hA => (Finset.mem_filter.mp hA).2) (lt_of_le_of_lt hrf_le hrbig) with
    ⟨𝒮, h𝒮sub, Y, h𝒮card, h𝒮sf⟩
  refine ⟨𝒮, Finset.Subset.trans h𝒮sub (Finset.filter_subset _ _), Y, h𝒮card, h𝒮sf, ?_⟩
  intro A hA
  have hlt1 : 1 < 𝒮.card := by omega
  rcases Finset.exists_mem_ne hlt1 A with ⟨B, hB, hBA⟩
  have hinter : A ∩ B = Y := h𝒮sf A hA B hB hBA.symm
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨hinter ▸ Finset.inter_subset_left, ?_⟩
  intro hYA
  have hAB : A ⊆ B := by rw [← hYA, ← hinter]; exact Finset.inter_subset_right
  have hcardA : A.card = r := (Finset.mem_filter.mp (h𝒮sub hA)).2
  have hcardB : B.card = r := (Finset.mem_filter.mp (h𝒮sub hB)).2
  exact hBA.symm (Finset.eq_of_subset_of_card_le hAB (by omega))

-- Section 3: Triangle edge indexing and graph encodings

private def edgeIdx {n : ℕ} (i j : Fin n) : ℕ :=
  (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)

private lemma pair_lt_tri {n : ℕ} (i j : Fin n) (hij : (i : ℕ) < (j : ℕ)) :
    edgeIdx i j < n * (n - 1) / 2 := by
  dsimp only [edgeIdx]
  have hj1 : (j : ℕ) + 1 ≤ n := j.isLt
  have h1 : (j : ℕ) * ((j : ℕ) - 1) + 2 * (j : ℕ) = ((j : ℕ) + 1) * (j : ℕ) := by
    cases h : (j : ℕ) with
    | zero => omega
    | succ m => rw [Nat.succ_sub_one]; ring
  have h2 : ((j : ℕ) + 1) * (j : ℕ) ≤ n * (n - 1) := Nat.mul_le_mul hj1 (by omega)
  have heven : 2 ∣ (j : ℕ) * ((j : ℕ) - 1) := by
    cases h : (j : ℕ) with
    | zero => exact ⟨0, by simp⟩
    | succ m =>
      have : (m + 1) * m = m * (m + 1) := Nat.mul_comm _ _
      rw [Nat.succ_sub_one, this]
      exact Nat.even_mul_succ_self m |>.two_dvd
  have hmul : 2 * ((j : ℕ) * ((j : ℕ) - 1) / 2) = (j : ℕ) * ((j : ℕ) - 1) :=
    Nat.mul_div_cancel' heven
  omega

private lemma tri_inj {n : ℕ} (i₁ j₁ i₂ j₂ : Fin n)
    (h1 : (i₁ : ℕ) < (j₁ : ℕ)) (h2 : (i₂ : ℕ) < (j₂ : ℕ))
    (heq : edgeIdx i₁ j₁ = edgeIdx i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  dsimp only [edgeIdx] at heq
  have hj_eq : (j₁ : ℕ) = (j₂ : ℕ) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (j₁ : ℕ) + 1 ≤ (j₂ : ℕ) := hlt
      have hmul : ((j₁ : ℕ) + 1) * (j₁ : ℕ) ≤ (j₂ : ℕ) * ((j₂ : ℕ) - 1) :=
        Nat.mul_le_mul hle (by omega)
      have hev1 : 2 * ((j₁ : ℕ) * ((j₁ : ℕ) - 1) / 2) = (j₁ : ℕ) * ((j₁ : ℕ) - 1) := by
        refine Nat.mul_div_cancel' ?_
        cases h : (j₁ : ℕ) with
        | zero => exact ⟨0, by simp⟩
        | succ m =>
          rw [Nat.succ_sub_one, Nat.mul_comm]
          exact Nat.even_mul_succ_self m |>.two_dvd
      have hev2 : 2 * ((j₂ : ℕ) * ((j₂ : ℕ) - 1) / 2) = (j₂ : ℕ) * ((j₂ : ℕ) - 1) := by
        refine Nat.mul_div_cancel' ?_
        cases h : (j₂ : ℕ) with
        | zero => exact ⟨0, by simp⟩
        | succ m =>
          rw [Nat.succ_sub_one, Nat.mul_comm]
          exact Nat.even_mul_succ_self m |>.two_dvd
      have hadd : (j₁ : ℕ) * ((j₁ : ℕ) - 1) + 2 * (j₁ : ℕ) = ((j₁ : ℕ) + 1) * (j₁ : ℕ) := by
        cases h : (j₁ : ℕ) with
        | zero => omega
        | succ m => rw [Nat.succ_sub_one]; ring
      omega
    · have hle : (j₂ : ℕ) + 1 ≤ (j₁ : ℕ) := hgt
      have hmul : ((j₂ : ℕ) + 1) * (j₂ : ℕ) ≤ (j₁ : ℕ) * ((j₁ : ℕ) - 1) :=
        Nat.mul_le_mul hle (by omega)
      have hev1 : 2 * ((j₁ : ℕ) * ((j₁ : ℕ) - 1) / 2) = (j₁ : ℕ) * ((j₁ : ℕ) - 1) := by
        refine Nat.mul_div_cancel' ?_
        cases h : (j₁ : ℕ) with
        | zero => exact ⟨0, by simp⟩
        | succ m =>
          rw [Nat.succ_sub_one, Nat.mul_comm]
          exact Nat.even_mul_succ_self m |>.two_dvd
      have hev2 : 2 * ((j₂ : ℕ) * ((j₂ : ℕ) - 1) / 2) = (j₂ : ℕ) * ((j₂ : ℕ) - 1) := by
        refine Nat.mul_div_cancel' ?_
        cases h : (j₂ : ℕ) with
        | zero => exact ⟨0, by simp⟩
        | succ m =>
          rw [Nat.succ_sub_one, Nat.mul_comm]
          exact Nat.even_mul_succ_self m |>.two_dvd
      have hadd : (j₂ : ℕ) * ((j₂ : ℕ) - 1) + 2 * (j₂ : ℕ) = ((j₂ : ℕ) + 1) * (j₂ : ℕ) := by
        cases h : (j₂ : ℕ) with
        | zero => omega
        | succ m => rw [Nat.succ_sub_one]; ring
      omega
  have hi_eq : (i₁ : ℕ) = (i₂ : ℕ) := by rw [hj_eq] at heq; omega
  exact ⟨Fin.ext hi_eq, Fin.ext hj_eq⟩

private noncomputable def cliqueVec {n : ℕ} (K : Finset (Fin n)) : Fin (n * (n - 1) / 2) → Bool :=
  fun idx =>
    open Classical in
    decide (∃ i j : Fin n, (i : ℕ) < (j : ℕ) ∧ i ∈ K ∧ j ∈ K ∧ edgeIdx i j = idx.val)

private lemma cliqueVec_getD {n : ℕ} (K : Finset (Fin n)) (i j : Fin n) (hij : (i : ℕ) < (j : ℕ)) :
    (List.ofFn (cliqueVec K)).getD (edgeIdx i j) false = true ↔ (i ∈ K ∧ j ∈ K) := by
  classical
  have hlt : edgeIdx i j < n * (n - 1) / 2 := pair_lt_tri i j hij
  rw [show (List.ofFn (cliqueVec K)).getD (edgeIdx i j) false = cliqueVec K ⟨edgeIdx i j, hlt⟩ by
    simp [List.getD_eq_getElem?_getD, hlt]]
  simp only [cliqueVec, decide_eq_true_eq]
  constructor
  · rintro ⟨i', j', hlt', hi', hj', heq⟩
    rcases tri_inj i' j' i j hlt' hij heq with ⟨rfl, rfl⟩
    exact ⟨hi', hj'⟩
  · rintro ⟨hi, hj⟩
    exact ⟨i, j, hij, hi, hj, rfl⟩

private noncomputable def colorVec {n c : ℕ} (f : Fin n → Fin c) : Fin (n * (n - 1) / 2) → Bool :=
  fun idx =>
    open Classical in
    decide (∃ i j : Fin n, (i : ℕ) < (j : ℕ) ∧ f i ≠ f j ∧ edgeIdx i j = idx.val)

private lemma colorVec_getD {n c : ℕ} (f : Fin n → Fin c) (i j : Fin n) (hij : (i : ℕ) < (j : ℕ)) :
    (List.ofFn (colorVec f)).getD (edgeIdx i j) false = true ↔ f i ≠ f j := by
  classical
  have hlt : edgeIdx i j < n * (n - 1) / 2 := pair_lt_tri i j hij
  rw [show (List.ofFn (colorVec f)).getD (edgeIdx i j) false = colorVec f ⟨edgeIdx i j, hlt⟩ by
    simp [List.getD_eq_getElem?_getD, hlt]]
  simp only [colorVec, decide_eq_true_eq]
  constructor
  · rintro ⟨i', j', hlt', hne, heq⟩
    rcases tri_inj i' j' i j hlt' hij heq with ⟨rfl, rfl⟩
    exact hne
  · intro hne
    exact ⟨i, j, hij, hne, rfl⟩

-- Section 4: Positive clique counting and negative coloring error bounds

private lemma card_cliques_containing_le {n k l : ℕ} (hlk : l + 1 ≤ k) (hkn : k ≤ n)
    (U : Finset (Fin n)) (hU : l + 1 ≤ U.card) :
    ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (fun K => U ⊆ K)).card ≤
      (n - (l + 1)).choose (k - (l + 1)) := by
  classical
  by_cases hUk : k < U.card
  · have hemp : ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (fun K => U ⊆ K)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro K hK
      have hKcard : K.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hK).1).2
      have hsub : U ⊆ K := (Finset.mem_filter.mp hK).2
      have := Finset.card_le_card hsub
      omega
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  · have hUle : U.card ≤ k := by omega
    have hbij : ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (fun K => U ⊆ K)).card =
        (Finset.powersetCard (k - U.card) ((Finset.univ : Finset (Fin n)) \ U)).card := by
      refine Finset.card_bij (fun K _ => K \ U) ?_ ?_ ?_
      · intro K hK
        rcases Finset.mem_filter.mp hK with ⟨hKp, hUK⟩
        have hKcard : K.card = k := (Finset.mem_powersetCard.mp hKp).2
        refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ K) Finset.Subset.rfl, ?_⟩
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUK, hKcard]
      · intro K₁ hK₁ K₂ hK₂ heq
        have h1 : U ⊆ K₁ := (Finset.mem_filter.mp hK₁).2
        have h2 : U ⊆ K₂ := (Finset.mem_filter.mp hK₂).2
        rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
      · intro T hT
        rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
        have hdisj : Disjoint T U := by
          rw [Finset.disjoint_left]
          intro x hxT hxU
          exact (Finset.mem_sdiff.mp (hTsub hxT)).2 hxU
        refine ⟨T ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
          Finset.subset_union_right⟩, ?_⟩
        · rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega
        · ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hx | hx, hnot⟩
            · exact hx
            · exact absurd hx hnot
          · intro hx
            exact ⟨Or.inl hx, fun hxU => Finset.disjoint_left.mp hdisj hx hxU⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ U),
      Finset.card_univ, Fintype.card_fin]
    exact choose_sub_antitone hU hUle hkn

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2; exact h2 h1
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private abbrev IsProperOn {n c : ℕ} (f : Fin n → Fin c) (A : Finset (Fin n)) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → f i ≠ f j

private lemma card_pair_collision {n c : ℕ} (hc : 0 < c)
    (P : Finset (Fin n)) (u : Fin n) (hu : u ∈ P)
    (target : (↥(P.erase u) → Fin c) → Fin c) :
    (Finset.univ.filter (fun h : ↥P → Fin c =>
      h ⟨u, hu⟩ = target (fun x => h ⟨x.1, Finset.mem_of_mem_erase x.2⟩))).card =
      c ^ (P.card - 1) := by
  classical
  have hbij : (Finset.univ.filter (fun h : ↥P → Fin c =>
      h ⟨u, hu⟩ = target (fun x => h ⟨x.1, Finset.mem_of_mem_erase x.2⟩))).card =
      (Finset.univ : Finset (↥(P.erase u) → Fin c)).card := by
    refine Finset.card_bij
      (fun h _ => fun x : ↥(P.erase u) => h ⟨x.1, Finset.mem_of_mem_erase x.2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro h₁ hh₁ h₂ hh₂ heq
      have h1 := (Finset.mem_filter.mp hh₁).2
      have h2 := (Finset.mem_filter.mp hh₂).2
      funext ⟨x, hxP⟩
      by_cases hxu : x = u
      · subst hxu; rw [h1, h2, heq]
      · exact congrFun heq ⟨x, Finset.mem_erase.mpr ⟨hxu, hxP⟩⟩
    · intro g _
      let h : ↥P → Fin c := fun x =>
        if hxu : x.1 = u then target g else g ⟨x.1, Finset.mem_erase.mpr ⟨hxu, x.2⟩⟩
      refine ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hsub : (fun x : ↥(P.erase u) => h ⟨x.1, Finset.mem_of_mem_erase x.2⟩) = g := by
          funext ⟨x, hx⟩
          have hne : x ≠ u := (Finset.mem_erase.mp hx).1
          simp [h, hne]
        rw [hsub]
        simp [h]
      · funext ⟨x, hx⟩
        have hne : x ≠ u := (Finset.mem_erase.mp hx).1
        simp [h, hne]
  rw [hbij, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe, Fintype.card_fin, Finset.card_erase_of_mem hu]

private lemma card_bad_petal_le {n c l : ℕ} (hlc : l * (l - 1) ≤ c) (hc : 0 < c)
    (Y P : Finset (Fin n)) (hdisj : Disjoint Y P) (hcard : (Y ∪ P).card ≤ l)
    (g : ↥Y → Fin c) (hg : ∀ x y : ↥Y, x ≠ y → g x ≠ g y) :
    2 * (Finset.univ.filter (fun h : ↥P → Fin c =>
      ¬ ∀ u ∈ Y ∪ P, ∀ v ∈ Y ∪ P, u ≠ v →
          (if hu : u ∈ Y then g ⟨u, hu⟩ else if hp : u ∈ P then h ⟨u, hp⟩ else ⟨0, hc⟩) ≠
          (if hv : v ∈ Y then g ⟨v, hv⟩ else if hp : v ∈ P then h ⟨v, hp⟩ else ⟨0, hc⟩))).card ≤
      c ^ P.card := by
  classical
  let A := Y ∪ P
  let comb (h : ↥P → Fin c) (u : Fin n) : Fin c :=
    if hu : u ∈ Y then g ⟨u, hu⟩ else if hp : u ∈ P then h ⟨u, hp⟩ else ⟨0, hc⟩
  let Pairs : Finset (Fin n × Fin n) :=
    (A ×ˢ A).filter (fun uv => (uv.1 : ℕ) < (uv.2 : ℕ) ∧ (uv.1 ∈ P ∨ uv.2 ∈ P))
  have hBad_sub : Finset.univ.filter (fun h : ↥P → Fin c =>
      ¬ ∀ u ∈ A, ∀ v ∈ A, u ≠ v → comb h u ≠ comb h v) ⊆
      Pairs.biUnion (fun uv => Finset.univ.filter (fun h : ↥P → Fin c => comb h uv.1 = comb h uv.2)) := by
    intro h hh
    have hnot := (Finset.mem_filter.mp hh).2
    push Not at hnot
    rcases hnot with ⟨u, huA, v, hvA, huv, heq⟩
    have hnotBothY : u ∈ P ∨ v ∈ P := by
      by_contra hnb
      push Not at hnb
      have huY : u ∈ Y := (Finset.mem_union.mp huA).resolve_right hnb.1
      have hvY : v ∈ Y := (Finset.mem_union.mp hvA).resolve_right hnb.2
      have heq' : g ⟨u, huY⟩ = g ⟨v, hvY⟩ := by simpa [comb, huY, hvY] using heq
      exact hg ⟨u, huY⟩ ⟨v, hvY⟩ (fun h => huv (congrArg Subtype.val h)) heq'
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hgt
    · exact Finset.mem_biUnion.mpr ⟨(u, v),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huA, hvA⟩, hlt, hnotBothY⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(v, u),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvA, huA⟩, hgt, hnotBothY.symm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩⟩
  have hPair_card : ∀ uv ∈ Pairs,
      (Finset.univ.filter (fun h : ↥P → Fin c => comb h uv.1 = comb h uv.2)).card = c ^ (P.card - 1) := by
    intro ⟨u, v⟩ huv
    rcases Finset.mem_filter.mp huv with ⟨huvA, hlt, hor⟩
    have huv_ne : u ≠ v := fun h => by subst h; exact lt_irrefl _ hlt
    rcases hor with huP | hvP
    · have hu_notY : u ∉ Y := Finset.disjoint_right.mp hdisj huP
      let targ : (↥(P.erase u) → Fin c) → Fin c := fun g' =>
        if hvY : v ∈ Y then g ⟨v, hvY⟩
        else if hvP : v ∈ P then g' ⟨v, Finset.mem_erase.mpr ⟨huv_ne.symm, hvP⟩⟩
        else ⟨0, hc⟩
      have hfeq : Finset.univ.filter (fun h : ↥P → Fin c => comb h u = comb h v) =
          Finset.univ.filter (fun h : ↥P → Fin c =>
            h ⟨u, huP⟩ = targ (fun x => h ⟨x.1, Finset.mem_of_mem_erase x.2⟩)) := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, comb, hu_notY, ↓reduceDIte, huP, targ]
      rw [hfeq]
      exact card_pair_collision hc P u huP targ
    · have hv_notY : v ∉ Y := Finset.disjoint_right.mp hdisj hvP
      let targ : (↥(P.erase v) → Fin c) → Fin c := fun g' =>
        if huY : u ∈ Y then g ⟨u, huY⟩
        else if huP : u ∈ P then g' ⟨u, Finset.mem_erase.mpr ⟨huv_ne, huP⟩⟩
        else ⟨0, hc⟩
      have hfeq : Finset.univ.filter (fun h : ↥P → Fin c => comb h u = comb h v) =
          Finset.univ.filter (fun h : ↥P → Fin c =>
            h ⟨v, hvP⟩ = targ (fun x => h ⟨x.1, Finset.mem_of_mem_erase x.2⟩)) := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, comb, hv_notY, ↓reduceDIte, hvP, targ]
        by_cases huY : u ∈ Y
        · simp only [huY, ↓reduceDIte]; exact eq_comm
        · by_cases huP : u ∈ P <;> (simp only [huY, huP, ↓reduceDIte]; exact eq_comm)
      rw [hfeq]
      exact card_pair_collision hc P v hvP targ
  have h2Pairs : 2 * Pairs.card ≤ c := by
    let LtPairs : Finset (Fin n × Fin n) := (A ×ˢ A).filter (fun uv => (uv.1 : ℕ) < (uv.2 : ℕ))
    let GtPairs : Finset (Fin n × Fin n) := (A ×ˢ A).filter (fun uv => (uv.2 : ℕ) < (uv.1 : ℕ))
    have hdisj_lg : Disjoint LtPairs GtPairs := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
    have hswap : GtPairs.card = LtPairs.card := by
      refine Finset.card_bij (fun uv _ => (uv.2, uv.1)) ?_ ?_ ?_
      · intro ⟨u, v⟩ h
        rcases Finset.mem_filter.mp h with ⟨hA, hlt⟩
        rcases Finset.mem_product.mp hA with ⟨hu, hv⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hu⟩, hlt⟩
      · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
      · intro ⟨u, v⟩ h
        rcases Finset.mem_filter.mp h with ⟨hA, hlt⟩
        rcases Finset.mem_product.mp hA with ⟨hu, hv⟩
        exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hu⟩, hlt⟩, rfl⟩
    have hoff : (LtPairs ∪ GtPairs) ⊆ (A ×ˢ A).filter (fun uv => uv.1 ≠ uv.2) := by
      intro uv huv
      rcases Finset.mem_union.mp huv with h | h
      · rcases Finset.mem_filter.mp h with ⟨hA, hlt⟩
        exact Finset.mem_filter.mpr ⟨hA, fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt⟩
      · rcases Finset.mem_filter.mp h with ⟨hA, hlt⟩
        exact Finset.mem_filter.mpr ⟨hA, fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt⟩
    have hoff_card : ((A ×ˢ A).filter (fun uv => uv.1 ≠ uv.2)).card = A.card * (A.card - 1) := by
      have hdiag : ((A ×ˢ A).filter (fun uv => uv.1 = uv.2)).card = A.card := by
        refine Finset.card_bij (fun uv _ => uv.1) ?_ ?_ ?_
        · intro uv h; exact (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
        · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
          have e1 := (Finset.mem_filter.mp h₁).2
          have e2 := (Finset.mem_filter.mp h₂).2
          dsimp only at heq e1 e2; subst heq; subst e1; subst e2; rfl
        · intro u hu
          exact ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hu⟩, rfl⟩, rfl⟩
      have hpart := card_filter_add_not (A ×ˢ A) (fun uv => uv.1 = uv.2)
      change ((A ×ˢ A).filter (fun uv => uv.1 = uv.2)).card +
        ((A ×ˢ A).filter (fun uv => uv.1 ≠ uv.2)).card = (A ×ˢ A).card at hpart
      rw [hdiag, Finset.card_product] at hpart
      have hsub : A.card * A.card - A.card = A.card * (A.card - 1) := by
        cases hAc : A.card with
        | zero => simp
        | succ m => rw [Nat.succ_sub_one]; ring_nf; omega
      omega
    have hPsub : Pairs ⊆ LtPairs := fun uv h =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩
    have h2lt : 2 * Pairs.card ≤ A.card * (A.card - 1) := by
      calc
        2 * Pairs.card ≤ 2 * LtPairs.card := Nat.mul_le_mul_left 2 (Finset.card_le_card hPsub)
        _ = LtPairs.card + GtPairs.card := by rw [hswap]; omega
        _ = (LtPairs ∪ GtPairs).card := (Finset.card_union_of_disjoint hdisj_lg).symm
        _ ≤ ((A ×ˢ A).filter (fun uv => uv.1 ≠ uv.2)).card := Finset.card_le_card hoff
        _ = A.card * (A.card - 1) := hoff_card
    have hcard' : A.card ≤ l := hcard
    have hmono : A.card * (A.card - 1) ≤ l * (l - 1) :=
      Nat.mul_le_mul hcard' (by omega)
    omega
  by_cases hP0 : P.card = 0
  · have hPemp : P = ∅ := Finset.card_eq_zero.mp hP0
    have hPairs0 : Pairs = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro uv h
      rcases (Finset.mem_filter.mp h).2.2 with h1 | h2
      · rw [hPemp] at h1; exact Finset.notMem_empty _ h1
      · rw [hPemp] at h2; exact Finset.notMem_empty _ h2
    have hBad0 : (Finset.univ.filter (fun h : ↥P → Fin c =>
        ¬ ∀ u ∈ A, ∀ v ∈ A, u ≠ v → comb h u ≠ comb h v)).card = 0 := by
      have h1 := Finset.card_le_card hBad_sub
      rw [hPairs0, Finset.biUnion_empty, Finset.card_empty] at h1
      omega
    rw [hBad0]; omega
  · have hPpos : 1 ≤ P.card := by omega
    have hpow : c * c ^ (P.card - 1) = c ^ P.card := by
      rw [← pow_succ', Nat.sub_add_cancel hPpos]
    have hmul : c * (2 * (Finset.univ.filter (fun h : ↥P → Fin c =>
        ¬ ∀ u ∈ A, ∀ v ∈ A, u ≠ v → comb h u ≠ comb h v)).card) ≤ c * c ^ P.card := by
      calc
        c * (2 * (Finset.univ.filter (fun h : ↥P → Fin c =>
            ¬ ∀ u ∈ A, ∀ v ∈ A, u ≠ v → comb h u ≠ comb h v)).card)
            ≤ c * (2 * (Pairs.biUnion (fun uv =>
                Finset.univ.filter (fun h : ↥P → Fin c => comb h uv.1 = comb h uv.2))).card) :=
              Nat.mul_le_mul_left c (Nat.mul_le_mul_left 2 (Finset.card_le_card hBad_sub))
        _ ≤ c * (2 * ∑ uv ∈ Pairs,
              (Finset.univ.filter (fun h : ↥P → Fin c => comb h uv.1 = comb h uv.2)).card) :=
              Nat.mul_le_mul_left c (Nat.mul_le_mul_left 2 Finset.card_biUnion_le)
        _ = c * (2 * ∑ _uv ∈ Pairs, c ^ (P.card - 1)) := by
              rw [Finset.sum_congr rfl hPair_card]
        _ = (2 * Pairs.card) * (c * c ^ (P.card - 1)) := by simp; ring
        _ = (2 * Pairs.card) * c ^ P.card := by rw [hpow]
        _ ≤ c * c ^ P.card := Nat.mul_le_mul_right _ h2Pairs
    exact Nat.le_of_mul_le_mul_left hmul hc

private lemma card_proper_ge_half {n c l : ℕ} (hlc : l * (l - 1) ≤ c) (hc : 0 < c)
    (A : Finset (Fin n)) (hA : A.card ≤ l) :
    c ^ n ≤ 2 * (Finset.univ.filter (fun f : Fin n → Fin c => IsProperOn f A)).card := by
  classical
  have hbad_A : 2 * (Finset.univ.filter (fun h : ↥A → Fin c =>
      ¬ ∀ u ∈ A, ∀ v ∈ A, u ≠ v →
        (if hp : u ∈ A then h ⟨u, hp⟩ else ⟨0, hc⟩) ≠
        (if hp : v ∈ A then h ⟨v, hp⟩ else ⟨0, hc⟩))).card ≤ c ^ A.card := by
    have h := card_bad_petal_le hlc hc ∅ A (Finset.disjoint_empty_left A) (by simpa using hA)
      (fun x => nomatch x.2) (fun x => nomatch x.2)
    simpa using h
  -- Split Fin n into A and Aᶜ
  let BadA : Finset (↥A → Fin c) := Finset.univ.filter (fun h : ↥A → Fin c =>
    ¬ ∀ u : ↥A, ∀ v : ↥A, u ≠ v → h u ≠ h v)
  have hBadA_le : 2 * BadA.card ≤ c ^ A.card := by
    have heq : BadA = Finset.univ.filter (fun h : ↥A → Fin c =>
        ¬ ∀ u ∈ A, ∀ v ∈ A, u ≠ v →
          (if hp : u ∈ A then h ⟨u, hp⟩ else ⟨0, hc⟩) ≠
          (if hp : v ∈ A then h ⟨v, hp⟩ else ⟨0, hc⟩)) := by
      ext h
      simp only [BadA, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro hn hall <;> apply hn
      · intro ⟨u, hu⟩ ⟨v, hv⟩ huv
        have h1 := hall u hu v hv (fun h => huv (Subtype.ext h))
        simpa [hu, hv] using h1
      · intro u hu v hv huv
        simp only [hu, hv, ↓reduceDIte]
        exact hall ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h))
    rw [heq]; exact hbad_A
  have hBad_all : (Finset.univ.filter (fun f : Fin n → Fin c => ¬ IsProperOn f A)).card =
      BadA.card * (Finset.univ : Finset (↥(Aᶜ : Finset (Fin n)) → Fin c)).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij
      (fun f _ => ((fun x : ↥A => f x.1), (fun x : ↥(Aᶜ : Finset (Fin n)) => f x.1))) ?_ ?_ ?_
    · intro f hf
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      intro hall
      apply (Finset.mem_filter.mp hf).2
      intro i hi j hj hij
      exact hall ⟨i, hi⟩ ⟨j, hj⟩ (fun h => hij (congrArg Subtype.val h))
    · intro f₁ _ f₂ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      funext x
      by_cases hx : x ∈ A
      · exact congrFun h1 ⟨x, hx⟩
      · exact congrFun h2 ⟨x, Finset.mem_compl.mpr hx⟩
    · intro ⟨h1, h2⟩ hh
      let f : Fin n → Fin c := fun x =>
        if hx : x ∈ A then h1 ⟨x, hx⟩ else h2 ⟨x, Finset.mem_compl.mpr hx⟩
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro hprop
        apply (Finset.mem_filter.mp (Finset.mem_product.mp hh).1).2
        intro ⟨u, hu⟩ ⟨v, hv⟩ huv
        have hne := hprop u hu v hv (fun h => huv (Subtype.ext h))
        simpa [f, hu, hv] using hne
      · refine Prod.ext ?_ ?_
        · funext ⟨x, hx⟩; simp [f, hx]
        · funext ⟨x, hx⟩; have hnx : x ∉ A := Finset.mem_compl.mp hx; simp [f, hnx]
  have hAc_card : (Finset.univ : Finset (↥(Aᶜ : Finset (Fin n)) → Fin c)).card = c ^ (n - A.card) := by
    rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe, Fintype.card_fin, Finset.card_compl, Fintype.card_fin]
  have hBad_le : 2 * (Finset.univ.filter (fun f : Fin n → Fin c => ¬ IsProperOn f A)).card ≤ c ^ n := by
    rw [hBad_all, hAc_card]
    have hAle : A.card ≤ n := by
      calc A.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ A
        _ = n := by simp
    calc
      2 * (BadA.card * c ^ (n - A.card))
          = (2 * BadA.card) * c ^ (n - A.card) := by ring
      _ ≤ c ^ A.card * c ^ (n - A.card) := Nat.mul_le_mul_right _ hBadA_le
      _ = c ^ n := by rw [← pow_add, Nat.add_sub_of_le hAle]
  have hpart := card_filter_add_not (Finset.univ : Finset (Fin n → Fin c)) (fun f => IsProperOn f A)
  have htot : (Finset.univ : Finset (Fin n → Fin c)).card = c ^ n := by
    rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
  omega

private lemma sunflower_petals_prod_bound {n c l : ℕ} (hlc : l * (l - 1) ≤ c) (hc : 0 < c)
    (Y : Finset (Fin n)) (g : ↥Y → Fin c) (hg : ∀ x y : ↥Y, x ≠ y → g x ≠ g y) :
    ∀ 𝒯 : Finset (Finset (Fin n)),
      (∀ P ∈ 𝒯, Disjoint Y P ∧ (Y ∪ P).card ≤ l) →
      (∀ P ∈ 𝒯, ∀ Q ∈ 𝒯, P ≠ Q → Disjoint P Q) →
      2 ^ 𝒯.card * (Finset.univ.filter (fun h : ↥(𝒯.biUnion id) → Fin c =>
        ∀ P ∈ 𝒯, ¬ ∀ u ∈ Y ∪ P, ∀ v ∈ Y ∪ P, u ≠ v →
          (if hu : u ∈ Y then g ⟨u, hu⟩
           else if hp : u ∈ 𝒯.biUnion id then h ⟨u, hp⟩ else ⟨0, hc⟩) ≠
          (if hv : v ∈ Y then g ⟨v, hv⟩
           else if hp : v ∈ 𝒯.biUnion id then h ⟨v, hp⟩ else ⟨0, hc⟩))).card ≤
        c ^ (𝒯.biUnion id).card := by
  classical
  intro 𝒯
  induction 𝒯 using Finset.induction_on with
  | empty =>
    intro _ _
    have huniv : (Finset.univ : Finset (↥((∅ : Finset (Finset (Fin n))).biUnion id) → Fin c)).card =
        c ^ ((∅ : Finset (Finset (Fin n))).biUnion id).card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    rw [Finset.card_empty, pow_zero, one_mul]
    exact le_trans (Finset.card_filter_le _ _) huniv.le
  | @insert P 𝒯' hPnot ih =>
    intro hY hpair
    have hY' : ∀ Q ∈ 𝒯', Disjoint Y Q ∧ (Y ∪ Q).card ≤ l := fun Q hQ =>
      hY Q (Finset.mem_insert_of_mem hQ)
    have hpair' : ∀ Q₁ ∈ 𝒯', ∀ Q₂ ∈ 𝒯', Q₁ ≠ Q₂ → Disjoint Q₁ Q₂ := fun Q₁ h1 Q₂ h2 hne =>
      hpair Q₁ (Finset.mem_insert_of_mem h1) Q₂ (Finset.mem_insert_of_mem h2) hne
    have hIH := ih hY' hpair'
    let U' : Finset (Fin n) := 𝒯'.biUnion id
    have hPU' : Disjoint P U' := by
      rw [Finset.disjoint_biUnion_right]
      intro Q hQ
      exact hpair P (Finset.mem_insert_self P 𝒯') Q (Finset.mem_insert_of_mem hQ)
        (fun h => hPnot (h ▸ hQ))
    have hUeq : (insert P 𝒯').biUnion id = P ∪ U' := by
      ext x; simp [U']
    have hUcard : ((insert P 𝒯').biUnion id).card = P.card + U'.card := by
      rw [hUeq, Finset.card_union_of_disjoint hPU']
    let BadP : Finset (↥P → Fin c) := Finset.univ.filter (fun h : ↥P → Fin c =>
      ¬ ∀ u ∈ Y ∪ P, ∀ v ∈ Y ∪ P, u ≠ v →
        (if hu : u ∈ Y then g ⟨u, hu⟩ else if hp : u ∈ P then h ⟨u, hp⟩ else ⟨0, hc⟩) ≠
        (if hv : v ∈ Y then g ⟨v, hv⟩ else if hp : v ∈ P then h ⟨v, hp⟩ else ⟨0, hc⟩))
    let BadU' : Finset (↥U' → Fin c) := Finset.univ.filter (fun h : ↥U' → Fin c =>
      ∀ Q ∈ 𝒯', ¬ ∀ u ∈ Y ∪ Q, ∀ v ∈ Y ∪ Q, u ≠ v →
        (if hu : u ∈ Y then g ⟨u, hu⟩ else if hp : u ∈ U' then h ⟨u, hp⟩ else ⟨0, hc⟩) ≠
        (if hv : v ∈ Y then g ⟨v, hv⟩ else if hp : v ∈ U' then h ⟨v, hp⟩ else ⟨0, hc⟩))
    have hBadP_le : 2 * BadP.card ≤ c ^ P.card :=
      card_bad_petal_le hlc hc Y P (hY P (Finset.mem_insert_self P 𝒯')).1
        (hY P (Finset.mem_insert_self P 𝒯')).2 g hg
    have hbij : (Finset.univ.filter (fun h : ↥((insert P 𝒯').biUnion id) → Fin c =>
        ∀ Q ∈ insert P 𝒯', ¬ ∀ u ∈ Y ∪ Q, ∀ v ∈ Y ∪ Q, u ≠ v →
          (if hu : u ∈ Y then g ⟨u, hu⟩
           else if hp : u ∈ (insert P 𝒯').biUnion id then h ⟨u, hp⟩ else ⟨0, hc⟩) ≠
          (if hv : v ∈ Y then g ⟨v, hv⟩
           else if hp : v ∈ (insert P 𝒯').biUnion id then h ⟨v, hp⟩ else ⟨0, hc⟩))).card =
        (BadP ×ˢ BadU').card := by
      have hPsub : P ⊆ (insert P 𝒯').biUnion id := fun x hx => by
        rw [hUeq]; exact Finset.mem_union_left _ hx
      have hU'sub : U' ⊆ (insert P 𝒯').biUnion id := fun x hx => by
        rw [hUeq]; exact Finset.mem_union_right _ hx
      refine Finset.card_bij
        (fun h _ => ((fun x : ↥P => h ⟨x.1, hPsub x.2⟩), (fun x : ↥U' => h ⟨x.1, hU'sub x.2⟩)))
        ?_ ?_ ?_
      · intro h hh
        have hall := (Finset.mem_filter.mp hh).2
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        · intro hok
          apply hall P (Finset.mem_insert_self P 𝒯')
          intro u hu v hv huv
          have h1 := hok u hu v hv huv
          by_cases huY : u ∈ Y <;> by_cases hvY : v ∈ Y
          · simpa [huY, hvY] using h1
          · have hvP : v ∈ P := (Finset.mem_union.mp hv).resolve_left hvY
            simpa [huY, hvY, hvP, hPsub hvP] using h1
          · have huP : u ∈ P := (Finset.mem_union.mp hu).resolve_left huY
            simpa [huY, hvY, huP, hPsub huP] using h1
          · have huP : u ∈ P := (Finset.mem_union.mp hu).resolve_left huY
            have hvP : v ∈ P := (Finset.mem_union.mp hv).resolve_left hvY
            simpa [huY, hvY, huP, hvP, hPsub huP, hPsub hvP] using h1
        · intro Q hQ hok
          apply hall Q (Finset.mem_insert_of_mem hQ)
          intro u hu v hv huv
          have h1 := hok u hu v hv huv
          have hQU' : Q ⊆ U' := fun x hx => Finset.mem_biUnion.mpr ⟨Q, hQ, hx⟩
          by_cases huY : u ∈ Y <;> by_cases hvY : v ∈ Y
          · simp only [huY, hvY, ↓reduceDIte] at h1 ⊢; exact h1
          · have hvU' : v ∈ U' := hQU' ((Finset.mem_union.mp hv).resolve_left hvY)
            have hvmem : v ∈ (insert P 𝒯').biUnion id := hU'sub hvU'
            simp only [huY, hvY, hvU', hvmem, ↓reduceDIte] at h1 ⊢; exact h1
          · have huU' : u ∈ U' := hQU' ((Finset.mem_union.mp hu).resolve_left huY)
            have humem : u ∈ (insert P 𝒯').biUnion id := hU'sub huU'
            simp only [huY, hvY, huU', humem, ↓reduceDIte] at h1 ⊢; exact h1
          · have huU' : u ∈ U' := hQU' ((Finset.mem_union.mp hu).resolve_left huY)
            have hvU' : v ∈ U' := hQU' ((Finset.mem_union.mp hv).resolve_left hvY)
            have humem : u ∈ (insert P 𝒯').biUnion id := hU'sub huU'
            have hvmem : v ∈ (insert P 𝒯').biUnion id := hU'sub hvU'
            simp only [huY, hvY, huU', hvU', humem, hvmem, ↓reduceDIte] at h1 ⊢; exact h1
      · intro h₁ _ h₂ _ heq
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        funext ⟨x, hx⟩
        have hx' : x ∈ P ∪ U' := hUeq ▸ hx
        rcases Finset.mem_union.mp hx' with hxP | hxU'
        · exact congrFun h1 ⟨x, hxP⟩
        · exact congrFun h2 ⟨x, hxU'⟩
      · intro ⟨h1, h2⟩ hh
        rcases Finset.mem_product.mp hh with ⟨hh1, hh2⟩
        let h : ↥((insert P 𝒯').biUnion id) → Fin c := fun x =>
          if hxP : x.1 ∈ P then h1 ⟨x.1, hxP⟩
          else h2 ⟨x.1, (Finset.mem_union.mp (hUeq ▸ x.2)).resolve_left hxP⟩
        refine ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro Q hQ hok
          rcases Finset.mem_insert.mp hQ with hQeq | hQ'
          · subst hQeq
            apply (Finset.mem_filter.mp hh1).2
            intro u hu v hv huv
            have h1' := hok u hu v hv huv
            by_cases huY : u ∈ Y <;> by_cases hvY : v ∈ Y
            · simp only [huY, hvY, ↓reduceDIte] at h1' ⊢; exact h1'
            · have hvP : v ∈ Q := (Finset.mem_union.mp hv).resolve_left hvY
              have hvmem : v ∈ (insert Q 𝒯').biUnion id := hPsub hvP
              simp only [h, huY, hvY, hvP, hvmem, ↓reduceDIte] at h1' ⊢; exact h1'
            · have huP : u ∈ Q := (Finset.mem_union.mp hu).resolve_left huY
              have humem : u ∈ (insert Q 𝒯').biUnion id := hPsub huP
              simp only [h, huY, hvY, huP, humem, ↓reduceDIte] at h1' ⊢; exact h1'
            · have huP : u ∈ Q := (Finset.mem_union.mp hu).resolve_left huY
              have hvP : v ∈ Q := (Finset.mem_union.mp hv).resolve_left hvY
              have humem : u ∈ (insert Q 𝒯').biUnion id := hPsub huP
              have hvmem : v ∈ (insert Q 𝒯').biUnion id := hPsub hvP
              simp only [h, huY, hvY, huP, hvP, humem, hvmem, ↓reduceDIte] at h1' ⊢; exact h1'
          · apply (Finset.mem_filter.mp hh2).2 Q hQ'
            intro u hu v hv huv
            have h1' := hok u hu v hv huv
            have hQU' : Q ⊆ U' := fun x hx => Finset.mem_biUnion.mpr ⟨Q, hQ', hx⟩
            by_cases huY : u ∈ Y <;> by_cases hvY : v ∈ Y
            · simp only [huY, hvY, ↓reduceDIte] at h1' ⊢; exact h1'
            · have hvU' : v ∈ U' := hQU' ((Finset.mem_union.mp hv).resolve_left hvY)
              have hvnotP : v ∉ P := Finset.disjoint_right.mp hPU' hvU'
              have hvmem : v ∈ (insert P 𝒯').biUnion id := hU'sub hvU'
              simp only [h, huY, hvY, hvU', hvnotP, hvmem, ↓reduceDIte] at h1' ⊢; exact h1'
            · have huU' : u ∈ U' := hQU' ((Finset.mem_union.mp hu).resolve_left huY)
              have hunotP : u ∉ P := Finset.disjoint_right.mp hPU' huU'
              have humem : u ∈ (insert P 𝒯').biUnion id := hU'sub huU'
              simp only [h, huY, hvY, huU', hunotP, humem, ↓reduceDIte] at h1' ⊢; exact h1'
            · have huU' : u ∈ U' := hQU' ((Finset.mem_union.mp hu).resolve_left huY)
              have hvU' : v ∈ U' := hQU' ((Finset.mem_union.mp hv).resolve_left hvY)
              have hunotP : u ∉ P := Finset.disjoint_right.mp hPU' huU'
              have hvnotP : v ∉ P := Finset.disjoint_right.mp hPU' hvU'
              have humem : u ∈ (insert P 𝒯').biUnion id := hU'sub huU'
              have hvmem : v ∈ (insert P 𝒯').biUnion id := hU'sub hvU'
              simp only [h, huY, hvY, huU', hvU', hunotP, hvnotP, humem, hvmem, ↓reduceDIte] at h1' ⊢; exact h1'
        · refine Prod.ext ?_ ?_
          · funext ⟨x, hxP⟩; simp [h, hxP]
          · funext ⟨x, hxU'⟩
            have hxnotP : x ∉ P := Finset.disjoint_right.mp hPU' hxU'
            simp [h, hxnotP]
    rw [hbij, Finset.card_product, Finset.card_insert_of_notMem hPnot, pow_succ', hUcard, pow_add]
    calc
      2 * 2 ^ 𝒯'.card * (BadP.card * BadU'.card)
          = (2 * BadP.card) * (2 ^ 𝒯'.card * BadU'.card) := by ring
      _ ≤ c ^ P.card * c ^ U'.card := Nat.mul_le_mul hBadP_le hIH

private lemma sunflower_pluck_neg_err {n c l p : ℕ} (hlc : l * (l - 1) ≤ c) (hc : 0 < c)
    (𝒮 : Finset (Finset (Fin n))) (Y : Finset (Fin n))
    [DecidablePred (fun f : Fin n → Fin c => IsProperOn f Y ∧ ∀ A ∈ 𝒮, ¬ IsProperOn f A)]
    (hcard : 𝒮.card = p) (hsf : IsSunflower 𝒮 Y)
    (hsz : ∀ A ∈ 𝒮, A.card ≤ l) (hsub : ∀ A ∈ 𝒮, Y ⊂ A) :
    2 ^ p * (Finset.univ.filter (fun f : Fin n → Fin c =>
      IsProperOn f Y ∧ ∀ A ∈ 𝒮, ¬ IsProperOn f A)).card ≤ c ^ n := by
  classical
  let 𝒯 : Finset (Finset (Fin n)) := 𝒮.image (fun A => A \ Y)
  have hinj_sdiff : Set.InjOn (fun A : Finset (Fin n) => A \ Y) (↑𝒮 : Set (Finset (Fin n))) := by
    intro A hA B hB heq
    dsimp only at heq
    have hYA : Y ⊆ A := (hsub A (Finset.mem_coe.mp hA)).subset
    have hYB : Y ⊆ B := (hsub B (Finset.mem_coe.mp hB)).subset
    rw [← Finset.sdiff_union_of_subset hYA, ← Finset.sdiff_union_of_subset hYB, heq]
  have h𝒯card : 𝒯.card = p := by rw [Finset.card_image_of_injOn hinj_sdiff, hcard]
  have h𝒯_Y : ∀ P ∈ 𝒯, Disjoint Y P ∧ (Y ∪ P).card ≤ l := by
    intro P hP
    rcases Finset.mem_image.mp hP with ⟨A, hA, rfl⟩
    refine ⟨Finset.disjoint_sdiff, ?_⟩
    rw [Finset.union_sdiff_of_subset (hsub A hA).subset]
    exact hsz A hA
  have h𝒯_pair : ∀ P ∈ 𝒯, ∀ Q ∈ 𝒯, P ≠ Q → Disjoint P Q := by
    intro P hP Q hQ hPQ
    rcases Finset.mem_image.mp hP with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp hQ with ⟨B, hB, rfl⟩
    have hAB : A ≠ B := fun h => hPQ (h ▸ rfl)
    rw [Finset.disjoint_left]
    intro x hxA hxB
    have h1 := Finset.mem_sdiff.mp hxA
    have h2 := Finset.mem_sdiff.mp hxB
    have hxY : x ∈ Y := hsf A hA B hB hAB ▸ Finset.mem_inter.mpr ⟨h1.1, h2.1⟩
    exact h1.2 hxY
  let U : Finset (Fin n) := 𝒯.biUnion id
  have hYsub : Y ⊆ Uᶜ := by
    intro x hxY
    rw [Finset.mem_compl]
    intro hxU
    rcases Finset.mem_biUnion.mp hxU with ⟨P, hP, hxP⟩
    exact Finset.disjoint_left.mp (h𝒯_Y P hP).1 hxY hxP
  -- Partition Err by restriction g := f|_{Uᶜ}
  let Err : Finset (Fin n → Fin c) :=
    Finset.univ.filter (fun f : Fin n → Fin c => IsProperOn f Y ∧ ∀ A ∈ 𝒮, ¬ IsProperOn f A)
  let Fiber (g : ↥(Uᶜ : Finset (Fin n)) → Fin c) : Finset (↥U → Fin c) :=
    Finset.univ.filter (fun h : ↥U → Fin c =>
      let f : Fin n → Fin c := fun x =>
        if hxU : x ∈ U then h ⟨x, hxU⟩ else g ⟨x, Finset.mem_compl.mpr hxU⟩
      IsProperOn f Y ∧ ∀ A ∈ 𝒮, ¬ IsProperOn f A)
  have hErr_sum : Err.card = ∑ g : ↥(Uᶜ : Finset (Fin n)) → Fin c, (Fiber g).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij
      (fun f _ => ⟨fun x : ↥(Uᶜ : Finset (Fin n)) => f x.1, fun x : ↥U => f x.1⟩) ?_ ?_ ?_
    · intro f hf
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hfeq : (fun x : Fin n =>
          if hxU : x ∈ U then f x else f x) = f := by funext x; split_ifs <;> rfl
      simpa only [hfeq] using (Finset.mem_filter.mp hf).2
    · intro f₁ _ f₂ _ heq
      rcases Sigma.mk.inj_iff.mp heq with ⟨hg, hh⟩
      have hh' : (fun x : ↥U => f₁ x.1) = (fun x : ↥U => f₂ x.1) := eq_of_heq hh
      funext x
      by_cases hxU : x ∈ U
      · exact congrFun hh' ⟨x, hxU⟩
      · exact congrFun hg ⟨x, Finset.mem_compl.mpr hxU⟩
    · intro ⟨g, h⟩ hgh
      rcases Finset.mem_sigma.mp hgh with ⟨_, hh⟩
      let f : Fin n → Fin c := fun x =>
        if hxU : x ∈ U then h ⟨x, hxU⟩ else g ⟨x, Finset.mem_compl.mpr hxU⟩
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hh).2⟩, ?_⟩
      refine Sigma.ext ?_ ?_
      · funext ⟨x, hx⟩; have hnx : x ∉ U := Finset.mem_compl.mp hx; simp [f, hnx]
      · refine heq_of_eq ?_; funext ⟨x, hx⟩; simp [f, hx]
  have hFiber_le : ∀ g : ↥(Uᶜ : Finset (Fin n)) → Fin c, 2 ^ p * (Fiber g).card ≤ c ^ U.card := by
    intro g
    by_cases hgY : ∀ x y : ↥Y, x ≠ y → g ⟨x.1, hYsub x.2⟩ ≠ g ⟨y.1, hYsub y.2⟩
    · have hbound := sunflower_petals_prod_bound hlc hc Y (fun x : ↥Y => g ⟨x.1, hYsub x.2⟩) hgY
        𝒯 h𝒯_Y h𝒯_pair
      rw [h𝒯card] at hbound
      refine le_trans (Nat.mul_le_mul_left (2 ^ p) (Finset.card_le_card ?_)) hbound
      intro h hh
      rcases (Finset.mem_filter.mp hh).2 with ⟨_, hno⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro P hP hok
      rcases Finset.mem_image.mp hP with ⟨A, hA, rfl⟩
      apply hno A hA
      intro u hu v hv huv
      have hYA : Y ⊆ A := (hsub A hA).subset
      have hu' : u ∈ Y ∪ (A \ Y) := by rwa [Finset.union_sdiff_of_subset hYA]
      have hv' : v ∈ Y ∪ (A \ Y) := by rwa [Finset.union_sdiff_of_subset hYA]
      have h1 := hok u hu' v hv' huv
      have hAY_sub : A \ Y ⊆ U := fun x hx =>
        Finset.mem_biUnion.mpr ⟨A \ Y, Finset.mem_image_of_mem _ hA, hx⟩
      by_cases huY : u ∈ Y <;> by_cases hvY : v ∈ Y
      · have hunU : u ∉ U := Finset.mem_compl.mp (hYsub huY)
        have hvnU : v ∉ U := Finset.mem_compl.mp (hYsub hvY)
        simp only [huY, hvY, hunU, hvnU, ↓reduceDIte] at h1 ⊢; exact h1
      · have hunU : u ∉ U := Finset.mem_compl.mp (hYsub huY)
        have hvU : v ∈ U := hAY_sub (Finset.mem_sdiff.mpr ⟨hv, hvY⟩)
        have hvU' : v ∈ 𝒯.biUnion id := hvU
        simp only [huY, hvY, hunU, hvU, hvU', ↓reduceDIte] at h1 ⊢; exact h1
      · have huU : u ∈ U := hAY_sub (Finset.mem_sdiff.mpr ⟨hu, huY⟩)
        have huU' : u ∈ 𝒯.biUnion id := huU
        have hvnU : v ∉ U := Finset.mem_compl.mp (hYsub hvY)
        simp only [huY, hvY, huU, huU', hvnU, ↓reduceDIte] at h1 ⊢; exact h1
      · have huU : u ∈ U := hAY_sub (Finset.mem_sdiff.mpr ⟨hu, huY⟩)
        have hvU : v ∈ U := hAY_sub (Finset.mem_sdiff.mpr ⟨hv, hvY⟩)
        have huU' : u ∈ 𝒯.biUnion id := huU
        have hvU' : v ∈ 𝒯.biUnion id := hvU
        simp only [huY, hvY, huU, hvU, huU', hvU', ↓reduceDIte] at h1 ⊢; exact h1
    · have hemp : Fiber g = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro h hh
        have hprop := (Finset.mem_filter.mp hh).2.1
        apply hgY
        intro ⟨u, hu⟩ ⟨v, hv⟩ huv
        have hne := hprop u hu v hv (fun h => huv (Subtype.ext h))
        have hunU : u ∉ U := Finset.mem_compl.mp (hYsub hu)
        have hvnU : v ∉ U := Finset.mem_compl.mp (hYsub hv)
        simpa [hunU, hvnU] using hne
      rw [hemp, Finset.card_empty, mul_zero]
      exact Nat.zero_le _
  have hUc_card : (Finset.univ : Finset (↥(Uᶜ : Finset (Fin n)) → Fin c)).card = c ^ (n - U.card) := by
    rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe, Fintype.card_fin, Finset.card_compl, Fintype.card_fin]
  have hUle : U.card ≤ n := by
    calc U.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ U
      _ = n := by simp
  calc
    2 ^ p * Err.card = 2 ^ p * ∑ g : ↥(Uᶜ : Finset (Fin n)) → Fin c, (Fiber g).card := by rw [hErr_sum]
    _ = ∑ g : ↥(Uᶜ : Finset (Fin n)) → Fin c, 2 ^ p * (Fiber g).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _g : ↥(Uᶜ : Finset (Fin n)) → Fin c, c ^ U.card := Finset.sum_le_sum (fun g _ => hFiber_le g)
    _ = (Finset.univ : Finset (↥(Uᶜ : Finset (Fin n)) → Fin c)).card * c ^ U.card := by simp
    _ = c ^ (n - U.card) * c ^ U.card := by rw [hUc_card]
    _ = c ^ n := by rw [← pow_add, Nat.sub_add_cancel hUle]

-- Section 5: Approximators, plucking recursion, and OR/AND gate approximation

private inductive Approx (n : ℕ) where
  | constTrue : Approx n
  | family (F : Finset (Finset (Fin n))) : Approx n

private def approxValid {n : ℕ} (l m : ℕ) : Approx n → Prop
  | .constTrue => True
  | .family F => F.card ≤ m ∧ ∀ A ∈ F, 2 ≤ A.card ∧ A.card ≤ l

private noncomputable def approxPos {n : ℕ} : Approx n → Finset (Fin n) → Bool
  | .constTrue, _ => true
  | .family F, K => open Classical in decide (∃ A ∈ F, A ⊆ K)

private noncomputable def approxNeg {n c : ℕ} : Approx n → (Fin n → Fin c) → Bool
  | .constTrue, _ => true
  | .family F, f => open Classical in decide (∃ A ∈ F, IsProperOn f A)

private lemma pluck_exists {n c l p : ℕ} (hl : 2 ≤ l) (hp : 2 ≤ p)
    (hlc : l * (l - 1) ≤ c) (hc : 0 < c) :
    ∀ (s : ℕ) (F : Finset (Finset (Fin n))),
      F.card ≤ s →
      (∀ A ∈ F, 2 ≤ A.card ∧ A.card ≤ l) →
      ∃ (a : Approx n) (BadNeg : Finset (Fin n → Fin c)),
        approxValid l (l * l.factorial * p ^ l) a ∧
        (∀ K : Finset (Fin n), (∃ A ∈ F, A ⊆ K) → approxPos a K = true) ∧
        (∀ f : Fin n → Fin c, approxNeg a f = true → (¬ ∃ A ∈ F, IsProperOn f A) → f ∈ BadNeg) ∧
        2 ^ p * BadNeg.card ≤ F.card * c ^ n := by
  classical
  let m := l * l.factorial * p ^ l
  intro s
  induction s with
  | zero =>
    intro F hF0 hFsz
    have hF : F.card = 0 := by omega
    refine ⟨.family F, ∅, ⟨by omega, hFsz⟩, ?_, ?_, by simp⟩
    · intro K hK; simp only [approxPos, decide_eq_true_eq]; exact hK
    · intro f hf hno; simp only [approxNeg, decide_eq_true_eq] at hf; exact absurd hf hno
  | succ s ih =>
    intro F hFs hFsz
    by_cases hFm : F.card ≤ m
    · refine ⟨.family F, ∅, ⟨hFm, hFsz⟩, ?_, ?_, by simp⟩
      · intro K hK; simp only [approxPos, decide_eq_true_eq]; exact hK
      · intro f hf hno; simp only [approxNeg, decide_eq_true_eq] at hf; exact absurd hf hno
    · have hFgt : m < F.card := by omega
      rcases erdos_rado_le l p (by omega) hp F (fun A hA => ⟨by have := (hFsz A hA).1; omega, (hFsz A hA).2⟩)
          hFgt with ⟨𝒮, h𝒮sub, Y, h𝒮card, h𝒮sf, hYsub⟩
      let Err : Finset (Fin n → Fin c) :=
        Finset.univ.filter (fun f : Fin n → Fin c => IsProperOn f Y ∧ ∀ A ∈ 𝒮, ¬ IsProperOn f A)
      have hErr_le : 2 ^ p * Err.card ≤ c ^ n :=
        sunflower_pluck_neg_err hlc hc 𝒮 Y h𝒮card h𝒮sf (fun A hA => (hFsz A (h𝒮sub hA)).2) hYsub
      by_cases hYsmall : Y.card ≤ 1
      · refine ⟨.constTrue, Err, trivial, fun _ _ => rfl, ?_, ?_⟩
        · intro f _ hno
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun A hA hprop => hno ⟨A, h𝒮sub hA, hprop⟩⟩
          intro i hi j hj hij
          have h2 : 2 ≤ Y.card := Finset.one_lt_card.mpr ⟨i, hi, j, hj, hij⟩
          omega
        · have hFpos : 1 ≤ F.card := by
            have : 0 < m := by
              dsimp only [m]
              exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.factorial_pos l)) (Nat.pow_pos (by omega))
            omega
          calc
            2 ^ p * Err.card ≤ c ^ n := hErr_le
            _ = 1 * c ^ n := (one_mul _).symm
            _ ≤ F.card * c ^ n := Nat.mul_le_mul_right _ hFpos
      · have hYge2 : 2 ≤ Y.card := by omega
        have hYle : Y.card ≤ l := by
          have hSne : 𝒮.Nonempty := Finset.card_pos.mp (by omega)
          rcases hSne with ⟨A, hA⟩
          exact le_trans (Finset.card_le_card (hYsub A hA).subset) (hFsz A (h𝒮sub hA)).2
        let F' : Finset (Finset (Fin n)) := insert Y (F \ 𝒮)
        have hF'card : F'.card + 1 ≤ F.card := by
          have h1 : F'.card ≤ (F \ 𝒮).card + 1 := Finset.card_insert_le _ _
          have h2 : (F \ 𝒮).card = F.card - 𝒮.card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h𝒮sub]
          have h3 : 𝒮.card ≤ F.card := Finset.card_le_card h𝒮sub
          omega
        have hF'sz : ∀ A ∈ F', 2 ≤ A.card ∧ A.card ≤ l := by
          intro A hA
          rcases Finset.mem_insert.mp hA with rfl | hA'
          · exact ⟨hYge2, hYle⟩
          · exact hFsz A (Finset.mem_sdiff.mp hA').1
        rcases ih F' (by omega) hF'sz with ⟨a, BadNeg', hvalid, hpos, hneg, hcard'⟩
        refine ⟨a, Err ∪ BadNeg', hvalid, ?_, ?_, ?_⟩
        · intro K ⟨A, hAF, hAK⟩
          apply hpos K
          by_cases hA𝒮 : A ∈ 𝒮
          · exact ⟨Y, Finset.mem_insert_self _ _, Finset.Subset.trans (hYsub A hA𝒮).subset hAK⟩
          · exact ⟨A, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hAF, hA𝒮⟩), hAK⟩
        · intro f hfa hno
          by_cases hfY : IsProperOn f Y
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hfY, fun A hA hprop => hno ⟨A, h𝒮sub hA, hprop⟩⟩)
          · refine Finset.mem_union_right _ (hneg f hfa ?_)
            rintro ⟨B, hBF', hBprop⟩
            rcases Finset.mem_insert.mp hBF' with rfl | hB'
            · exact hfY hBprop
            · exact hno ⟨B, (Finset.mem_sdiff.mp hB').1, hBprop⟩
        · calc
            2 ^ p * (Err ∪ BadNeg').card
                ≤ 2 ^ p * (Err.card + BadNeg'.card) :=
                  Nat.mul_le_mul_left _ (Finset.card_union_le _ _)
            _ = 2 ^ p * Err.card + 2 ^ p * BadNeg'.card := Nat.mul_add _ _ _
            _ ≤ c ^ n + F'.card * c ^ n := Nat.add_le_add hErr_le hcard'
            _ = (F'.card + 1) * c ^ n := by ring
            _ ≤ F.card * c ^ n := Nat.mul_le_mul_right _ hF'card

private lemma approx_or_step {n c l p : ℕ} (hl : 2 ≤ l) (hp : 2 ≤ p)
    (hlc : l * (l - 1) ≤ c) (hc : 0 < c)
    (a₁ a₂ : Approx n)
    (hv₁ : approxValid l (l * l.factorial * p ^ l) a₁)
    (hv₂ : approxValid l (l * l.factorial * p ^ l) a₂) :
    let m := l * l.factorial * p ^ l
    ∃ (a : Approx n) (BadNeg : Finset (Fin n → Fin c)),
      approxValid l m a ∧
      (∀ K : Finset (Fin n), (approxPos a₁ K = true ∨ approxPos a₂ K = true) → approxPos a K = true) ∧
      (∀ f : Fin n → Fin c, approxNeg a f = true →
        approxNeg a₁ f = false → approxNeg a₂ f = false → f ∈ BadNeg) ∧
      2 ^ p * BadNeg.card ≤ m ^ 2 * c ^ n := by
  classical
  let m := l * l.factorial * p ^ l
  have hm_ge2 : 2 ≤ m := by
    have h1 : 1 ≤ l.factorial * p ^ l := Nat.mul_pos (Nat.factorial_pos l) (Nat.pow_pos (by omega))
    calc
      2 ≤ l := hl
      _ = l * 1 := (mul_one l).symm
      _ ≤ l * (l.factorial * p ^ l) := Nat.mul_le_mul_left l h1
      _ = m := by dsimp only [m]; ring
  cases a₁ with
  | constTrue =>
    refine ⟨.constTrue, ∅, trivial, fun _ _ => rfl, ?_, by simp⟩
    intro f _ h1 _; exact False.elim (Bool.false_ne_true h1.symm)
  | family F₁ =>
    cases a₂ with
    | constTrue =>
      refine ⟨.constTrue, ∅, trivial, fun _ _ => rfl, ?_, by simp⟩
      intro f _ _ h2; exact False.elim (Bool.false_ne_true h2.symm)
    | family F₂ =>
      let F := F₁ ∪ F₂
      have hFsz : ∀ A ∈ F, 2 ≤ A.card ∧ A.card ≤ l := by
        intro A hA
        rcases Finset.mem_union.mp hA with h1 | h2
        · exact hv₁.2 A h1
        · exact hv₂.2 A h2
      have hFcard : F.card ≤ m ^ 2 := by
        have h1 : F.card ≤ F₁.card + F₂.card := Finset.card_union_le F₁ F₂
        have h2 : F₁.card ≤ m := hv₁.1
        have h3 : F₂.card ≤ m := hv₂.1
        nlinarith
      rcases pluck_exists hl hp hlc hc F.card F le_rfl hFsz with ⟨a, BadNeg, hv, hpos, hneg, hcnt⟩
      refine ⟨a, BadNeg, hv, ?_, ?_, le_trans hcnt (Nat.mul_le_mul_right _ hFcard)⟩
      · intro K hK
        apply hpos K
        rcases hK with h1 | h2
        · simp only [approxPos, decide_eq_true_eq] at h1
          rcases h1 with ⟨A, hA, hAK⟩
          exact ⟨A, Finset.mem_union_left _ hA, hAK⟩
        · simp only [approxPos, decide_eq_true_eq] at h2
          rcases h2 with ⟨A, hA, hAK⟩
          exact ⟨A, Finset.mem_union_right _ hA, hAK⟩
      · intro f hfa h1 h2
        apply hneg f hfa
        rintro ⟨A, hAF, hprop⟩
        rcases Finset.mem_union.mp hAF with hA1 | hA2
        · have : approxNeg (.family F₁) f = true := by
            simp only [approxNeg, decide_eq_true_eq]; exact ⟨A, hA1, hprop⟩
          rw [this] at h1; exact Bool.false_ne_true h1.symm
        · have : approxNeg (.family F₂) f = true := by
            simp only [approxNeg, decide_eq_true_eq]; exact ⟨A, hA2, hprop⟩
          rw [this] at h2; exact Bool.false_ne_true h2.symm

private lemma approx_and_step {n c k l p : ℕ} (hl : 2 ≤ l) (hp : 2 ≤ p)
    (hlc : l * (l - 1) ≤ c) (hc : 0 < c) (hlk : l + 1 ≤ k) (hkn : k ≤ n)
    (a₁ a₂ : Approx n)
    (hv₁ : approxValid l (l * l.factorial * p ^ l) a₁)
    (hv₂ : approxValid l (l * l.factorial * p ^ l) a₂) :
    let m := l * l.factorial * p ^ l
    let Pos := Finset.powersetCard k (Finset.univ : Finset (Fin n))
    ∃ (a : Approx n) (BadPos : Finset (Finset (Fin n))) (BadNeg : Finset (Fin n → Fin c)),
      approxValid l m a ∧
      (∀ K ∈ Pos, approxPos a₁ K = true → approxPos a₂ K = true →
        approxPos a K = false → K ∈ BadPos) ∧
      (∀ f : Fin n → Fin c, approxNeg a f = true →
        (approxNeg a₁ f = false ∨ approxNeg a₂ f = false) → f ∈ BadNeg) ∧
      BadPos.card ≤ m ^ 2 * (n - (l + 1)).choose (k - (l + 1)) ∧
      2 ^ p * BadNeg.card ≤ m ^ 2 * c ^ n := by
  classical
  let m := l * l.factorial * p ^ l
  let Pos := Finset.powersetCard k (Finset.univ : Finset (Fin n))
  cases a₁ with
  | constTrue =>
    refine ⟨a₂, ∅, ∅, hv₂, ?_, ?_, by simp, by simp⟩
    · intro K _ _ h2 hf; rw [h2] at hf; exact False.elim (Bool.false_ne_true hf.symm)
    · intro f hfa hor
      rcases hor with h1 | h2
      · exact False.elim (Bool.false_ne_true h1.symm)
      · rw [hfa] at h2; exact False.elim (Bool.false_ne_true h2.symm)
  | family F₁ =>
    cases a₂ with
    | constTrue =>
      refine ⟨.family F₁, ∅, ∅, hv₁, ?_, ?_, by simp, by simp⟩
      · intro K _ h1 _ hf; rw [h1] at hf; exact False.elim (Bool.false_ne_true hf.symm)
      · intro f hfa hor
        rcases hor with h1 | h2
        · rw [hfa] at h1; exact False.elim (Bool.false_ne_true h1.symm)
        · exact False.elim (Bool.false_ne_true h2.symm)
    | family F₂ =>
      let B : Finset (Finset (Fin n)) := (F₁ ×ˢ F₂).image (fun ab => ab.1 ∪ ab.2)
      let B_small : Finset (Finset (Fin n)) := B.filter (fun U => U.card ≤ l)
      let B_big : Finset (Finset (Fin n)) := B.filter (fun U => l < U.card)
      have hBcard : B.card ≤ m ^ 2 := by
        calc
          B.card ≤ (F₁ ×ˢ F₂).card := Finset.card_image_le
          _ = F₁.card * F₂.card := Finset.card_product F₁ F₂
          _ ≤ m * m := Nat.mul_le_mul hv₁.1 hv₂.1
          _ = m ^ 2 := (sq m).symm
      have hBsmall_sz : ∀ U ∈ B_small, 2 ≤ U.card ∧ U.card ≤ l := by
        intro U hU
        rcases Finset.mem_filter.mp hU with ⟨hUB, hUle⟩
        rcases Finset.mem_image.mp hUB with ⟨⟨A, A'⟩, hAA', rfl⟩
        have hA : A ∈ F₁ := (Finset.mem_product.mp hAA').1
        exact ⟨le_trans (hv₁.2 A hA).1 (Finset.card_le_card Finset.subset_union_left), hUle⟩
      rcases pluck_exists hl hp hlc hc B_small.card B_small le_rfl hBsmall_sz with
        ⟨a, BadNeg, hv, hpos, hneg, hcnt⟩
      let BadPos : Finset (Finset (Fin n)) :=
        B_big.biUnion (fun U => Pos.filter (fun K => U ⊆ K))
      have hBadPos_card : BadPos.card ≤ m ^ 2 * (n - (l + 1)).choose (k - (l + 1)) := by
        calc
          BadPos.card ≤ ∑ U ∈ B_big, (Pos.filter (fun K => U ⊆ K)).card := Finset.card_biUnion_le
          _ ≤ ∑ _U ∈ B_big, (n - (l + 1)).choose (k - (l + 1)) := by
                refine Finset.sum_le_sum fun U hU =>
                  card_cliques_containing_le hlk hkn U (by have := (Finset.mem_filter.mp hU).2; omega)
          _ = B_big.card * (n - (l + 1)).choose (k - (l + 1)) := by simp
          _ ≤ m ^ 2 * (n - (l + 1)).choose (k - (l + 1)) :=
                Nat.mul_le_mul_right _ (le_trans (Finset.card_filter_le _ _) hBcard)
      have hBadNeg_card : 2 ^ p * BadNeg.card ≤ m ^ 2 * c ^ n :=
        le_trans hcnt (Nat.mul_le_mul_right _ (le_trans (Finset.card_filter_le _ _) hBcard))
      refine ⟨a, BadPos, BadNeg, hv, ?_, ?_, hBadPos_card, hBadNeg_card⟩
      · intro K hKPos h1 h2 hfa
        simp only [approxPos, decide_eq_true_eq] at h1 h2
        rcases h1 with ⟨A₁, hA₁, hA₁K⟩
        rcases h2 with ⟨A₂, hA₂, hA₂K⟩
        have hUmem : A₁ ∪ A₂ ∈ B :=
          Finset.mem_image.mpr ⟨(A₁, A₂), Finset.mem_product.mpr ⟨hA₁, hA₂⟩, rfl⟩
        have hUK : A₁ ∪ A₂ ⊆ K := Finset.union_subset hA₁K hA₂K
        by_cases hUle : (A₁ ∪ A₂).card ≤ l
        · have htr : approxPos a K = true :=
            hpos K ⟨A₁ ∪ A₂, Finset.mem_filter.mpr ⟨hUmem, hUle⟩, hUK⟩
          rw [htr] at hfa; exact absurd hfa (by decide)
        · exact Finset.mem_biUnion.mpr ⟨A₁ ∪ A₂,
            Finset.mem_filter.mpr ⟨hUmem, by omega⟩,
            Finset.mem_filter.mpr ⟨hKPos, hUK⟩⟩
      · intro f hfa hor
        apply hneg f hfa
        rintro ⟨U, hUs, hUprop⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hUs).1 with ⟨⟨A₁, A₂⟩, hAA', rfl⟩
        rcases Finset.mem_product.mp hAA' with ⟨hA₁, hA₂⟩
        have h1prop : IsProperOn f A₁ := fun i hi j hj hij =>
          hUprop i (Finset.mem_union_left _ hi) j (Finset.mem_union_left _ hj) hij
        have h2prop : IsProperOn f A₂ := fun i hi j hj hij =>
          hUprop i (Finset.mem_union_right _ hi) j (Finset.mem_union_right _ hj) hij
        rcases hor with h1 | h2
        · have : approxNeg (.family F₁) f = true := by
            simp only [approxNeg, decide_eq_true_eq]; exact ⟨A₁, hA₁, h1prop⟩
          rw [this] at h1; exact Bool.false_ne_true h1.symm
        · have : approxNeg (.family F₂) f = true := by
            simp only [approxNeg, decide_eq_true_eq]; exact ⟨A₂, hA₂, h2prop⟩
          rw [this] at h2; exact Bool.false_ne_true h2.symm

-- Section 6: Circuit simulation by approximators

private def wireStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def runGates (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl wireStep w

private lemma runGates_length (gs : List Gate) (w : List Bool) :
    (runGates gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [runGates]
  | cons g gs ih =>
    change (runGates gs (wireStep w g)).length = w.length + (gs.length + 1)
    rw [ih]; simp [wireStep]; omega

private lemma getD_append_left (w₁ w₂ : List Bool) (i : ℕ) (hi : i < w₁.length) :
    (w₁ ++ w₂).getD i false = w₁.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_wireStep_last (w : List Bool) (g : Gate) :
    (wireStep w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [wireStep, List.getD_eq_getElem?_getD]

private lemma getD_of_ge_length (w : List Bool) (i : ℕ) (hi : w.length ≤ i) :
    w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

private def getApprox {n : ℕ} (ws : List (Approx n)) (i : ℕ) : Approx n :=
  ws.getD i (.family ∅)

private lemma getApprox_append_left {n : ℕ} (ws₁ ws₂ : List (Approx n)) (i : ℕ) (hi : i < ws₁.length) :
    getApprox (ws₁ ++ ws₂) i = getApprox ws₁ i := by
  simp [getApprox, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getApprox_append_last {n : ℕ} (ws : List (Approx n)) (a : Approx n) :
    getApprox (ws ++ [a]) ws.length = a := by
  simp [getApprox, List.getD_eq_getElem?_getD]

private lemma getApprox_of_ge_length {n : ℕ} (ws : List (Approx n)) (i : ℕ) (hi : ws.length ≤ i) :
    getApprox ws i = .family ∅ := by
  simp [getApprox, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

private lemma approx_gates_induction {n c k l p : ℕ} (hl : 2 ≤ l) (hp : 2 ≤ p)
    (hlc : l * (l - 1) ≤ c) (hc : 0 < c) (hlk : l + 1 ≤ k) (hkn : k ≤ n) :
    let m := l * l.factorial * p ^ l
    let Pos := Finset.powersetCard k (Finset.univ : Finset (Fin n))
    ∀ (gs : List Gate) (ws₀ : List (Approx n))
      (bwPos : Finset (Fin n) → List Bool) (bwNeg : (Fin n → Fin c) → List Bool),
      (∀ K ∈ Pos, (bwPos K).length = ws₀.length) →
      (∀ f : Fin n → Fin c, (bwNeg f).length = ws₀.length) →
      (∀ i < ws₀.length, approxValid l m (getApprox ws₀ i)) →
      (∀ K ∈ Pos, ∀ i : ℕ, (bwPos K).getD i false = true → approxPos (getApprox ws₀ i) K = true) →
      (∀ f : Fin n → Fin c, ∀ i : ℕ, approxNeg (getApprox ws₀ i) f = true → (bwNeg f).getD i false = true) →
      (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) →
      ∃ (ws : List (Approx n)) (TotPos : Finset (Finset (Fin n))) (TotNeg : Finset (Fin n → Fin c)),
        ws.length = ws₀.length + gs.length ∧
        (∀ i < ws.length, approxValid l m (getApprox ws i)) ∧
        TotPos.card ≤ gs.length * (m ^ 2 * (n - (l + 1)).choose (k - (l + 1))) ∧
        2 ^ p * TotNeg.card ≤ gs.length * (m ^ 2 * c ^ n) ∧
        (∀ K ∈ Pos, K ∉ TotPos → ∀ i : ℕ,
          (runGates gs (bwPos K)).getD i false = true → approxPos (getApprox ws i) K = true) ∧
        (∀ f : Fin n → Fin c, f ∉ TotNeg → ∀ i : ℕ,
          approxNeg (getApprox ws i) f = true → (runGates gs (bwNeg f)).getD i false = true) := by
  classical
  dsimp only
  let m := l * l.factorial * p ^ l
  let Pos := Finset.powersetCard k (Finset.univ : Finset (Fin n))
  intro gs
  induction gs with
  | nil =>
    intro ws₀ bwPos bwNeg _ _ hval hpos0 hneg0 _
    exact ⟨ws₀, ∅, ∅, by simp, hval, by simp, by simp,
      fun K hK _ i hi => hpos0 K hK i hi, fun f _ i hi => hneg0 f i hi⟩
  | cons g gs ih =>
    intro ws₀ bwPos bwNeg hlenP hlenN hval0 hpos0 hneg0 hmono
    have hg := hmono g List.mem_cons_self
    have hgs : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hmono g' (List.mem_cons_of_mem _ hg')
    have hval_any : ∀ i : ℕ, approxValid l m (getApprox ws₀ i) := by
      intro i
      by_cases hi : i < ws₀.length
      · exact hval0 i hi
      · rw [getApprox_of_ge_length ws₀ i (by omega)]
        exact ⟨Nat.zero_le _, fun _ h => nomatch h⟩
    -- Build single-gate approximator (a_g, BadPos_g, BadNeg_g)
    have hstep : ∃ (a_g : Approx n) (BadPos : Finset (Finset (Fin n))) (BadNeg : Finset (Fin n → Fin c)),
        approxValid l m a_g ∧
        BadPos.card ≤ m ^ 2 * (n - (l + 1)).choose (k - (l + 1)) ∧
        2 ^ p * BadNeg.card ≤ m ^ 2 * c ^ n ∧
        (∀ K ∈ Pos, K ∉ BadPos →
          g.op.eval (g.inputs.map fun i => (bwPos K).getD i false) = true → approxPos a_g K = true) ∧
        (∀ f : Fin n → Fin c, f ∉ BadNeg →
          approxNeg a_g f = true → g.op.eval (g.inputs.map fun i => (bwNeg f).getD i false) = true) := by
      rcases hg with ⟨hop, hlen⟩
      have hop' : g.op = GateOp.and ∨ g.op = GateOp.or := hop
      cases hgin : g.inputs with
      | nil =>
        rcases hop' with hand | hor
        · refine ⟨.constTrue, ∅, ∅, trivial, by simp, by simp, fun _ _ _ _ => rfl, ?_⟩
          intro _ _ _; simp [hand, GateOp.eval]
        · refine ⟨.family ∅, ∅, ∅, ⟨Nat.zero_le _, fun _ h => nomatch h⟩, by simp, by simp, ?_, ?_⟩
          · intro _ _ _ hev; simp [hor, GateOp.eval] at hev
          · intro _ _ hfa; simp [approxNeg] at hfa
      | cons i rest =>
        cases rest with
        | nil =>
          refine ⟨getApprox ws₀ i, ∅, ∅, hval_any i, by simp, by simp, ?_, ?_⟩
          · intro K hK _ hev
            have hi_true : (bwPos K).getD i false = true := by
              rcases hop' with hand | hor
              · simpa [hand, GateOp.eval] using hev
              · simpa [hor, GateOp.eval] using hev
            exact hpos0 K hK i hi_true
          · intro f _ hfa
            have hi_true := hneg0 f i hfa
            rcases hop' with hand | hor
            · simp only [hand, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
                id_eq, Bool.and_true]; exact hi_true
            · simp only [hor, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
                id_eq, Bool.or_false]; exact hi_true
        | cons j rest2 =>
          cases rest2 with
          | cons _ _ => rw [hgin] at hlen; simp at hlen
          | nil =>
            rcases hop' with hand | hor
            · rcases approx_and_step hl hp hlc hc hlk hkn (getApprox ws₀ i) (getApprox ws₀ j)
                (hval_any i) (hval_any j) with ⟨a_g, BadPos, BadNeg, hvg, hgp, hgn, hBP, hBN⟩
              refine ⟨a_g, BadPos, BadNeg, hvg, hBP, hBN, ?_, ?_⟩
              · intro K hK hKnot hev
                simp only [hand, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
                  id_eq, Bool.and_true, Bool.and_eq_true] at hev
                by_contra hnot
                have hfalse : approxPos a_g K = false := Bool.eq_false_iff.mpr hnot
                exact hKnot (hgp K hK (hpos0 K hK i hev.1) (hpos0 K hK j hev.2) hfalse)
              · intro f hfnot hfa
                simp only [hand, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
                  id_eq, Bool.and_true, Bool.and_eq_true]
                have h1 : approxNeg (getApprox ws₀ i) f = true := by
                  by_contra hn
                  exact hfnot (hgn f hfa (Or.inl (Bool.eq_false_iff.mpr hn)))
                have h2 : approxNeg (getApprox ws₀ j) f = true := by
                  by_contra hn
                  exact hfnot (hgn f hfa (Or.inr (Bool.eq_false_iff.mpr hn)))
                exact ⟨hneg0 f i h1, hneg0 f j h2⟩
            · rcases approx_or_step hl hp hlc hc (getApprox ws₀ i) (getApprox ws₀ j)
                (hval_any i) (hval_any j) with ⟨a_g, BadNeg, hvg, hgp, hgn, hBN⟩
              refine ⟨a_g, ∅, BadNeg, hvg, by simp, hBN, ?_, ?_⟩
              · intro K hK _ hev
                simp only [hor, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
                  id_eq, Bool.or_false, Bool.or_eq_true] at hev
                exact hgp K (hev.imp (hpos0 K hK i) (hpos0 K hK j))
              · intro f hfnot hfa
                simp only [hor, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
                  id_eq, Bool.or_false, Bool.or_eq_true]
                by_cases h1 : approxNeg (getApprox ws₀ i) f = true
                · exact Or.inl (hneg0 f i h1)
                · by_cases h2 : approxNeg (getApprox ws₀ j) f = true
                  · exact Or.inr (hneg0 f j h2)
                  · exact absurd (hgn f hfa (Bool.eq_false_iff.mpr h1) (Bool.eq_false_iff.mpr h2)) hfnot
    rcases hstep with ⟨a_g, BadPos_g, BadNeg_g, hvg, hBPg, hBNg, hgp, hgn⟩
    -- Note: we only need the invariants on K ∉ BadPos_g and f ∉ BadNeg_g, so adjust bwPos/bwNeg on bad inputs
    -- Actually even simpler: run ih on ws₁ = ws₀ ++ [a_g], with bwPos₁(K) = if K ∈ BadPos_g then ... no, just pass the exact wireStep and track TotPos directly?
    -- Wait: ih expects ∀ K ∈ Pos (without K ∉ BadPos_g)! So let's fix that cleanly:
    -- Instead of requiring ∀ K ∈ Pos inside ih, replace Pos-hypothesis by modifying bwPos on BadPos_g to all-false,
    -- and modifying bwNeg on BadNeg_g to all-true!
    let ws₁ : List (Approx n) := ws₀ ++ [a_g]
    let bwPos₁ : Finset (Fin n) → List Bool := fun K =>
      if K ∈ BadPos_g then List.replicate ws₁.length false else wireStep (bwPos K) g
    let bwNeg₁ : (Fin n → Fin c) → List Bool := fun f =>
      if f ∈ BadNeg_g then List.replicate ws₁.length true else wireStep (bwNeg f) g
    have hlenP₁ : ∀ K ∈ Pos, (bwPos₁ K).length = ws₁.length := by
      intro K hK
      dsimp only [bwPos₁]
      split_ifs
      · simp
      · simp [wireStep, ws₁, hlenP K hK]
    have hlenN₁ : ∀ f : Fin n → Fin c, (bwNeg₁ f).length = ws₁.length := by
      intro f
      dsimp only [bwNeg₁]
      split_ifs
      · simp
      · simp [wireStep, ws₁, hlenN f]
    have hval₁ : ∀ i < ws₁.length, approxValid l m (getApprox ws₁ i) := by
      intro i hi
      simp only [ws₁, List.length_append, List.length_singleton] at hi
      by_cases hlt : i < ws₀.length
      · rw [getApprox_append_left ws₀ [a_g] i hlt]; exact hval0 i hlt
      · have heq : i = ws₀.length := by omega
        subst heq
        rw [getApprox_append_last]; exact hvg
    have hpos₁ : ∀ K ∈ Pos, ∀ i : ℕ, (bwPos₁ K).getD i false = true → approxPos (getApprox ws₁ i) K = true := by
      intro K hK i hi
      dsimp only [bwPos₁] at hi
      by_cases hKb : K ∈ BadPos_g
      · rw [if_pos hKb] at hi
        simp [List.getD_eq_getElem?_getD] at hi
      · rw [if_neg hKb] at hi
        by_cases hlt : i < ws₀.length
        · dsimp only [wireStep] at hi
          rw [getD_append_left (bwPos K) _ i (by rw [hlenP K hK]; exact hlt)] at hi
          rw [getApprox_append_left ws₀ [a_g] i hlt]
          exact hpos0 K hK i hi
        · by_cases heq : i = ws₀.length
          · subst heq
            rw [← hlenP K hK, getD_wireStep_last] at hi
            rw [getApprox_append_last]
            exact hgp K hK hKb hi
          · rw [getD_of_ge_length (wireStep (bwPos K) g) i (by simp [wireStep, hlenP K hK]; omega)] at hi
            exact absurd hi (by decide)
    have hneg₁ : ∀ f : Fin n → Fin c, ∀ i : ℕ, approxNeg (getApprox ws₁ i) f = true → (bwNeg₁ f).getD i false = true := by
      intro f i hi
      dsimp only [bwNeg₁]
      by_cases hfb : f ∈ BadNeg_g
      · rw [if_pos hfb]
        by_cases hlt : i < ws₁.length
        · simp [List.getD_eq_getElem?_getD, hlt]
        · rw [getApprox_of_ge_length ws₁ i (by omega)] at hi
          simp [approxNeg] at hi
      · rw [if_neg hfb]
        by_cases hlt : i < ws₀.length
        · rw [getApprox_append_left ws₀ [a_g] i hlt] at hi
          dsimp only [wireStep]
          rw [getD_append_left (bwNeg f) _ i (by rw [hlenN f]; exact hlt)]
          exact hneg0 f i hi
        · by_cases heq : i = ws₀.length
          · subst heq
            rw [getApprox_append_last] at hi
            rw [← hlenN f, getD_wireStep_last]
            exact hgn f hfb hi
          · rw [getApprox_of_ge_length ws₁ i (by simp [ws₁]; omega)] at hi
            simp [approxNeg] at hi
    rcases ih ws₁ bwPos₁ bwNeg₁ hlenP₁ hlenN₁ hval₁ hpos₁ hneg₁ hgs with
      ⟨ws, TotPos', TotNeg', hlen_ws, hval_ws, hTP', hTN', hpos_ws, hneg_ws⟩
    refine ⟨ws, BadPos_g ∪ TotPos', BadNeg_g ∪ TotNeg', ?_, hval_ws, ?_, ?_, ?_, ?_⟩
    · simp only [ws₁, List.length_append, List.length_cons, List.length_nil] at hlen_ws ⊢; omega
    · calc
        (BadPos_g ∪ TotPos').card ≤ BadPos_g.card + TotPos'.card := Finset.card_union_le _ _
        _ ≤ m ^ 2 * (n - (l + 1)).choose (k - (l + 1)) +
              gs.length * (m ^ 2 * (n - (l + 1)).choose (k - (l + 1))) := Nat.add_le_add hBPg hTP'
        _ = (gs.length + 1) * (m ^ 2 * (n - (l + 1)).choose (k - (l + 1))) := by ring
    · calc
        2 ^ p * (BadNeg_g ∪ TotNeg').card
            ≤ 2 ^ p * (BadNeg_g.card + TotNeg'.card) := Nat.mul_le_mul_left _ (Finset.card_union_le _ _)
        _ = 2 ^ p * BadNeg_g.card + 2 ^ p * TotNeg'.card := Nat.mul_add _ _ _
        _ ≤ m ^ 2 * c ^ n + gs.length * (m ^ 2 * c ^ n) := Nat.add_le_add hBNg hTN'
        _ = (gs.length + 1) * (m ^ 2 * c ^ n) := by ring
    · intro K hK hKnot i hi
      have hKb : K ∉ BadPos_g := fun h => hKnot (Finset.mem_union_left _ h)
      have hKt : K ∉ TotPos' := fun h => hKnot (Finset.mem_union_right _ h)
      have hbw : bwPos₁ K = wireStep (bwPos K) g := if_neg hKb
      apply hpos_ws K hK hKt i
      rw [hbw]; exact hi
    · intro f hfnot i hi
      have hfb : f ∉ BadNeg_g := fun h => hfnot (Finset.mem_union_left _ h)
      have hft : f ∉ TotNeg' := fun h => hfnot (Finset.mem_union_right _ h)
      have hbw : bwNeg₁ f = wireStep (bwNeg f) g := if_neg hfb
      have h1 := hneg_ws f hft i hi
      rw [hbw] at h1; exact h1

private theorem gap_clique_monotone_lb : ∀ (n c k l : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ l → l * (l - 1) ≤ c → c < k → PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin (n * (n - 1) / 2) → Bool, (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) → C.eval (List.ofFn x) = true) → (∀ x : Fin (n * (n - 1) / 2) → Bool, (∃ f : Fin n → Fin c, ∀ i j : Fin n, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → f i ≠ f j) → C.eval (List.ofFn x) = false) → (n / (16 * k * l ^ 4 * (Nat.log 2 n + 1) ^ 2)) ^ l ≤ C.size := by
  classical
  intro n c k l C hl hlc hck hmono hCpos hCneg
  let Llog : ℕ := Nat.log 2 n + 1
  let Den : ℕ := 16 * k * l ^ 4 * Llog ^ 2
  let Q : ℕ := n / Den
  by_cases hQ0 : Q = 0
  · rw [show n / (16 * k * l ^ 4 * (Nat.log 2 n + 1) ^ 2) = Q from rfl, hQ0, zero_pow (by omega)]
    exact Nat.zero_le _
  have hQpos : 1 ≤ Q := Nat.pos_of_ne_zero hQ0
  have hDen_le_n : Den ≤ n := by
    by_contra hgt
    have : n / Den = 0 := Nat.div_eq_of_lt (by omega)
    exact hQ0 this
  have hc_ge2 : 2 ≤ c := by
    have : 2 * 1 ≤ l * (l - 1) := Nat.mul_le_mul hl (by omega)
    omega
  have hc_pos : 0 < c := by omega
  have hk_ge3 : 3 ≤ k := by omega
  have hlk : l + 1 ≤ k := by
    have h1 : l + 1 ≤ l * (l - 1) + 1 := by
      have : l ≤ l * (l - 1) := Nat.le_mul_of_pos_right l (by omega)
      omega
    omega
  have hLlog_pos : 1 ≤ Llog := by dsimp only [Llog]; omega
  have hkn : k ≤ n := by
    have h1 : 16 * l ^ 4 * Llog ^ 2 ≥ 1 := by
      have : 1 ≤ l ^ 4 := Nat.pow_pos (by omega)
      have : 1 ≤ Llog ^ 2 := Nat.pow_pos hLlog_pos
      nlinarith
    have h2 : k * 1 ≤ k * (16 * l ^ 4 * Llog ^ 2) := Nat.mul_le_mul_left k h1
    have h3 : k * (16 * l ^ 4 * Llog ^ 2) = Den := by dsimp only [Den]; ring
    omega
  have hn_pos : 0 < n := by omega
  have hQD_le_n : Q * Den ≤ n := by
    rw [mul_comm]; exact Nat.mul_div_le n Den
  let p : ℕ := 4 * l * Llog
  have hp : 2 ≤ p := by dsimp only [p]; nlinarith
  let m : ℕ := l * l.factorial * p ^ l
  have hm_ge1 : 1 ≤ m := by
    dsimp only [m]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.factorial_pos l)) (Nat.pow_pos (by omega))
  -- Key pure-ℕ bound on m^2: m^2 ≤ l^2 * (16 * l^4 * Llog^2)^l
  have hm_sq : m ^ 2 ≤ l ^ 2 * (16 * l ^ 4 * Llog ^ 2) ^ l := by
    have h1 : m ≤ l * (4 * l ^ 2 * Llog) ^ l := by
      calc
        m = l * l.factorial * (4 * l * Llog) ^ l := rfl
        _ ≤ l * l ^ l * (4 * l * Llog) ^ l :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left l (PEqualNP.Outside.L_clb_254.Mono.factorial_le_pow l))
        _ = l * (l ^ l * (4 * l * Llog) ^ l) := by ring
        _ = l * (l * (4 * l * Llog)) ^ l := by rw [← mul_pow]
        _ = l * (4 * l ^ 2 * Llog) ^ l := by congr 2; ring
    calc
      m ^ 2 ≤ (l * (4 * l ^ 2 * Llog) ^ l) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = l ^ 2 * ((4 * l ^ 2 * Llog) ^ 2) ^ l := by rw [mul_pow, ← pow_mul, mul_comm l 2, pow_mul]
      _ = l ^ 2 * (16 * l ^ 4 * Llog ^ 2) ^ l := by congr 2; ring
  -- Assume C.size < Q ^ l for contradiction
  by_contra hlt_size
  have hCsize_lt : C.size < Q ^ l := Nat.lt_of_not_ge hlt_size
  -- Build initial wire approximators for the n_edges = n * (n - 1) / 2 input wires
  let nEdges : ℕ := n * (n - 1) / 2
  let initApprox : Fin nEdges → PEqualNP.Outside.L_clb_254.Mono.Approx n := fun idx =>
    if hex : ∃ i j : Fin n, (i : ℕ) < (j : ℕ) ∧ PEqualNP.Outside.L_clb_254.Mono.edgeIdx i j = idx.val then
      let i := Classical.choose hex
      let j := Classical.choose (Classical.choose_spec hex)
      .family {{i, j}}
    else .family ∅
  let ws₀ : List (PEqualNP.Outside.L_clb_254.Mono.Approx n) := List.ofFn initApprox
  let Pos : Finset (Finset (Fin n)) := Finset.powersetCard k (Finset.univ : Finset (Fin n))
  have hws₀_len : ws₀.length = nEdges := List.length_ofFn
  have hval₀ : ∀ idx < ws₀.length,
      PEqualNP.Outside.L_clb_254.Mono.approxValid l m (PEqualNP.Outside.L_clb_254.Mono.getApprox ws₀ idx) := by
    intro idx hidx
    have hidx' : idx < nEdges := hws₀_len ▸ hidx
    have hget : PEqualNP.Outside.L_clb_254.Mono.getApprox ws₀ idx = initApprox ⟨idx, hidx'⟩ := by
      simp [PEqualNP.Outside.L_clb_254.Mono.getApprox, ws₀, List.getD_eq_getElem?_getD, hidx']
    rw [hget]
    dsimp only [initApprox]
    split_ifs with hex
    · let i := Classical.choose hex
      let j := Classical.choose (Classical.choose_spec hex)
      have hspec : (i : ℕ) < (j : ℕ) ∧ PEqualNP.Outside.L_clb_254.Mono.edgeIdx i j = idx :=
        Classical.choose_spec (Classical.choose_spec hex)
      have hij : i ≠ j := fun h => by rw [h] at hspec; exact lt_irrefl _ hspec.1
      refine ⟨by simp [hm_ge1], ?_⟩
      intro A hA
      rw [Finset.mem_singleton] at hA; subst hA
      rw [Finset.card_pair hij]
      exact ⟨le_rfl, hl⟩
    · exact ⟨Nat.zero_le _, fun _ h => nomatch h⟩
  have hpos₀ : ∀ K ∈ Pos, ∀ idx : ℕ,
      (List.ofFn (PEqualNP.Outside.L_clb_254.Mono.cliqueVec K)).getD idx false = true →
      PEqualNP.Outside.L_clb_254.Mono.approxPos (PEqualNP.Outside.L_clb_254.Mono.getApprox ws₀ idx) K = true := by
    intro K _ idx hidx
    by_cases hlt : idx < nEdges
    · have hget : PEqualNP.Outside.L_clb_254.Mono.getApprox ws₀ idx = initApprox ⟨idx, hlt⟩ := by
        simp [PEqualNP.Outside.L_clb_254.Mono.getApprox, ws₀, List.getD_eq_getElem?_getD, hlt]
      have hlt' : idx < n * (n - 1) / 2 := hlt
      have hvec : (List.ofFn (PEqualNP.Outside.L_clb_254.Mono.cliqueVec K)).getD idx false =
          PEqualNP.Outside.L_clb_254.Mono.cliqueVec K ⟨idx, hlt'⟩ := by
        simp [List.getD_eq_getElem?_getD, hlt']
      rw [hvec] at hidx
      simp only [PEqualNP.Outside.L_clb_254.Mono.cliqueVec, decide_eq_true_eq] at hidx
      rcases hidx with ⟨i₀, j₀, hij₀, hi₀K, hj₀K, heq₀⟩
      have hex : ∃ i j : Fin n, (i : ℕ) < (j : ℕ) ∧ PEqualNP.Outside.L_clb_254.Mono.edgeIdx i j = idx :=
        ⟨i₀, j₀, hij₀, heq₀⟩
      rw [hget]
      dsimp only [initApprox]
      rw [dif_pos hex]
      let i := Classical.choose hex
      let j := Classical.choose (Classical.choose_spec hex)
      have hspec : (i : ℕ) < (j : ℕ) ∧ PEqualNP.Outside.L_clb_254.Mono.edgeIdx i j = idx :=
        Classical.choose_spec (Classical.choose_spec hex)
      rcases PEqualNP.Outside.L_clb_254.Mono.tri_inj i j i₀ j₀ hspec.1 hij₀ (hspec.2.trans heq₀.symm) with ⟨rfl, rfl⟩
      simp only [PEqualNP.Outside.L_clb_254.Mono.approxPos, decide_eq_true_eq]
      refine ⟨{i, j}, Finset.mem_singleton_self _, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hi₀K
      · rw [Finset.mem_singleton] at hx'; subst hx'; exact hj₀K
    · rw [PEqualNP.Outside.L_clb_254.Mono.getD_of_ge_length _ idx (by simp; omega)] at hidx
      exact absurd hidx (by decide)
  have hneg₀ : ∀ f : Fin n → Fin c, ∀ idx : ℕ,
      PEqualNP.Outside.L_clb_254.Mono.approxNeg (PEqualNP.Outside.L_clb_254.Mono.getApprox ws₀ idx) f = true →
      (List.ofFn (PEqualNP.Outside.L_clb_254.Mono.colorVec f)).getD idx false = true := by
    intro f idx hfa
    by_cases hlt : idx < nEdges
    · have hget : PEqualNP.Outside.L_clb_254.Mono.getApprox ws₀ idx = initApprox ⟨idx, hlt⟩ := by
        simp [PEqualNP.Outside.L_clb_254.Mono.getApprox, ws₀, List.getD_eq_getElem?_getD, hlt]
      rw [hget] at hfa
      dsimp only [initApprox] at hfa
      split_ifs at hfa with hex
      · let i := Classical.choose hex
        let j := Classical.choose (Classical.choose_spec hex)
        have hspec : (i : ℕ) < (j : ℕ) ∧ PEqualNP.Outside.L_clb_254.Mono.edgeIdx i j = idx :=
          Classical.choose_spec (Classical.choose_spec hex)
        have hij : i ≠ j := fun h => by rw [h] at hspec; exact lt_irrefl _ hspec.1
        simp only [PEqualNP.Outside.L_clb_254.Mono.approxNeg, decide_eq_true_eq] at hfa
        rcases hfa with ⟨A, hA, hprop⟩
        rw [Finset.mem_singleton] at hA; subst hA
        have hne : f i ≠ f j := hprop i (Finset.mem_insert_self _ _) j
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hij
        rw [← hspec.2]
        exact (PEqualNP.Outside.L_clb_254.Mono.colorVec_getD f i j hspec.1).mpr hne
      · simp [PEqualNP.Outside.L_clb_254.Mono.approxNeg] at hfa
    · rw [PEqualNP.Outside.L_clb_254.Mono.getApprox_of_ge_length ws₀ idx (by omega)] at hfa
      simp [PEqualNP.Outside.L_clb_254.Mono.approxNeg] at hfa
  rcases PEqualNP.Outside.L_clb_254.Mono.approx_gates_induction hl hp hlc hc_pos hlk hkn
      C.gates ws₀
      (fun K => List.ofFn (PEqualNP.Outside.L_clb_254.Mono.cliqueVec K))
      (fun f => List.ofFn (PEqualNP.Outside.L_clb_254.Mono.colorVec f))
      (fun _ _ => by simp [ws₀, nEdges]) (fun _ => by simp [ws₀, nEdges])
      hval₀ hpos₀ hneg₀ hmono with
    ⟨ws, TotPos, TotNeg, hws_len, hws_val, hTP_le, hTN_le, hpos_ws, hneg_ws⟩
  let a_out := PEqualNP.Outside.L_clb_254.Mono.getApprox ws C.output
  have ha_valid : PEqualNP.Outside.L_clb_254.Mono.approxValid l m a_out := by
    by_cases hout : C.output < ws.length
    · exact hws_val C.output hout
    · dsimp only [a_out]
      rw [PEqualNP.Outside.L_clb_254.Mono.getApprox_of_ge_length ws C.output (by omega)]
      exact ⟨Nat.zero_le _, fun _ h => nomatch h⟩
  -- Helper: C.eval agrees with runGates
  have hCeval_pos : ∀ K ∈ Pos,
      (PEqualNP.Outside.L_clb_254.Mono.runGates C.gates
        (List.ofFn (PEqualNP.Outside.L_clb_254.Mono.cliqueVec K))).getD C.output false = true := by
    intro K hK
    have hKcard : K.card = k := (Finset.mem_powersetCard.mp hK).2
    exact hCpos (PEqualNP.Outside.L_clb_254.Mono.cliqueVec K)
      ⟨K, hKcard, fun i hi j hj hij => (PEqualNP.Outside.L_clb_254.Mono.cliqueVec_getD K i j hij).mpr ⟨hi, hj⟩⟩
  have hCeval_neg : ∀ f : Fin n → Fin c,
      (PEqualNP.Outside.L_clb_254.Mono.runGates C.gates
        (List.ofFn (PEqualNP.Outside.L_clb_254.Mono.colorVec f))).getD C.output false = false := by
    intro f
    exact hCneg (PEqualNP.Outside.L_clb_254.Mono.colorVec f)
      ⟨f, fun i j hij hev => (PEqualNP.Outside.L_clb_254.Mono.colorVec_getD f i j hij).mp hev⟩
  -- Check whether a_out is empty family vs nonempty/constTrue
  have hneg_contra : ∀ GoodNeg : Finset (Fin n → Fin c),
      c ^ n ≤ 2 * GoodNeg.card →
      (∀ f ∈ GoodNeg, PEqualNP.Outside.L_clb_254.Mono.approxNeg a_out f = true) → False := by
    intro GoodNeg hGN hGN_true
    have hsub : GoodNeg ⊆ TotNeg := by
      intro f hf
      by_contra hfnot
      have h1 := hneg_ws f hfnot C.output (hGN_true f hf)
      have h2 := hCeval_neg f
      rw [h1] at h2
      exact Bool.false_ne_true h2.symm
    have hcn_pos : 0 < c ^ n := Nat.pow_pos hc_pos
    have h2Q_lt : 2 * Q ^ l * m ^ 2 < 2 ^ p := by
      have hl2_le_l4 : l ^ 2 ≤ l ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      have hLlog2 : 1 ≤ Llog ^ 2 := Nat.pow_pos hLlog_pos
      have h2l2_lt_n : 2 * l ^ 2 < n := by
        calc
          2 * l ^ 2 < 16 * l ^ 2 := by have : 1 ≤ l ^ 2 := Nat.pow_pos (by omega); omega
          _ = 16 * 1 * l ^ 2 * 1 := by ring
          _ ≤ 16 * k * l ^ 4 * Llog ^ 2 :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 16 (by omega)) hl2_le_l4) hLlog2
          _ ≤ n := hDen_le_n
      have hQ16_le : Q * (16 * l ^ 4 * Llog ^ 2) ≤ n := by
        have h1 : 16 * l ^ 4 * Llog ^ 2 ≤ Den := by
          calc
            16 * l ^ 4 * Llog ^ 2 = 1 * (16 * l ^ 4 * Llog ^ 2) := (one_mul _).symm
            _ ≤ k * (16 * l ^ 4 * Llog ^ 2) := Nat.mul_le_mul_right _ (by omega)
            _ = Den := by dsimp only [Den]; ring
        exact le_trans (Nat.mul_le_mul_left Q h1) hQD_le_n
      have hn_lt_pow : n < 2 ^ Llog := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
      calc
        2 * Q ^ l * m ^ 2
            ≤ 2 * Q ^ l * (l ^ 2 * (16 * l ^ 4 * Llog ^ 2) ^ l) :=
              Nat.mul_le_mul_left _ hm_sq
        _ = 2 * l ^ 2 * (Q * (16 * l ^ 4 * Llog ^ 2)) ^ l := by rw [mul_pow]; ring
        _ ≤ 2 * l ^ 2 * n ^ l := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQ16_le l)
        _ < n * n ^ l := Nat.mul_lt_mul_of_pos_right h2l2_lt_n (Nat.pow_pos hn_pos)
        _ = n ^ (l + 1) := (pow_succ' n l).symm
        _ ≤ n ^ (4 * l) := Nat.pow_le_pow_right hn_pos (by omega)
        _ < (2 ^ Llog) ^ (4 * l) := Nat.pow_lt_pow_left hn_lt_pow (by omega)
        _ = 2 ^ p := by rw [← pow_mul]; congr 1; dsimp only [p]; ring
    have hcontra : 2 ^ p * c ^ n < 2 ^ p * c ^ n := by
      calc
        2 ^ p * c ^ n ≤ 2 ^ p * (2 * GoodNeg.card) := Nat.mul_le_mul_left _ hGN
        _ ≤ 2 ^ p * (2 * TotNeg.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
        _ = 2 * (2 ^ p * TotNeg.card) := by ring
        _ ≤ 2 * (C.gates.length * (m ^ 2 * c ^ n)) := Nat.mul_le_mul_left 2 hTN_le
        _ ≤ 2 * (Q ^ l * (m ^ 2 * c ^ n)) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (le_of_lt hCsize_lt))
        _ = (2 * Q ^ l * m ^ 2) * c ^ n := by ring
        _ < 2 ^ p * c ^ n := Nat.mul_lt_mul_of_pos_right h2Q_lt hcn_pos
    exact lt_irrefl _ hcontra
  cases ha_eq : a_out with
  | constTrue =>
    refine hneg_contra Finset.univ ?_ (fun _ _ => by rw [ha_eq]; rfl)
    rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    omega
  | family F =>
    by_cases hFne : F.Nonempty
    · rcases hFne with ⟨A, hAF⟩
      rw [ha_eq] at ha_valid
      have hAle : A.card ≤ l := (ha_valid.2 A hAF).2
      refine hneg_contra (Finset.univ.filter (fun f : Fin n → Fin c =>
          PEqualNP.Outside.L_clb_254.Mono.IsProperOn f A))
        (PEqualNP.Outside.L_clb_254.Mono.card_proper_ge_half hlc hc_pos A hAle) ?_
      intro f hf
      rw [ha_eq]
      simp only [PEqualNP.Outside.L_clb_254.Mono.approxNeg, decide_eq_true_eq]
      exact ⟨A, hAF, (Finset.mem_filter.mp hf).2⟩
    · have hFemp : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFne
      -- Positive contradiction: every K ∈ Pos must lie in TotPos!
      have hPos_sub : Pos ⊆ TotPos := by
        intro K hK
        by_contra hKnot
        have h1 := hpos_ws K hK hKnot C.output (hCeval_pos K hK)
        change PEqualNP.Outside.L_clb_254.Mono.approxPos a_out K = true at h1
        rw [ha_eq, hFemp] at h1
        simp [PEqualNP.Outside.L_clb_254.Mono.approxPos] at h1
      have hPos_card : Pos.card = n.choose k := by
        simp [Pos]
      have hchoose_pos : 0 < n.choose k := Nat.choose_pos hkn
      have hl2k_lt_n : l ^ 2 * k < n := by
        have hl2_le_l4 : l ^ 2 ≤ l ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
        have hLlog2 : 1 ≤ Llog ^ 2 := Nat.pow_pos hLlog_pos
        have hl2k_pos : 0 < l ^ 2 * k := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
        calc
          l ^ 2 * k < 16 * (l ^ 2 * k) := by omega
          _ = 16 * k * l ^ 2 * 1 := by ring
          _ ≤ 16 * k * l ^ 4 * Llog ^ 2 :=
                Nat.mul_le_mul (Nat.mul_le_mul_left (16 * k) hl2_le_l4) hLlog2
          _ ≤ n := hDen_le_n
      have hQmk_lt : Q ^ l * m ^ 2 * k ^ (l + 1) < n ^ (l + 1) := by
        calc
          Q ^ l * m ^ 2 * k ^ (l + 1)
              ≤ Q ^ l * (l ^ 2 * (16 * l ^ 4 * Llog ^ 2) ^ l) * k ^ (l + 1) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm_sq)
          _ = l ^ 2 * k * (Q * (16 * k * l ^ 4 * Llog ^ 2)) ^ l := by
                rw [pow_succ', mul_pow, mul_pow]; ring
          _ = l ^ 2 * k * (Q * Den) ^ l := rfl
          _ ≤ l ^ 2 * k * n ^ l := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQD_le_n l)
          _ < n * n ^ l := Nat.mul_lt_mul_of_pos_right hl2k_lt_n (Nat.pow_pos hn_pos)
          _ = n ^ (l + 1) := (pow_succ' n l).symm
      have hratio := PEqualNP.Outside.L_clb_254.Mono.choose_ratio_le hkn (l + 1) hlk
      have hcontra : n ^ (l + 1) * n.choose k < n ^ (l + 1) * n.choose k := by
        calc
          n ^ (l + 1) * n.choose k
              = n ^ (l + 1) * Pos.card := by rw [hPos_card]
          _ ≤ n ^ (l + 1) * TotPos.card := Nat.mul_le_mul_left _ (Finset.card_le_card hPos_sub)
          _ ≤ n ^ (l + 1) * (C.gates.length * (m ^ 2 * (n - (l + 1)).choose (k - (l + 1)))) :=
                Nat.mul_le_mul_left _ hTP_le
          _ ≤ n ^ (l + 1) * (Q ^ l * (m ^ 2 * (n - (l + 1)).choose (k - (l + 1)))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (le_of_lt hCsize_lt))
          _ = Q ^ l * m ^ 2 * (n ^ (l + 1) * (n - (l + 1)).choose (k - (l + 1))) := by ring
          _ ≤ Q ^ l * m ^ 2 * (k ^ (l + 1) * n.choose k) := Nat.mul_le_mul_left _ hratio
          _ = (Q ^ l * m ^ 2 * k ^ (l + 1)) * n.choose k := by ring
          _ < n ^ (l + 1) * n.choose k := Nat.mul_lt_mul_of_pos_right hQmk_lt hchoose_pos
      exact lt_irrefl _ hcontra

end Mono


namespace Asymp

private lemma linear_le_two_pow : ∀ a : ℕ, 7 ≤ a → 9 * (a + 1) + 2 ≤ 2 ^ a := by
  intro a ha
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases h7 : a < 7
    · have ha6 : a = 6 := by omega
      subst ha6; norm_num
    · have hih := ih (by omega)
      rw [pow_succ']
      omega

private lemma three_mul_lt_two_pow : ∀ a : ℕ, 4 ≤ a → 3 * a < 2 ^ a := by
  intro a ha
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases h4 : a < 4
    · have ha3 : a = 3 := by omega
      subst ha3; norm_num
    · have hih := ih (by omega)
      rw [pow_succ']
      omega

private theorem asymp_ineq : ∀ c : ℕ, ∃ v0 : ℕ, ∀ v : ℕ, v0 ≤ v → let m := Nat.log 2 v; let k := m ^ 2 + 1; let T := m - 9 * (Nat.log 2 m + 1); let w := v / 2 ^ T; 5 ≤ k ∧ T ≤ m ∧ 2 ≤ T ∧ v ^ c + 3 * T < (w / (16 * k ^ 3 * (Nat.log 2 w + 1) ^ 2)) ^ Nat.sqrt (k - 1) := by
  intro c
  let M0 : ℕ := 2048 * 2 ^ (c + 3)
  refine ⟨2 ^ M0, ?_⟩
  intro v hv
  dsimp only
  let m : ℕ := Nat.log 2 v
  let k : ℕ := m ^ 2 + 1
  let T : ℕ := m - 9 * (Nat.log 2 m + 1)
  let w : ℕ := v / 2 ^ T
  have hM0_ge : 16384 ≤ M0 := by
    have : 8 ≤ 2 ^ (c + 3) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (c + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp only [M0]; omega
  have hm_ge_M0 : M0 ≤ m := by
    have h1 := Nat.log_mono_right (b := 2) hv
    rwa [Nat.log_pow (by omega : 1 < 2)] at h1
  have hm_ge : 16384 ≤ m := le_trans hM0_ge hm_ge_M0
  have hv_pos : 0 < v := by
    have : 1 ≤ 2 ^ M0 := Nat.pow_pos (by omega)
    omega
  have hlogm_ge7 : 7 ≤ Nat.log 2 m := by
    have h1 := Nat.log_mono_right (b := 2) (show 2 ^ 7 ≤ m by norm_num; omega)
    rwa [Nat.log_pow (by omega : 1 < 2)] at h1
  have h9_le_m : 9 * (Nat.log 2 m + 1) + 2 ≤ m := by
    calc
      9 * (Nat.log 2 m + 1) + 2 ≤ 2 ^ Nat.log 2 m :=
        PEqualNP.Outside.L_clb_254.Asymp.linear_le_two_pow (Nat.log 2 m) hlogm_ge7
      _ ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hT_ge2 : 2 ≤ T := by dsimp only [T]; omega
  have hT_add : T + 9 * (Nat.log 2 m + 1) = m := by dsimp only [T]; omega
  have hk_ge5 : 5 ≤ k := by
    have : 4 ≤ m ^ 2 := by nlinarith
    dsimp only [k]; omega
  refine ⟨hk_ge5, Nat.sub_le _ _, hT_ge2, ?_⟩
  have hsqrt : Nat.sqrt (k - 1) = m := by
    have h1 : k - 1 = m * m := by dsimp only [k]; ring_nf; omega
    rw [h1, Nat.sqrt_eq]
  rw [hsqrt]
  -- Lower bound on w = v / 2 ^ T: m ^ 9 ≤ w
  have hm9_le_w : m ^ 9 ≤ w := by
    have h2m_le_v : 2 ^ m ≤ v := Nat.pow_log_le_self 2 (by omega)
    have hpow_split : 2 ^ T * 2 ^ (9 * (Nat.log 2 m + 1)) = 2 ^ m := by
      rw [← pow_add, hT_add]
    have h29_le_w : 2 ^ (9 * (Nat.log 2 m + 1)) ≤ w := by
      dsimp only [w]
      rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by omega : 0 < 2)), mul_comm]
      rw [hpow_split]; exact h2m_le_v
    have hm_lt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) m
    calc
      m ^ 9 ≤ (2 ^ (Nat.log 2 m + 1)) ^ 9 := Nat.pow_le_pow_left (le_of_lt hm_lt) 9
      _ = 2 ^ (9 * (Nat.log 2 m + 1)) := by rw [← pow_mul, mul_comm]
      _ ≤ w := h29_le_w
  -- Upper bound on Den = 16 * k ^ 3 * (Nat.log 2 w + 1) ^ 2 ≤ 512 * m ^ 8
  let Den : ℕ := 16 * k ^ 3 * (Nat.log 2 w + 1) ^ 2
  have hDen_pos : 0 < Den := by
    dsimp only [Den]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
  have hDen_le : Den ≤ 512 * m ^ 8 := by
    have hk_le : k ≤ 2 * m ^ 2 := by
      have : 1 ≤ m ^ 2 := Nat.pow_pos (by omega)
      dsimp only [k]; omega
    have hk3_le : k ^ 3 ≤ 8 * m ^ 6 := by
      calc
        k ^ 3 ≤ (2 * m ^ 2) ^ 3 := Nat.pow_le_pow_left hk_le 3
        _ = 8 * m ^ 6 := by ring
    have hw_le_v : w ≤ v := Nat.div_le_self v (2 ^ T)
    have hlogw_le : Nat.log 2 w + 1 ≤ 2 * m := by
      have h1 : Nat.log 2 w ≤ m := Nat.log_mono_right hw_le_v
      omega
    have hlogw2_le : (Nat.log 2 w + 1) ^ 2 ≤ 4 * m ^ 2 := by
      calc
        (Nat.log 2 w + 1) ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left hlogw_le 2
        _ = 4 * m ^ 2 := by ring
    calc
      Den = 16 * k ^ 3 * (Nat.log 2 w + 1) ^ 2 := rfl
      _ ≤ 16 * (8 * m ^ 6) * (4 * m ^ 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 16 hk3_le) hlogw2_le
      _ = 512 * m ^ 8 := by ring
  -- Lower bound on w / Den: 2 ^ (c + 3) ≤ w / Den
  have hbase_ge : 2 ^ (c + 3) ≤ w / Den := by
    rw [Nat.le_div_iff_mul_le hDen_pos]
    calc
      2 ^ (c + 3) * Den ≤ 2 ^ (c + 3) * (512 * m ^ 8) := Nat.mul_le_mul_left _ hDen_le
      _ = (512 * 2 ^ (c + 3)) * m ^ 8 := by ring
      _ ≤ m * m ^ 8 := Nat.mul_le_mul_right _ (by dsimp only [M0] at hm_ge_M0; omega)
      _ = m ^ 9 := (pow_succ' m 8).symm
      _ ≤ w := hm9_le_w
  -- Upper bound on v ^ c + 3 * T < 2 ^ ((c + 3) * m)
  have hlhs_lt : v ^ c + 3 * T < 2 ^ ((c + 3) * m) := by
    have hv_lt : v < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) v
    have hc_le_m : c ≤ m := by
      have h1 : c < 2 ^ c := Nat.lt_two_pow_self
      have h2 : 2 ^ c ≤ 2 ^ (c + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      dsimp only [M0] at hm_ge_M0
      omega
    have hvc_le : v ^ c ≤ 2 ^ ((c + 1) * m) := by
      calc
        v ^ c ≤ (2 ^ (m + 1)) ^ c := Nat.pow_le_pow_left (le_of_lt hv_lt) c
        _ = 2 ^ ((m + 1) * c) := (pow_mul 2 (m + 1) c).symm
        _ ≤ 2 ^ ((c + 1) * m) := by
              refine Nat.pow_le_pow_right (by omega) ?_
              have h1 : (m + 1) * c = c * m + c := by ring
              have h2 : (c + 1) * m = c * m + m := by ring
              omega
    have h3T_lt : 3 * T < 2 ^ ((c + 1) * m) := by
      have h1 : 3 * T ≤ 3 * m := Nat.mul_le_mul_left 3 (Nat.sub_le _ _)
      have h2 : 3 * m < 2 ^ m := PEqualNP.Outside.L_clb_254.Asymp.three_mul_lt_two_pow m (by omega)
      have h3 : 2 ^ m ≤ 2 ^ ((c + 1) * m) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        calc m = 1 * m := (one_mul m).symm
          _ ≤ (c + 1) * m := Nat.mul_le_mul_right m (by omega)
      omega
    have hpow_step : 2 ^ ((c + 1) * m) + 2 ^ ((c + 1) * m) ≤ 2 ^ ((c + 3) * m) := by
      have h1 : 2 ^ ((c + 1) * m) + 2 ^ ((c + 1) * m) = 2 ^ ((c + 1) * m + 1) := by
        rw [pow_succ]; ring
      rw [h1]
      refine Nat.pow_le_pow_right (by omega) ?_
      have h2 : (c + 3) * m = (c + 1) * m + 2 * m := by ring
      omega
    omega
  calc
    v ^ c + 3 * T < 2 ^ ((c + 3) * m) := hlhs_lt
    _ = (2 ^ (c + 3)) ^ m := pow_mul 2 (c + 3) m
    _ ≤ (w / Den) ^ m := Nat.pow_le_pow_left hbase_ge m

end Asymp

end PEqualNP.Outside.L_clb_254

theorem PEqualNP.Outside.L_clb_254 : ∀ c : ℕ, ∃ v0 : ℕ, ∀ v : ℕ, v0 ≤ v → let m := Nat.log 2 v; let k := m ^ 2 + 1; let T := m - 9 * (Nat.log 2 m + 1); ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T → (∀ x : Fin (v * (v - 1) / 2) → Bool, (C.eval (List.ofFn x) = true ↔ (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) → v ^ c < C.size := by
  intro c
  rcases PEqualNP.Outside.L_clb_254.Asymp.asymp_ineq c with ⟨v0, hv0⟩
  refine ⟨v0, ?_⟩
  intro v hv m k T C hfit hnot hC
  let w : ℕ := v / 2 ^ T
  have hasymp : 5 ≤ k ∧ T ≤ m ∧ 2 ≤ T ∧
      v ^ c + 3 * T < (w / (16 * k ^ 3 * (Nat.log 2 w + 1) ^ 2)) ^ Nat.sqrt (k - 1) := hv0 v hv
  rcases hasymp with ⟨hk5, hTm, hT2, hbound⟩
  have h2Tw_le : 2 ^ T * w ≤ v := Nat.mul_div_le v (2 ^ T)
  let B : Fin (2 ^ T) → Fin w → Fin v := fun t a =>
    ⟨t.val * w + a.val, by
      have h1 : (t.val + 1) * w ≤ 2 ^ T * w := Nat.mul_le_mul_right w t.isLt
      have h2 : t.val * w + a.val < (t.val + 1) * w := by
        rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left a.isLt _
      exact lt_of_lt_of_le h2 (le_trans h1 h2Tw_le)⟩
  have hB_vdisj : ∀ (t₁ t₂ : Fin (2 ^ T)) (a₁ a₂ : Fin w), B t₁ a₁ = B t₂ a₂ → t₁ = t₂ := by
    intro t₁ t₂ a₁ a₂ heq
    have hval : t₁.val * w + a₁.val = t₂.val * w + a₂.val := congrArg Fin.val heq
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (t₁.val + 1) * w ≤ t₂.val * w := Nat.mul_le_mul_right w hlt
      have h2 : t₁.val * w + a₁.val < (t₁.val + 1) * w := by
        rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left a₁.isLt _
      omega
    · have h1 : (t₂.val + 1) * w ≤ t₁.val * w := Nat.mul_le_mul_right w hgt
      have h2 : t₂.val * w + a₂.val < (t₂.val + 1) * w := by
        rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left a₂.isLt _
      omega
  have hBmono : ∀ t : Fin (2 ^ T), ∀ a b : Fin w, (a : ℕ) < (b : ℕ) → (B t a : ℕ) < (B t b : ℕ) := by
    intro t a b hab
    show t.val * w + a.val < t.val * w + b.val
    omega
  have hBdisj : ∀ t₁ t₂ : Fin (2 ^ T), t₁ ≠ t₂ →
      ∀ a₁ b₁ a₂ b₂ : Fin w, a₁ ≠ b₁ → B t₁ a₁ = B t₂ a₂ → B t₁ b₁ = B t₂ b₂ → False := by
    intro t₁ t₂ hne a₁ _ a₂ _ _ h1 _
    exact hne (hB_vdisj t₁ t₂ a₁ a₂ h1)
  have hBfree : ∀ t : Fin (2 ^ T), ∀ a b : Fin w, a ≠ b → ∀ S : Finset (Fin v), S.card = 1 →
      (∀ z ∈ S, ∀ d : Fin w, B t d ≠ z) →
      (∀ z ∈ S, ∃ t₁ : Fin (2 ^ T), (t₁ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B t₁ c₁ = B t a ∧ B t₁ c₂ = z)) →
      (∀ z ∈ S, ∃ t₂ : Fin (2 ^ T), (t₂ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B t₂ c₁ = B t b ∧ B t₂ c₂ = z)) →
      (∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → ∃ t₃ : Fin (2 ^ T), (t₃ : ℕ) < (t : ℕ) ∧ (∃ c₁ c₂ : Fin w, B t₃ c₁ = z₁ ∧ B t₃ c₂ = z₂)) →
      False := by
    intro t a _ _ S hScard _ hSa _ _
    rcases Finset.card_eq_one.mp hScard with ⟨z, rfl⟩
    rcases hSa z (Finset.mem_singleton_self z) with ⟨t₁, ht₁, c₁, _, hc₁, _⟩
    have ht_eq : t₁ = t := hB_vdisj t₁ t c₁ a hc₁
    subst ht_eq
    exact Nat.lt_irrefl _ ht₁
  rcases PEqualNP.Outside.L_clb_254.Red.edge_filtration_reduction
      v w (2 ^ T) k 1 C.size T B C le_rfl (by omega) le_rfl hBmono hBdisj hBfree
      hfit le_rfl hnot hC with
    ⟨M, hMmono, hMsize, hMpos, hMneg_raw⟩
  let l : ℕ := Nat.sqrt (k - 1)
  let col : ℕ := k - 1
  have hl2 : 2 ≤ l := Nat.le_sqrt.mpr (by omega)
  have hlsq : l ^ 2 ≤ k - 1 := by
    rw [sq]; exact Nat.sqrt_le (k - 1)
  have hlcol : l * (l - 1) ≤ col := by
    have h1 : l * (l - 1) ≤ l * l := Nat.mul_le_mul_left l (Nat.sub_le l 1)
    have h2 : l * l ≤ k - 1 := Nat.sqrt_le (k - 1)
    omega
  have hcolk : col < k := by omega
  have hMneg : ∀ y : Fin (w * (w - 1) / 2) → Bool,
      (∃ f : Fin w → Fin col, ∀ i j : Fin w, (i : ℕ) < (j : ℕ) →
        (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → f i ≠ f j) →
      M.eval (List.ofFn y) = false := by
    intro y ⟨f, hf⟩
    apply hMneg_raw y
    rintro ⟨K, hKcard, hKedge⟩
    have hinj : Set.InjOn f (↑K : Set (Fin w)) := by
      intro i hi j hj hfeq
      by_contra hij
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact hf i j hlt (hKedge i (Finset.mem_coe.mp hi) j (Finset.mem_coe.mp hj) hlt) hfeq
      · exact hf j i hgt (hKedge j (Finset.mem_coe.mp hj) i (Finset.mem_coe.mp hi) hgt) hfeq.symm
    have hle : K.card ≤ col := by
      calc
        K.card = (K.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin col)).card := Finset.card_le_univ _
        _ = col := by simp
    omega
  have hlb := PEqualNP.Outside.L_clb_254.Mono.gap_clique_monotone_lb w col k l M
    hl2 hlcol hcolk hMmono hMpos hMneg
  have hl4_le : l ^ 4 ≤ k ^ 2 := by
    calc
      l ^ 4 = (l ^ 2) ^ 2 := by ring
      _ ≤ k ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hden_le : 16 * k * l ^ 4 * (Nat.log 2 w + 1) ^ 2 ≤ 16 * k ^ 3 * (Nat.log 2 w + 1) ^ 2 := by
    have h1 : 16 * k * l ^ 4 ≤ 16 * k ^ 3 := by
      calc
        16 * k * l ^ 4 ≤ 16 * k * k ^ 2 := Nat.mul_le_mul_left (16 * k) hl4_le
        _ = 16 * k ^ 3 := by ring
    exact Nat.mul_le_mul_right _ h1
  have hden_pos : 0 < 16 * k * l ^ 4 * (Nat.log 2 w + 1) ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos (by omega)))
      (Nat.pow_pos (by omega))
  have hdiv_le : w / (16 * k ^ 3 * (Nat.log 2 w + 1) ^ 2) ≤
      w / (16 * k * l ^ 4 * (Nat.log 2 w + 1) ^ 2) :=
    Nat.div_le_div_left hden_le hden_pos
  have hpow_le : (w / (16 * k ^ 3 * (Nat.log 2 w + 1) ^ 2)) ^ l ≤ C.size + T + 3 :=
    le_trans (Nat.pow_le_pow_left hdiv_le l) (le_trans hlb hMsize)
  have hlt : v ^ c + 3 * T < C.size + T + 3 := lt_of_lt_of_le hbound hpow_le
  omega
