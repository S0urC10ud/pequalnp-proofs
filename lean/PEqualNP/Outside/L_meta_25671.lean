import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_25671

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

private def stepW (ws : List Bool) (g : Gate) : List Bool :=
  ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]

private lemma foldl_stepW_len (gs : List Gate) (acc : List Bool) :
    (gs.foldl stepW acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g tl ih =>
    simp only [List.foldl_cons, ih, stepW, List.length_append, List.length_cons, List.length_nil]
    omega

private lemma foldl_stepW_getD_lt (gs : List Gate) (acc : List Bool) {i : ℕ} (hi : i < acc.length) :
    (gs.foldl stepW acc).getD i false = acc.getD i false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g tl ih =>
    simp only [List.foldl_cons]
    have hlt : i < (stepW acc g).length := by
      simp only [stepW, List.length_append, List.length_singleton]; omega
    rw [ih (stepW acc g) hlt]
    simp only [stepW, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma append_gate_getD (acc : List Bool) (g : Gate) :
    (stepW acc g).getD acc.length false = g.op.eval (g.inputs.map fun i => acc.getD i false) := by
  simp only [stepW, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (le_refl acc.length), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private lemma eval_append_prefix (xs : List Bool) (gs1 gs2 : List Gate) (w : ℕ) (hw : w < xs.length + gs1.length) :
    ((gs1 ++ gs2).foldl stepW xs).getD w false = (gs1.foldl stepW xs).getD w false := by
  rw [List.foldl_append]
  exact foldl_stepW_getD_lt gs2 (gs1.foldl stepW xs) (by rw [foldl_stepW_len]; exact hw)

private lemma wires_len (C : Circuit) (xs : List Bool) :
    (C.wires xs).length = xs.length + C.gates.length :=
  foldl_stepW_len C.gates xs

private lemma wires_getD_input (C : Circuit) (xs : List Bool) {w : ℕ} (hw : w < xs.length) :
    (C.wires xs).getD w false = xs.getD w false :=
  foldl_stepW_getD_lt C.gates xs hw

private lemma wires_getD_gate (C : Circuit) (xs : List Bool) {j : ℕ} (hj : j < C.gates.length) :
    (C.wires xs).getD (xs.length + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
        ((C.gates.take j).foldl stepW xs).getD i false) := by
  have hsplit : C.gates = C.gates.take j ++ [C.gates[j]'hj] ++ C.gates.drop (j + 1) := by
    rw [List.append_assoc, List.singleton_append,
        show C.gates[j]'hj :: C.gates.drop (j + 1) = C.gates.drop j from List.getElem_cons_drop hj,
        List.take_append_drop]
  have hpre_len : ((C.gates.take j).foldl stepW xs).length = xs.length + j := by
    rw [foldl_stepW_len, List.length_take, Nat.min_eq_left (by omega)]
  have hgate : gateAt C j = C.gates[j]'hj := by
    simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [hgate]
  change (C.gates.foldl stepW xs).getD (xs.length + j) false = _
  conv_lhs => rw [hsplit]
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlt : xs.length + j < (stepW ((C.gates.take j).foldl stepW xs) (C.gates[j]'hj)).length := by
    simp only [stepW, List.length_append, List.length_singleton, hpre_len]; omega
  rw [foldl_stepW_getD_lt _ _ hlt, ← hpre_len, append_gate_getD]

private lemma wires_take_getD (C : Circuit) (xs : List Bool) {j i : ℕ} (hj : j ≤ C.gates.length) :
    ((C.gates.take j).foldl stepW xs).getD i false =
      if i < xs.length + j then (C.wires xs).getD i false else false := by
  have hlen : ((C.gates.take j).foldl stepW xs).length = xs.length + j := by
    rw [foldl_stepW_len, List.length_take, Nat.min_eq_left hj]
  by_cases hi : i < xs.length + j
  · simp only [hi, ↓reduceIte]
    have hsplit : C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
    change _ = (C.gates.foldl stepW xs).getD i false
    conv_rhs => rw [hsplit, List.foldl_append]
    rw [foldl_stepW_getD_lt (C.gates.drop j) _ (by rw [hlen]; exact hi)]
  · simp only [hi, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega : ((C.gates.take j).foldl stepW xs).length ≤ i), Option.getD_none]

-- ============================================================
-- Part 1: Upper bound construction (size = h + (if t = 0 then 4 else 5))
-- ============================================================

private def addOrChainAux (base : ℕ) (acc : List Gate) (cur : ℕ) : List ℕ → List Gate × ℕ
  | [] => (acc, cur)
  | w :: ws =>
    let nw := base + acc.length
    addOrChainAux base (acc ++ [⟨GateOp.or, [cur, w]⟩]) nw ws

private lemma addOrChainAux_spec (base : ℕ) (acc : List Gate) (cur : ℕ) (ws : List ℕ)
    (hcur : cur < base + acc.length) (hws : ∀ w ∈ ws, w < base + acc.length) :
    let res := addOrChainAux base acc cur ws
    (∃ ext : List Gate, res.1 = acc ++ ext ∧ ext.length = ws.length ∧
      ∀ g ∈ ext, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
    res.2 < base + res.1.length ∧
    ∀ (xs : List Bool), xs.length = base →
      ((res.1.foldl stepW xs).getD res.2 false = true ↔
        (acc.foldl stepW xs).getD cur false = true ∨ ∃ w ∈ ws, (acc.foldl stepW xs).getD w false = true) := by
  induction ws generalizing acc cur with
  | nil =>
    refine ⟨⟨[], by simp [addOrChainAux], rfl, fun _ h => by cases h⟩, hcur, ?_⟩
    intro xs _; simp [addOrChainAux]
  | cons w tl ih =>
    set g0 : Gate := ⟨GateOp.or, [cur, w]⟩
    set acc1 := acc ++ [g0]
    set nw := base + acc.length
    have hnw : nw < base + acc1.length := by simp [acc1, nw]
    have htl : ∀ z ∈ tl, z < base + acc1.length := by
      intro z hz; have := hws z (List.mem_cons_of_mem _ hz); simp [acc1]; omega
    obtain ⟨⟨ext1, heq1, hlen1, hm1⟩, hlt1, hev1⟩ := ih acc1 nw hnw htl
    refine ⟨⟨g0 :: ext1, ?_, by simp [hlen1], ?_⟩, hlt1, ?_⟩
    · dsimp only [addOrChainAux]
      change (addOrChainAux base acc1 nw tl).1 = _
      rw [heq1]; simp [acc1, List.append_assoc]
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hge
      · exact ⟨Or.inr (Or.inl rfl), by simp [g0]⟩
      · exact hm1 g hge
    · intro xs hxs
      have h1 := hev1 xs hxs
      simp only [addOrChainAux]
      rw [h1]
      have hacc_len : (acc.foldl stepW xs).length = base + acc.length := by rw [foldl_stepW_len, hxs]
      have hnw_val : (acc1.foldl stepW xs).getD nw false =
          ((acc.foldl stepW xs).getD cur false || (acc.foldl stepW xs).getD w false) := by
        simp only [acc1, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only [nw]
        rw [← hacc_len, append_gate_getD]
        simp only [g0, List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
      have htl_eq : ∀ z ∈ tl, (acc1.foldl stepW xs).getD z false = (acc.foldl stepW xs).getD z false := by
        intro z hz
        exact eval_append_prefix xs acc [g0] z (by rw [hxs]; exact hws z (List.mem_cons_of_mem _ hz))
      rw [hnw_val, Bool.or_eq_true]
      constructor
      · rintro ((hcur' | hw') | ⟨z, hzm, hzt⟩)
        · exact Or.inl hcur'
        · exact Or.inr ⟨w, List.mem_cons_self .., hw'⟩
        · rw [htl_eq z hzm] at hzt
          exact Or.inr ⟨z, List.mem_cons_of_mem _ hzm, hzt⟩
      · rintro (hcur' | ⟨z, hzm, hzt⟩)
        · exact Or.inl (Or.inl hcur')
        · rcases List.mem_cons.mp hzm with rfl | hztl
          · exact Or.inl (Or.inr hzt)
          · exact Or.inr ⟨z, hztl, by rw [htl_eq z hztl]; exact hzt⟩

private lemma upper_bound (h t : ℕ) :
    let n := 3 + h + t
    let need := h + (if t = 0 then 4 else 5)
    ∃ C : Circuit, FanInTwo C ∧
      (∀ i j : Fin n,
        let u := min i.val j.val
        let v := max i.val j.val
        C.eval (List.ofFn fun s : Fin n => decide (s = i ∨ s = j)) =
          decide ((u = 0 ∧ (v = 0 ∨ 3 + h ≤ v)) ∨ (u = 1 ∧ v = 2))) ∧
      C.size = need := by
  set n := 3 + h + t
  let ws : List ℕ := (List.range (h + 1)).map (fun k => k + 2)
  have hws_lt : ∀ w ∈ ws, w < n + ([] : List Gate).length := by
    intro w hw; rcases List.mem_map.mp hw with ⟨k, hk, rfl⟩
    have := List.mem_range.mp hk; simp [n]; omega
  obtain ⟨⟨ext, heq, hlen, hfan_ext⟩, hlt_w, hev_w⟩ := addOrChainAux_spec n [] 1 ws (by simp [n]; omega) hws_lt
  set res := addOrChainAux n [] 1 ws
  have hres_len : res.1.length = h + 1 := by rw [heq, List.nil_append, hlen]; simp [ws]
  have hpair_get : ∀ (i j : Fin n) (w : ℕ) (hw : w < n),
      (List.ofFn fun s : Fin n => decide (s = i ∨ s = j)).getD w false = decide (w = i.val ∨ w = j.val) := by
    intro i j w hw
    have hlt : w < (List.ofFn fun s : Fin n => decide (s = i ∨ s = j)).length := by rw [List.length_ofFn]; exact hw
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_ofFn]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro (h1 | h2)
      · exact Or.inl (congrArg Fin.val h1)
      · exact Or.inr (congrArg Fin.val h2)
    · rintro (h1 | h2)
      · exact Or.inl (Fin.ext h1)
      · exact Or.inr (Fin.ext h2)
  have hres_val : ∀ (i j : Fin n),
      (res.1.foldl stepW (List.ofFn fun s : Fin n => decide (s = i ∨ s = j))).getD res.2 false = true ↔
        (1 ≤ i.val ∧ i.val ≤ 2 + h) ∨ (1 ≤ j.val ∧ j.val ≤ 2 + h) := by
    intro i j
    set xs := List.ofFn fun s : Fin n => decide (s = i ∨ s = j)
    have hxs : xs.length = n := by simp [xs]
    rw [hev_w xs hxs]
    simp only [List.foldl_nil]
    rw [hpair_get i j 1 (by omega), decide_eq_true_eq]
    constructor
    · rintro ((h1 | h1) | ⟨w, hwm, hwt⟩)
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
      · rcases List.mem_map.mp hwm with ⟨k, hk, rfl⟩
        have hklt := List.mem_range.mp hk
        rw [hpair_get i j (k + 2) (by omega), decide_eq_true_eq] at hwt
        rcases hwt with h1 | h1
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · by_cases hi1 : i.val = 1
        · exact Or.inl (Or.inl hi1.symm)
        · refine Or.inr ⟨i.val, List.mem_map.mpr ⟨i.val - 2, List.mem_range.mpr (by omega), by omega⟩, ?_⟩
          rw [hpair_get i j i.val i.isLt, decide_eq_true_eq]; exact Or.inl rfl
      · by_cases hj1 : j.val = 1
        · exact Or.inl (Or.inr hj1.symm)
        · refine Or.inr ⟨j.val, List.mem_map.mpr ⟨j.val - 2, List.mem_range.mpr (by omega), by omega⟩, ?_⟩
          rw [hpair_get i j j.val j.isLt, decide_eq_true_eq]; exact Or.inr rfl
  -- gAnd = AND [1, 2] at n + h + 1; gNot = NOT [res.2] at n + h + 2
  set gAnd : Gate := ⟨GateOp.and, [1, 2]⟩
  set gNot : Gate := ⟨GateOp.not, [res.2]⟩
  set acc2 := res.1 ++ [gAnd, gNot]
  have hacc2_len : acc2.length = h + 3 := by simp [acc2, hres_len]
  have hacc2_fan : ∀ g ∈ acc2, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
    intro g hg; rcases List.mem_append.mp hg with h1 | h2
    · rw [heq, List.nil_append] at h1; exact hfan_ext g h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · exact ⟨Or.inl rfl, by simp [gAnd]⟩
      · exact ⟨Or.inr (Or.inr rfl), by simp [gNot]⟩
  have hval_and : ∀ (i j : Fin n),
      (acc2.foldl stepW (List.ofFn fun s : Fin n => decide (s = i ∨ s = j))).getD (n + h + 1) false = true ↔
        min i.val j.val = 1 ∧ max i.val j.val = 2 := by
    intro i j
    set xs := List.ofFn fun s : Fin n => decide (s = i ∨ s = j)
    have hxs : xs.length = n := by simp [xs]
    set ws0 := res.1.foldl stepW xs
    have hws0 : ws0.length = n + h + 1 := by rw [foldl_stepW_len, hxs, hres_len]; omega
    have h1 : (acc2.foldl stepW xs).getD (n + h + 1) false = (stepW ws0 gAnd).getD (n + h + 1) false := by
      simp only [acc2, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact foldl_stepW_getD_lt [gNot] (stepW ws0 gAnd) (by simp [stepW, hws0])
    rw [h1, ← hws0, append_gate_getD]
    have hw1 : ws0.getD 1 false = xs.getD 1 false := foldl_stepW_getD_lt res.1 xs (by omega)
    have hw2 : ws0.getD 2 false = xs.getD 2 false := foldl_stepW_getD_lt res.1 xs (by omega)
    simp only [gAnd, List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true,
      hw1, hw2, Bool.and_eq_true, xs, hpair_get i j 1 (by omega), hpair_get i j 2 (by omega), decide_eq_true_eq]
    omega
  have hval_not : ∀ (i j : Fin n),
      (acc2.foldl stepW (List.ofFn fun s : Fin n => decide (s = i ∨ s = j))).getD (n + h + 2) false = true ↔
        (i.val = 0 ∨ 3 + h ≤ i.val) ∧ (j.val = 0 ∨ 3 + h ≤ j.val) := by
    intro i j
    set xs := List.ofFn fun s : Fin n => decide (s = i ∨ s = j)
    have hxs : xs.length = n := by simp [xs]
    set ws0 := res.1.foldl stepW xs
    have hws0 : ws0.length = n + h + 1 := by rw [foldl_stepW_len, hxs, hres_len]; omega
    have hws1 : (stepW ws0 gAnd).length = n + h + 2 := by simp [stepW, hws0]
    have h1 : (acc2.foldl stepW xs).getD (n + h + 2) false = !(ws0.getD res.2 false) := by
      simp only [acc2, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (stepW (stepW ws0 gAnd) gNot).getD (n + h + 2) false = _
      rw [← hws1, append_gate_getD]
      have hres_eq : (stepW ws0 gAnd).getD res.2 false = ws0.getD res.2 false :=
        foldl_stepW_getD_lt [gAnd] ws0 (by omega)
      simp only [gNot, List.map_cons, List.map_nil, GateOp.eval, List.headD_cons, hres_eq]
    rw [h1, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hres_val i j]
    omega
  by_cases ht : t = 0
  · -- t = 0: add OR [n+h+2, n+h+1], total size h + 4
    set gOut : Gate := ⟨GateOp.or, [n + h + 2, n + h + 1]⟩
    refine ⟨⟨acc2 ++ [gOut], n + h + 3⟩, ?_, ?_, ?_⟩
    · intro g hg; rcases List.mem_append.mp hg with h1 | h2
      · exact hacc2_fan g h1
      · simp only [List.mem_singleton] at h2; subst h2; exact ⟨Or.inr (Or.inl rfl), by simp [gOut]⟩
    · intro i j
      set xs := List.ofFn fun s : Fin n => decide (s = i ∨ s = j)
      have hxs : xs.length = n := by simp [xs]
      have hlen2 : (acc2.foldl stepW xs).length = n + h + 3 := by rw [foldl_stepW_len, hxs, hacc2_len]; omega
      apply Bool.eq_iff_iff.mpr
      simp only [Circuit.eval, Circuit.wires, decide_eq_true_eq]
      change ((acc2 ++ [gOut]).foldl stepW xs).getD (n + h + 3) false = true ↔ _
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hlen2, append_gate_getD]
      simp only [gOut, List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false,
        Bool.or_eq_true, xs, hval_not i j, hval_and i j]
      have hi := i.isLt; have hj := j.isLt; omega
    · simp only [Circuit.size, List.length_append, List.length_singleton, hacc2_len, ht, ↓reduceIte]
  · -- t != 0: add AND [0, n+h+2] and OR [n+h+3, n+h+1], total size h + 5
    set gA0 : Gate := ⟨GateOp.and, [0, n + h + 2]⟩
    set gOut : Gate := ⟨GateOp.or, [n + h + 3, n + h + 1]⟩
    refine ⟨⟨acc2 ++ [gA0, gOut], n + h + 4⟩, ?_, ?_, ?_⟩
    · intro g hg; rcases List.mem_append.mp hg with h1 | h2
      · exact hacc2_fan g h1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl
        · exact ⟨Or.inl rfl, by simp [gA0]⟩
        · exact ⟨Or.inr (Or.inl rfl), by simp [gOut]⟩
    · intro i j
      set xs := List.ofFn fun s : Fin n => decide (s = i ∨ s = j)
      have hxs : xs.length = n := by simp [xs]
      set ws2 := acc2.foldl stepW xs
      have hlen2 : ws2.length = n + h + 3 := by rw [foldl_stepW_len, hxs, hacc2_len]; omega
      have hlen3 : (stepW ws2 gA0).length = n + h + 4 := by simp [stepW, hlen2]
      have hval_a0 : (stepW ws2 gA0).getD (n + h + 3) false = (xs.getD 0 false && ws2.getD (n + h + 2) false) := by
        rw [← hlen2, append_gate_getD]
        have hw0 : ws2.getD 0 false = xs.getD 0 false := foldl_stepW_getD_lt acc2 xs (by omega)
        simp only [gA0, List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true, hw0]
      have hand_eq : (stepW ws2 gA0).getD (n + h + 1) false = ws2.getD (n + h + 1) false :=
        foldl_stepW_getD_lt [gA0] ws2 (by omega)
      apply Bool.eq_iff_iff.mpr
      simp only [Circuit.eval, Circuit.wires, decide_eq_true_eq]
      change ((acc2 ++ [gA0, gOut]).foldl stepW xs).getD (n + h + 4) false = true ↔ _
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (stepW (stepW ws2 gA0) gOut).getD (n + h + 4) false = true ↔ _
      rw [← hlen3, append_gate_getD]
      simp only [gOut, List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false,
        hval_a0, hand_eq, Bool.or_eq_true, Bool.and_eq_true, ws2, xs, hpair_get i j 0 (by omega), decide_eq_true_eq,
        hval_not i j, hval_and i j]
      omega
    · simp only [Circuit.size, List.length_append, List.length_cons, List.length_nil, hacc2_len, ht, ↓reduceIte]

-- ============================================================
-- Part 2: 1-Gate Elimination when fixing input k to false
-- ============================================================

private def isEffIn (k : ℕ) (g : Gate) : Bool :=
  match g.op with
  | GateOp.not => g.inputs.head? == some k
  | _ => g.inputs.contains k

private def shiftIdx (j0 j : ℕ) : ℕ := if j < j0 then j else j - 1

-- Helper: delete gate j0 when wire (N + j0) equals a fixed wire repW (< N + j0, or = N + M for constant false)
private def delGateWire (N M j0 repW j w : ℕ) : ℕ :=
  if w < N then w
  else if w < N + j then
    if w = N + j0 then repW else N + shiftIdx j0 (w - N)
  else N + M

private def delGateCirc (N j0 repW : ℕ) (C : Circuit) : Circuit :=
  let M := C.gates.length
  let ks := (List.range M).filter (fun j => decide (j ≠ j0))
  let gs := ks.map (fun j => ⟨(gateAt C j).op, (gateAt C j).inputs.map (delGateWire N M j0 repW j)⟩)
  let out := if C.output < N then C.output
             else if C.output < N + M then
               if C.output = N + j0 then repW else N + shiftIdx j0 (C.output - N)
             else N + M
  ⟨gs, out⟩

private lemma filter_ne_length (M j0 : ℕ) (hj0 : j0 < M) :
    ((List.range M).filter (fun j => decide (j ≠ j0))).length + 1 = M := by
  have hadd : ∀ (l : List ℕ) (p : ℕ → Bool), (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
    intro l p; induction l with
    | nil => simp
    | cons a tl ih => simp only [List.filter_cons, List.length_cons]; cases p a <;> simp <;> omega
  have h1 := hadd (List.range M) (fun j => decide (j = j0))
  have h2 : (List.range M).filter (fun j => !decide (j = j0)) = (List.range M).filter (fun j => decide (j ≠ j0)) := by
    apply List.filter_congr; intro x _; simp
  have h3 : ((List.range M).filter (fun j => decide (j = j0))).length = 1 := by
    have hnd : ((List.range M).filter (fun j => decide (j = j0))).Nodup := (List.nodup_range).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    have : ((List.range M).filter (fun j => decide (j = j0))).toFinset = {j0} := by
      ext x; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => by subst h; exact ⟨hj0, rfl⟩⟩
    rw [this]; simp
  rw [h2, h3, List.length_range] at h1; omega

private lemma filter_ne_getElem (M j0 : ℕ) (hj0 : j0 < M) :
    ∀ k (hk : k < ((List.range M).filter (fun j => decide (j ≠ j0))).length),
      ((List.range M).filter (fun j => decide (j ≠ j0)))[k]'hk = if k < j0 then k else k + 1 := by
  -- Split List.range M at j0: range j0 ++ [j0] ++ map (+ (j0+1)) (range (M - j0 - 1))
  have hsplit : List.range M = List.range j0 ++ j0 :: (List.range (M - j0 - 1)).map (fun t => j0 + 1 + t) := by
    have h1 : ∀ a b, a ≤ b → List.range b = List.range a ++ (List.range (b - a)).map (fun t => a + t) := by
      intro a b hab
      induction b with
      | zero =>
        have ha : a = 0 := by omega
        subst ha; simp
      | succ b ih =>
        by_cases heq : a = b + 1
        · subst heq; simp
        · have hsub : b + 1 - a = (b - a) + 1 := by omega
          rw [List.range_succ, ih (by omega), hsub, List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
          congr 2; congr 1; omega
    have h2 := h1 (j0 + 1) M (by omega)
    rw [List.range_succ, List.append_assoc, List.singleton_append] at h2
    have : M - (j0 + 1) = M - j0 - 1 := by omega
    rw [this] at h2; exact h2
  have hf_eq : (List.range M).filter (fun j => decide (j ≠ j0)) =
      List.range j0 ++ (List.range (M - j0 - 1)).map (fun t => j0 + 1 + t) := by
    rw [hsplit, List.filter_append, List.filter_cons]
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hf1 : (List.range j0).filter (fun j => decide (j ≠ j0)) = List.range j0 := by
      rw [List.filter_eq_self]; intro x hx; rw [List.mem_range] at hx; simp; omega
    have hf2 : ((List.range (M - j0 - 1)).map (fun t => j0 + 1 + t)).filter (fun j => decide (j ≠ j0)) =
        (List.range (M - j0 - 1)).map (fun t => j0 + 1 + t) := by
      rw [List.filter_eq_self]; intro x hx; rcases List.mem_map.mp hx with ⟨t, _, rfl⟩; simp; omega
    rw [hf1, hf2]
  intro k hk
  simp only [hf_eq]
  by_cases hkj : k < j0
  · simp only [hkj, ↓reduceIte]
    rw [List.getElem_append_left (by simp [hkj]), List.getElem_range]
  · simp only [hkj, ↓reduceIte]
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_range, List.getElem_map, List.getElem_range]
    omega

private lemma delGateCirc_spec (N j0 repW : ℕ) (C : Circuit)
    (hfan : FanInTwo C) (hj0 : j0 < C.gates.length)
    (hrep_bound : repW < N + j0 ∨ repW = N + C.gates.length)
    (xs : List Bool) (hxs : xs.length = N)
    (hval_j0 : (C.wires xs).getD (N + j0) false = if repW < N + j0 then (C.wires xs).getD repW false else false) :
    let D := delGateCirc N j0 repW C
    FanInTwo D ∧ D.size + 1 = C.size ∧ D.eval xs = C.eval xs := by
  set M := C.gates.length
  set ks := (List.range M).filter (fun j => decide (j ≠ j0))
  set D := delGateCirc N j0 repW C
  have hks_len : ks.length + 1 = M := filter_ne_length M j0 hj0
  have hD_len : D.gates.length = ks.length := by simp [D, delGateCirc, ks, M]
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_map.mp hg with ⟨j, hj, rfl⟩
    have hjlt : j < M := List.mem_range.mp (List.mem_filter.mp hj).1
    have hmem : gateAt C j ∈ C.gates := by
      have : gateAt C j = C.gates[j]'hjlt := by
        simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
      rw [this]; exact List.getElem_mem hjlt
    have hf := hfan (gateAt C j) hmem
    exact ⟨hf.1, by simp [hf.2]⟩
  · simp only [Circuit.size, hD_len]; exact hks_len
  · -- Prove by strong induction on k < ks.length that D.wires at N + k = C.wires at N + ks[k]
    have hwire : ∀ k (hk : k < ks.length),
        (D.wires xs).getD (N + k) false = (C.wires xs).getD (N + ks[k]'hk) false := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        set j := ks[k]'hk
        have hj_eq : j = if k < j0 then k else k + 1 := filter_ne_getElem M j0 hj0 k hk
        have hj_lt : j < M := by split_ifs at hj_eq <;> omega
        have hD_gate : gateAt D k = ⟨(gateAt C j).op, (gateAt C j).inputs.map (delGateWire N M j0 repW j)⟩ := by
          have hk' : k < D.gates.length := by rw [hD_len]; exact hk
          simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
          simp only [D, delGateCirc, List.getElem_map]; rfl
        have hL := wires_getD_gate D xs (by rw [hD_len]; exact hk)
        have hR := wires_getD_gate C xs hj_lt
        rw [hxs] at hL hR
        rw [hL, hR, hD_gate]
        simp only [List.map_map]
        congr 1
        apply List.map_congr_left
        intro w _
        dsimp only [Function.comp]
        rw [wires_take_getD D xs (by rw [hD_len]; omega), wires_take_getD C xs (by omega), hxs]
        unfold delGateWire
        by_cases hwN : w < N
        · simp only [hwN, ↓reduceIte, show w < N + k by omega, show w < N + j by omega]
          rw [wires_getD_input D xs (by omega), wires_getD_input C xs (by omega)]
        · simp only [hwN, ↓reduceIte]
          by_cases hwj : w < N + j
          · simp only [hwj, ↓reduceIte]
            by_cases hw0 : w = N + j0
            · simp only [hw0, ↓reduceIte]
              have hkj0 : j0 ≤ k := by by_cases h1 : k < j0 <;> simp only [h1, ↓reduceIte] at hj_eq <;> omega
              rcases hrep_bound with hrl | hre
              · simp only [show repW < N + k by omega, show repW < N + j0 by omega, ↓reduceIte] at hval_j0 ⊢
                rw [hval_j0]
                by_cases hrN : repW < N
                · rw [wires_getD_input D xs (by omega), wires_getD_input C xs (by omega)]
                · set r := repW - N
                  have hr_lt_k : r < k := by omega
                  have hr_ks : r < ks.length := by omega
                  have hks_r : ks[r]'hr_ks = r := by
                    rw [filter_ne_getElem M j0 hj0 r hr_ks, if_pos (by omega)]
                  rw [show repW = N + r by omega, ih r hr_lt_k hr_ks, hks_r]
              · rw [hre, if_neg (by omega : ¬ N + M < N + k)]
                rw [hre, if_neg (by omega : ¬ N + M < N + j0)] at hval_j0
                exact hval_j0.symm
            · simp only [hw0, ↓reduceIte]
              set i := w - N
              have hi_ne : i ≠ j0 := by omega
              set r := shiftIdx j0 i
              have hr_lt_k : r < k := by
                by_cases h1 : i < j0 <;> by_cases h2 : k < j0 <;>
                  simp only [r, shiftIdx, h1, h2, ↓reduceIte] at hj_eq ⊢ <;> omega
              have hr_ks : r < ks.length := by omega
              have hks_r : ks[r]'hr_ks = i := by
                rw [filter_ne_getElem M j0 hj0 r hr_ks]
                by_cases h1 : i < j0
                · simp only [r, shiftIdx, h1, ↓reduceIte]
                · simp only [r, shiftIdx, h1, ↓reduceIte, show ¬ i - 1 < j0 by omega]; omega
              rw [if_pos (by omega : N + r < N + k), ih r hr_lt_k hr_ks, hks_r, show N + i = w by omega]
          · simp only [hwj, ↓reduceIte, show ¬ N + M < N + k by omega]
    -- Now conclude D.eval xs = C.eval xs
    have hDout : D.output =
        if C.output < N then C.output
        else if C.output < N + M then
          if C.output = N + j0 then repW else N + shiftIdx j0 (C.output - N)
        else N + M := rfl
    unfold Circuit.eval
    rw [hDout]
    by_cases hoN : C.output < N
    · simp only [hoN, ↓reduceIte]
      rw [wires_getD_input D xs (by omega), wires_getD_input C xs (by omega)]
    · simp only [hoN, ↓reduceIte]
      by_cases hoM : C.output < N + M
      · simp only [hoM, ↓reduceIte]
        by_cases ho0 : C.output = N + j0
        · simp only [ho0, ↓reduceIte]
          rcases hrep_bound with hrl | hre
          · simp only [hrl, ↓reduceIte] at hval_j0
            rw [hval_j0]
            by_cases hrN : repW < N
            · rw [wires_getD_input D xs (by omega), wires_getD_input C xs (by omega)]
            · set r := repW - N
              have hr_ks : r < ks.length := by omega
              have hks_r : ks[r]'hr_ks = r := by
                rw [filter_ne_getElem M j0 hj0 r hr_ks, if_pos (by omega)]
              rw [show repW = N + r by omega, hwire r hr_ks, hks_r]
          · rw [hre] at hval_j0 ⊢
            rw [if_neg (by omega : ¬ N + M < N + j0)] at hval_j0
            rw [hval_j0]
            have hlenD : (D.wires xs).length = N + ks.length := by rw [wires_len, hxs, hD_len]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (D.wires xs).length ≤ N + M), Option.getD_none]
        · simp only [ho0, ↓reduceIte]
          set i := C.output - N
          set r := shiftIdx j0 i
          have hr_ks : r < ks.length := by by_cases h1 : i < j0 <;> simp only [r, shiftIdx, h1, ↓reduceIte] <;> omega
          have hks_r : ks[r]'hr_ks = i := by
            rw [filter_ne_getElem M j0 hj0 r hr_ks]
            by_cases h1 : i < j0
            · simp only [r, shiftIdx, h1, ↓reduceIte]
            · simp only [r, shiftIdx, h1, ↓reduceIte, show ¬ i - 1 < j0 by omega]; omega
          rw [hwire r hr_ks, hks_r, show N + i = C.output by omega]
      · simp only [hoM, ↓reduceIte]
        have hlenD : (D.wires xs).length = N + ks.length := by rw [wires_len, hxs, hD_len]
        have hlenC : (C.wires xs).length = N + M := by rw [wires_len, hxs]
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega : (D.wires xs).length ≤ N + M),
          List.getElem?_eq_none (by omega : (C.wires xs).length ≤ C.output)]

-- Helper 2: delete gate j0 when wire (N + j0) is constant true (and C.output != N + j0)
private def foldTrueGate (N M j0 j : ℕ) (g : Gate) : Gate :=
  if j0 < j ∧ N + j0 ∈ g.inputs then
    match g.op with
    | GateOp.or => ⟨GateOp.and, []⟩
    | GateOp.and => ⟨GateOp.and, (g.inputs.filter (fun w => decide (w ≠ N + j0))).map (delGateWire N M j0 (N + M) j)⟩
    | GateOp.not =>
      if g.inputs.head? == some (N + j0) then ⟨GateOp.or, []⟩
      else ⟨GateOp.not, (g.inputs.filter (fun w => decide (w ≠ N + j0))).map (delGateWire N M j0 (N + M) j)⟩
    | _ => ⟨g.op, g.inputs.map (delGateWire N M j0 (N + M) j)⟩
  else
    ⟨g.op, g.inputs.map (delGateWire N M j0 (N + M) j)⟩

private def delTrueCirc (N j0 : ℕ) (C : Circuit) : Circuit :=
  let M := C.gates.length
  let ks := (List.range M).filter (fun j => decide (j ≠ j0))
  let gs := ks.map (fun j => foldTrueGate N M j0 j (gateAt C j))
  let out := if C.output < N then C.output
             else if C.output < N + M then N + shiftIdx j0 (C.output - N)
             else N + M
  ⟨gs, out⟩

private lemma delTrueCirc_spec (N j0 : ℕ) (C : Circuit)
    (hfan : FanInTwo C) (hj0 : j0 < C.gates.length) (hout_ne : C.output ≠ N + j0)
    (xs : List Bool) (hxs : xs.length = N)
    (hval_j0 : (C.wires xs).getD (N + j0) false = true) :
    let D := delTrueCirc N j0 C
    FanInTwo D ∧ D.size + 1 = C.size ∧ D.eval xs = C.eval xs := by
  set M := C.gates.length
  set ks := (List.range M).filter (fun j => decide (j ≠ j0))
  set D := delTrueCirc N j0 C
  have hks_len : ks.length + 1 = M := filter_ne_length M j0 hj0
  have hD_len : D.gates.length = ks.length := by simp [D, delTrueCirc, ks, M]
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_map.mp hg with ⟨j, hj, rfl⟩
    have hjlt : j < M := List.mem_range.mp (List.mem_filter.mp hj).1
    have hmem : gateAt C j ∈ C.gates := by
      have : gateAt C j = C.gates[j]'hjlt := by
        simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
      rw [this]; exact List.getElem_mem hjlt
    have hf := hfan (gateAt C j) hmem
    unfold foldTrueGate
    by_cases hc : j0 < j ∧ N + j0 ∈ (gateAt C j).inputs
    · rw [if_pos hc]
      cases hop : (gateAt C j).op with
      | and =>
        dsimp only
        exact ⟨Or.inl rfl, by simp only [List.length_map]; exact le_trans (List.length_filter_le ..) hf.2⟩
      | or => dsimp only; exact ⟨Or.inl rfl, by simp⟩
      | not =>
        dsimp only
        by_cases hh : ((gateAt C j).inputs.head? == some (N + j0)) = true
        · rw [if_pos hh]; exact ⟨Or.inr (Or.inl rfl), by simp⟩
        · rw [if_neg hh]
          exact ⟨Or.inr (Or.inr rfl), by simp only [List.length_map]; exact le_trans (List.length_filter_le ..) hf.2⟩
      | mod _ => rw [hop] at hf; rcases hf.1 with h | h | h <;> cases h
      | maj => rw [hop] at hf; rcases hf.1 with h | h | h <;> cases h
    · rw [if_neg hc]; exact ⟨hf.1, by simp [hf.2]⟩
  · simp only [Circuit.size, hD_len]; exact hks_len
  · have hwire : ∀ k (hk : k < ks.length),
        (D.wires xs).getD (N + k) false = (C.wires xs).getD (N + ks[k]'hk) false := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        set j := ks[k]'hk
        have hj_eq : j = if k < j0 then k else k + 1 := filter_ne_getElem M j0 hj0 k hk
        have hj_lt : j < M := by split_ifs at hj_eq <;> omega
        have hD_gate : gateAt D k = foldTrueGate N M j0 j (gateAt C j) := by
          have hk' : k < D.gates.length := by rw [hD_len]; exact hk
          simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
          simp only [D, delTrueCirc, List.getElem_map]; rfl
        have hL := wires_getD_gate D xs (by rw [hD_len]; exact hk)
        have hR := wires_getD_gate C xs hj_lt
        rw [hxs] at hL hR
        rw [hL, hR, hD_gate]
        have harg : ∀ w, w ≠ N + j0 →
            ((D.gates.take k).foldl stepW xs).getD (delGateWire N M j0 (N + M) j w) false =
              ((C.gates.take j).foldl stepW xs).getD w false := by
          intro w hw0
          rw [wires_take_getD D xs (by rw [hD_len]; omega), wires_take_getD C xs (by omega), hxs]
          unfold delGateWire
          by_cases hwN : w < N
          · simp only [hwN, ↓reduceIte, show w < N + k by omega, show w < N + j by omega]
            rw [wires_getD_input D xs (by omega), wires_getD_input C xs (by omega)]
          · simp only [hwN, ↓reduceIte]
            by_cases hwj : w < N + j
            · simp only [hwj, hw0, ↓reduceIte]
              set i := w - N
              have hi_ne : i ≠ j0 := by omega
              set r := shiftIdx j0 i
              have hr_lt_k : r < k := by
                by_cases h1 : i < j0 <;> by_cases h2 : k < j0 <;>
                  simp only [r, shiftIdx, h1, h2, ↓reduceIte] at hj_eq ⊢ <;> omega
              have hr_ks : r < ks.length := by omega
              have hks_r : ks[r]'hr_ks = i := by
                rw [filter_ne_getElem M j0 hj0 r hr_ks]
                by_cases h1 : i < j0
                · simp only [r, shiftIdx, h1, ↓reduceIte]
                · simp only [r, shiftIdx, h1, ↓reduceIte, show ¬ i - 1 < j0 by omega]; omega
              rw [if_pos (by omega : N + r < N + k), ih r hr_lt_k hr_ks, hks_r, show N + i = w by omega]
            · simp only [hwj, ↓reduceIte, show ¬ N + M < N + k by omega]
        unfold foldTrueGate
        by_cases hc : j0 < j ∧ N + j0 ∈ (gateAt C j).inputs
        · rw [if_pos hc]
          have htake_j0 : ((C.gates.take j).foldl stepW xs).getD (N + j0) false = true := by
            rw [wires_take_getD C xs (by omega), hxs, if_pos (by omega), hval_j0]
          have hmem : gateAt C j ∈ C.gates := by
            have : gateAt C j = C.gates[j]'hj_lt := by
              simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
            rw [this]; exact List.getElem_mem hj_lt
          have hf := hfan (gateAt C j) hmem
          cases hop : (gateAt C j).op with
          | or =>
            dsimp only
            simp only [GateOp.eval, List.all_nil, List.map_nil, id_eq]
            symm; rw [List.any_eq_true]
            exact ⟨true, List.mem_map.mpr ⟨N + j0, hc.2, htake_j0⟩, rfl⟩
          | and =>
            dsimp only
            simp only [GateOp.eval, List.map_map]
            apply Bool.eq_iff_iff.mpr
            simp only [List.all_eq_true, id_eq]
            constructor
            · intro h1 b hb
              rcases List.mem_map.mp hb with ⟨w, hw, rfl⟩
              by_cases hw0 : w = N + j0
              · subst hw0; exact htake_j0
              · have := h1 _ (List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hw, decide_eq_true hw0⟩, rfl⟩)
                dsimp only [Function.comp] at this
                rwa [harg w hw0] at this
            · intro h2 b hb
              rcases List.mem_map.mp hb with ⟨w, hwf, rfl⟩
              rw [List.mem_filter, decide_eq_true_eq] at hwf
              dsimp only [Function.comp]
              rw [harg w hwf.2]
              exact h2 _ (List.mem_map.mpr ⟨w, hwf.1, rfl⟩)
          | not =>
            dsimp only
            cases hlin : (gateAt C j).inputs with
            | nil => rw [hlin] at hc; cases hc.2
            | cons a tl =>
              by_cases ha0 : a = N + j0
              · subst ha0
                simp only [List.head?_cons, beq_self_eq_true, ↓reduceIte, GateOp.eval, List.any_nil,
                  List.map_nil, List.map_cons, List.headD_cons, htake_j0, Bool.not_true]
              · have hbeq : (some a == some (N + j0)) = false := by simp [ha0]
                simp only [List.head?_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.filter_cons,
                  decide_eq_true ha0, List.map_cons, GateOp.eval, List.headD_cons, harg a ha0]
          | mod _ => rw [hop] at hf; rcases hf.1 with h | h | h <;> cases h
          | maj => rw [hop] at hf; rcases hf.1 with h | h | h <;> cases h
        · rw [if_neg hc]
          simp only [List.map_map]
          congr 1
          apply List.map_congr_left
          intro w hw
          dsimp only [Function.comp]
          by_cases hw0 : w = N + j0
          · subst hw0
            have hle : j ≤ j0 := by by_contra hgt; exact hc ⟨by omega, hw⟩
            rw [wires_take_getD D xs (by rw [hD_len]; omega), wires_take_getD C xs (by omega), hxs]
            unfold delGateWire
            simp only [show ¬ N + j0 < N by omega, show ¬ N + j0 < N + j by omega, show ¬ N + M < N + k by omega, ↓reduceIte]
          · exact harg w hw0
    have hDout : D.output =
        if C.output < N then C.output
        else if C.output < N + M then N + shiftIdx j0 (C.output - N)
        else N + M := rfl
    unfold Circuit.eval
    rw [hDout]
    by_cases hoN : C.output < N
    · simp only [hoN, ↓reduceIte]
      rw [wires_getD_input D xs (by omega), wires_getD_input C xs (by omega)]
    · simp only [hoN, ↓reduceIte]
      by_cases hoM : C.output < N + M
      · simp only [hoM, ↓reduceIte]
        set i := C.output - N
        have hi_ne : i ≠ j0 := by omega
        set r := shiftIdx j0 i
        have hr_ks : r < ks.length := by by_cases h1 : i < j0 <;> simp only [r, shiftIdx, h1, ↓reduceIte] <;> omega
        have hks_r : ks[r]'hr_ks = i := by
          rw [filter_ne_getElem M j0 hj0 r hr_ks]
          by_cases h1 : i < j0
          · simp only [r, shiftIdx, h1, ↓reduceIte]
          · simp only [r, shiftIdx, h1, ↓reduceIte, show ¬ i - 1 < j0 by omega]; omega
        rw [hwire r hr_ks, hks_r, show N + i = C.output by omega]
      · simp only [hoM, ↓reduceIte]
        have hlenD : (D.wires xs).length = N + ks.length := by rw [wires_len, hxs, hD_len]
        have hlenC : (C.wires xs).length = N + M := by rw [wires_len, hxs]
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega : (D.wires xs).length ≤ N + M),
          List.getElem?_eq_none (by omega : (C.wires xs).length ≤ C.output)]

private lemma elimInputFalse (N k : ℕ) (hk : k < N) (C : Circuit) (hfan : FanInTwo C)
    (hout_ne : C.output ≠ k)
    (hdep : ∃ xs1 xs2 : List Bool, xs1.length = N ∧ xs2.length = N ∧
      (∀ w, w ≠ k → xs1.getD w false = xs2.getD w false) ∧ C.eval xs1 ≠ C.eval xs2)
    (hnot_true : ∃ xs0 : List Bool, xs0.length = N ∧ xs0.getD k false = false ∧ C.eval xs0 = false) :
    ∃ D : Circuit, FanInTwo D ∧ D.size + 1 = C.size ∧
      ∀ xs : List Bool, xs.length = N → xs.getD k false = false → D.eval xs = C.eval xs := by
  -- Show there exists a gate j0 < C.gates.length with isEffIn k (gateAt C j0) = true
  have hex : ∃ j0 < C.gates.length, isEffIn k (gateAt C j0) = true := by
    by_contra hnone
    push Not at hnone
    obtain ⟨xs1, xs2, hx1, hx2, hagree, hdiff⟩ := hdep
    have hwire_eq : ∀ w, w ≠ k → (C.wires xs1).getD w false = (C.wires xs2).getD w false := by
      intro w
      induction w using Nat.strongRecOn with
      | ind w ih =>
        intro hwk
        by_cases hwN : w < N
        · rw [wires_getD_input C xs1 (by omega), wires_getD_input C xs2 (by omega)]
          exact hagree w hwk
        · by_cases hwM : w < N + C.gates.length
          · set j := w - N
            have hj : j < C.gates.length := by omega
            have hno := hnone j hj
            rw [show w = xs1.length + j by omega, wires_getD_gate C xs1 hj,
                show xs1.length + j = xs2.length + j by omega, wires_getD_gate C xs2 hj]
            have hmem : gateAt C j ∈ C.gates := by
              have : gateAt C j = C.gates[j]'hj := by
                simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
              rw [this]; exact List.getElem_mem hj
            have hf := hfan (gateAt C j) hmem
            cases hop : (gateAt C j).op with
            | not =>
              unfold isEffIn at hno; rw [hop] at hno
              cases hlin : (gateAt C j).inputs with
              | nil => rfl
              | cons a tl =>
                rw [hlin] at hno
                have hak : a ≠ k := by intro h; subst h; simp at hno
                simp only [List.map_cons, GateOp.eval, List.headD_cons]
                rw [wires_take_getD C xs1 (by omega), wires_take_getD C xs2 (by omega), hx1, hx2]
                by_cases ha : a < N + j
                · simp only [ha, ↓reduceIte, ih a (by omega) hak]
                · simp only [ha, ↓reduceIte]
            | and =>
              unfold isEffIn at hno; rw [hop] at hno
              have hnk : k ∉ (gateAt C j).inputs := by intro h; exact hno (List.contains_iff_mem.mpr h)
              congr 1; apply List.map_congr_left
              intro a ha
              have hak : a ≠ k := fun h => hnk (h ▸ ha)
              rw [wires_take_getD C xs1 (by omega), wires_take_getD C xs2 (by omega), hx1, hx2]
              by_cases hlt : a < N + j
              · simp only [hlt, ↓reduceIte, ih a (by omega) hak]
              · simp only [hlt, ↓reduceIte]
            | or =>
              unfold isEffIn at hno; rw [hop] at hno
              have hnk : k ∉ (gateAt C j).inputs := by intro h; exact hno (List.contains_iff_mem.mpr h)
              congr 1; apply List.map_congr_left
              intro a ha
              have hak : a ≠ k := fun h => hnk (h ▸ ha)
              rw [wires_take_getD C xs1 (by omega), wires_take_getD C xs2 (by omega), hx1, hx2]
              by_cases hlt : a < N + j
              · simp only [hlt, ↓reduceIte, ih a (by omega) hak]
              · simp only [hlt, ↓reduceIte]
            | mod _ => rw [hop] at hf; rcases hf.1 with h | h | h <;> cases h
            | maj => rw [hop] at hf; rcases hf.1 with h | h | h <;> cases h
          · have hl1 : (C.wires xs1).length = N + C.gates.length := by rw [wires_len, hx1]
            have hl2 : (C.wires xs2).length = N + C.gates.length := by rw [wires_len, hx2]
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (by omega : (C.wires xs1).length ≤ w),
              List.getElem?_eq_none (by omega : (C.wires xs2).length ≤ w)]
    exact hdiff (hwire_eq C.output hout_ne)
  obtain ⟨j0, hj0, heff⟩ := hex
  have hmem0 : gateAt C j0 ∈ C.gates := by
    have : gateAt C j0 = C.gates[j0]'hj0 := by
      simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj0, Option.getD_some]
    rw [this]; exact List.getElem_mem hj0
  have hf0 := hfan (gateAt C j0) hmem0
  set M := C.gates.length
  cases hop : (gateAt C j0).op with
  | and =>
    -- Gate j0 evaluates to false whenever xs.getD k false = false
    have hval : ∀ xs : List Bool, xs.length = N → xs.getD k false = false →
        (C.wires xs).getD (N + j0) false = false := by
      intro xs hxs hxk
      rw [← hxs, wires_getD_gate C xs hj0, hop]
      have hkm : k ∈ (gateAt C j0).inputs := by
        unfold isEffIn at heff; rw [hop] at heff; exact List.contains_iff_mem.mp heff
      simp only [GateOp.eval, List.all_eq_false]
      refine ⟨false, List.mem_map.mpr ⟨k, hkm, ?_⟩, by decide⟩
      rw [wires_take_getD C xs (by omega), hxs, if_pos (by omega), wires_getD_input C xs (by omega), hxk]
    have hspec0 := delGateCirc_spec N j0 (N + M) C hfan hj0 (Or.inr rfl)
    obtain ⟨xs0, hxs0, hxs0k, _⟩ := hnot_true
    have h1 := hspec0 xs0 hxs0 (by rw [hval xs0 hxs0 hxs0k]; simp; omega)
    refine ⟨delGateCirc N j0 (N + M) C, h1.1, h1.2.1, fun xs hxs hxk => ?_⟩
    exact (hspec0 xs hxs (by rw [hval xs hxs hxk]; simp; omega)).2.2
  | not =>
    -- Gate j0 evaluates to true whenever xs.getD k false = false
    have hval : ∀ xs : List Bool, xs.length = N → xs.getD k false = false →
        (C.wires xs).getD (N + j0) false = true := by
      intro xs hxs hxk
      rw [← hxs, wires_getD_gate C xs hj0, hop]
      unfold isEffIn at heff; rw [hop] at heff
      cases hlin : (gateAt C j0).inputs with
      | nil => rw [hlin] at heff; simp at heff
      | cons a tl =>
        rw [hlin] at heff; simp only [List.head?_cons, beq_iff_eq, Option.some.injEq] at heff
        subst heff
        simp only [List.map_cons, GateOp.eval, List.headD_cons]
        rw [wires_take_getD C xs (by omega), hxs, if_pos (by omega), wires_getD_input C xs (by omega), hxk]; rfl
    obtain ⟨xs0, hxs0, hxs0k, hxs0f⟩ := hnot_true
    have hout_ne_j0 : C.output ≠ N + j0 := by
      intro h; rw [Circuit.eval, h, hval xs0 hxs0 hxs0k] at hxs0f; cases hxs0f
    have h1 := delTrueCirc_spec N j0 C hfan hj0 hout_ne_j0 xs0 hxs0 (hval xs0 hxs0 hxs0k)
    refine ⟨delTrueCirc N j0 C, h1.1, h1.2.1, fun xs hxs hxk => ?_⟩
    exact (delTrueCirc_spec N j0 C hfan hj0 hout_ne_j0 xs hxs (hval xs hxs hxk)).2.2
  | or =>
    -- Gate j0 has op = or and k in inputs, inputs.length <= 2
    have hkm : k ∈ (gateAt C j0).inputs := by
      unfold isEffIn at heff; rw [hop] at heff; exact List.contains_iff_mem.mp heff
    have hlen_in : (gateAt C j0).inputs.length ≤ 2 := hf0.2
    -- Either all inputs are k (or >= N + j0) -> const false, OR there is a unique other wire y < N + j0!
    have hcases : (∀ xs : List Bool, xs.length = N → xs.getD k false = false → (C.wires xs).getD (N + j0) false = false) ∨
        (∃ y < N + j0, ∀ xs : List Bool, xs.length = N → xs.getD k false = false →
          (C.wires xs).getD (N + j0) false = (C.wires xs).getD y false) := by
      cases hlin : (gateAt C j0).inputs with
      | nil => rw [hlin] at hkm; cases hkm
      | cons a tl =>
        cases tl with
        | nil =>
          rw [hlin] at hkm; simp only [List.mem_singleton] at hkm; subst hkm
          left; intro xs hxs hxk
          rw [← hxs, wires_getD_gate C xs hj0, hop, hlin]
          simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
          rw [wires_take_getD C xs (by omega), hxs, if_pos (by omega), wires_getD_input C xs (by omega), hxk]
        | cons b tl2 =>
          cases tl2 with
          | nil =>
            rw [hlin] at hkm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hkm
            rcases hkm with rfl | rfl
            · by_cases hb : b < N + j0
              · right; refine ⟨b, hb, fun xs hxs hxk => ?_⟩
                rw [← hxs, wires_getD_gate C xs hj0, hop, hlin]
                simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
                rw [wires_take_getD C xs (by omega), wires_take_getD C xs (by omega), hxs,
                    if_pos (by omega), if_pos hb, wires_getD_input C xs (by omega), hxk, Bool.false_or]
              · left; intro xs hxs hxk
                rw [← hxs, wires_getD_gate C xs hj0, hop, hlin]
                simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
                rw [wires_take_getD C xs (by omega), wires_take_getD C xs (by omega), hxs,
                    if_pos (by omega), if_neg hb, wires_getD_input C xs (by omega), hxk]; rfl
            · by_cases ha : a < N + j0
              · right; refine ⟨a, ha, fun xs hxs hxk => ?_⟩
                rw [← hxs, wires_getD_gate C xs hj0, hop, hlin]
                simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
                rw [wires_take_getD C xs (i := a) (by omega), wires_take_getD C xs (i := k) (by omega), hxs,
                    if_pos ha, if_pos (by omega), wires_getD_input C xs (w := k) (by omega), hxk, Bool.or_false]
              · left; intro xs hxs hxk
                rw [← hxs, wires_getD_gate C xs hj0, hop, hlin]
                simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
                rw [wires_take_getD C xs (i := a) (by omega), wires_take_getD C xs (i := k) (by omega), hxs,
                    if_neg ha, if_pos (by omega), wires_getD_input C xs (w := k) (by omega), hxk]; rfl
          | cons _ _ => rw [hlin] at hlen_in; simp at hlen_in
    obtain ⟨xs0, hxs0, hxs0k, _⟩ := hnot_true
    rcases hcases with hconst | ⟨y, hy, hyeq⟩
    · have h1 := delGateCirc_spec N j0 (N + M) C hfan hj0 (Or.inr rfl) xs0 hxs0 (by rw [hconst xs0 hxs0 hxs0k]; simp; omega)
      refine ⟨delGateCirc N j0 (N + M) C, h1.1, h1.2.1, fun xs hxs hxk => ?_⟩
      exact (delGateCirc_spec N j0 (N + M) C hfan hj0 (Or.inr rfl) xs hxs (by rw [hconst xs hxs hxk]; simp; omega)).2.2
    · have h1 := delGateCirc_spec N j0 y C hfan hj0 (Or.inl hy) xs0 hxs0 (by rw [hyeq xs0 hxs0 hxs0k, if_pos hy])
      refine ⟨delGateCirc N j0 y C, h1.1, h1.2.1, fun xs hxs hxk => ?_⟩
      exact (delGateCirc_spec N j0 y C hfan hj0 (Or.inl hy) xs hxs (by rw [hyeq xs hxs hxk, if_pos hy])).2.2
  | mod _ => rw [hop] at hf0; rcases hf0.1 with h | h | h <;> cases h
  | maj => rw [hop] at hf0; rcases hf0.1 with h | h | h <;> cases h

-- ============================================================
-- Part 3: Bitmask Soundness & Base Cases (t = 0: >= 4, t >= 1: >= 5)
-- ============================================================

private def boolsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * boolsToNat bs + (if b then 1 else 0)

private lemma boolsToNat_allFalse (m : ℕ) : boolsToNat (List.replicate m false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, boolsToNat, ih]

private lemma boolsToNat_allTrue (m : ℕ) : boolsToNat (List.replicate m true) = 2 ^ m - 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, boolsToNat, ↓reduceIte, ih, pow_succ]
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    omega

private lemma boolsToNat_lt (bs : List Bool) : boolsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [boolsToNat]
  | cons b tl ih =>
    simp only [boolsToNat, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

private lemma testBit_two_mul_add (x b i : ℕ) (hb : b < 2) :
    (2 * x + b).testBit (i + 1) = x.testBit i := by
  rw [Nat.testBit_succ]; congr 1; omega

private lemma boolsToNat_land (l1 l2 : List Bool) (h : l1.length = l2.length) :
    boolsToNat (List.zipWith (· && ·) l1 l2) = boolsToNat l1 &&& boolsToNat l2 := by
  induction l1 generalizing l2 with
  | nil => cases l2 with | nil => rfl | cons _ _ => simp at h
  | cons a t1 ih =>
    cases l2 with
    | nil => simp at h
    | cons b t2 =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zipWith_cons_cons, boolsToNat, ih t2 h]
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_land]
      cases i with
      | zero => cases a <;> cases b <;> simp [Nat.testBit_zero]
      | succ i =>
        have h1 : (if a then 1 else 0) < 2 := by cases a <;> decide
        have h2 : (if b then 1 else 0) < 2 := by cases b <;> decide
        have h3 : (if (a && b) then 1 else 0) < 2 := by cases a <;> cases b <;> decide
        rw [testBit_two_mul_add _ _ i h3, testBit_two_mul_add _ _ i h1, testBit_two_mul_add _ _ i h2, Nat.testBit_land]

private lemma boolsToNat_lor (l1 l2 : List Bool) (h : l1.length = l2.length) :
    boolsToNat (List.zipWith (· || ·) l1 l2) = boolsToNat l1 ||| boolsToNat l2 := by
  induction l1 generalizing l2 with
  | nil => cases l2 with | nil => rfl | cons _ _ => simp at h
  | cons a t1 ih =>
    cases l2 with
    | nil => simp at h
    | cons b t2 =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zipWith_cons_cons, boolsToNat, ih t2 h]
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_lor]
      cases i with
      | zero => cases a <;> cases b <;> simp [Nat.testBit_zero]
      | succ i =>
        have h1 : (if a then 1 else 0) < 2 := by cases a <;> decide
        have h2 : (if b then 1 else 0) < 2 := by cases b <;> decide
        have h3 : (if (a || b) then 1 else 0) < 2 := by cases a <;> cases b <;> decide
        rw [testBit_two_mul_add _ _ i h3, testBit_two_mul_add _ _ i h1, testBit_two_mul_add _ _ i h2, Nat.testBit_lor]

private lemma boolsToNat_not (l : List Bool) :
    boolsToNat (l.map (! ·)) = (2 ^ l.length - 1) ^^^ boolsToNat l := by
  induction l with
  | nil => simp [boolsToNat]
  | cons a tl ih =>
    simp only [List.map_cons, boolsToNat, List.length_cons, ih]
    have hpow : 1 ≤ 2 ^ tl.length := Nat.one_le_pow _ 2 (by omega)
    have h2 : 2 ^ (tl.length + 1) - 1 = 2 * (2 ^ tl.length - 1) + 1 := by rw [pow_succ]; omega
    rw [h2]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor]
    cases i with
    | zero => cases a <;> simp [Nat.testBit_zero]
    | succ i =>
      have h1 : (if a then 1 else 0) < 2 := by cases a <;> decide
      have h3 : (if (!a) then 1 else 0) < 2 := by cases a <;> decide
      rw [testBit_two_mul_add _ _ i h3, testBit_two_mul_add _ _ i (by omega), testBit_two_mul_add _ _ i h1, Nat.testBit_xor]

private def addUniq (x : ℕ) (xs : List ℕ) : List ℕ :=
  if xs.contains x then xs else x :: xs

private lemma mem_addUniq (x y : ℕ) (xs : List ℕ) :
    y ∈ addUniq x xs ↔ y = x ∨ y ∈ xs := by
  unfold addUniq
  by_cases hc : xs.contains x = true
  · simp only [hc, ↓reduceIte]
    have hx : x ∈ xs := List.contains_iff_mem.mp hc
    exact ⟨Or.inr, fun h => by rcases h with rfl | h; exact hx; exact h⟩
  · have hcf : xs.contains x = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.mem_cons]

private def stepPairs (av : List ℕ) : List ℕ → List ℕ → List ℕ
  | [], acc => acc
  | a :: tl, acc =>
    let acc1 := tl.foldl (fun s b => addUniq (a ||| b) (addUniq (a &&& b) s)) acc
    stepPairs av tl acc1

private def stepMasks (allm : ℕ) (av : List ℕ) : List ℕ :=
  let acc0 := addUniq allm []
  let acc1 := av.foldl (fun s a => addUniq (allm ^^^ a) s) acc0
  let acc2 := stepPairs av av acc1
  acc2.filter (fun c => !av.contains c)

private lemma mem_foldl_addUniq_sub {α : Type} (f : List ℕ → α → List ℕ)
    (hsub : ∀ s a x, x ∈ s → x ∈ f s a) (l : List α) (s : List ℕ) (x : ℕ) (hx : x ∈ s) :
    x ∈ l.foldl f s := by
  induction l generalizing s with
  | nil => exact hx
  | cons a tl ih => exact ih (f s a) (hsub s a x hx)

private lemma mem_stepPairs_sub (av l acc : List ℕ) (x : ℕ) (hx : x ∈ acc) :
    x ∈ stepPairs av l acc := by
  induction l generalizing acc with
  | nil => exact hx
  | cons a tl ih =>
    apply ih
    exact mem_foldl_addUniq_sub _ (fun s b y hy => (mem_addUniq _ _ _).mpr (Or.inr ((mem_addUniq _ _ _).mpr (Or.inr hy)))) tl acc x hx

private lemma mem_stepPairs_pair (av l acc : List ℕ) {a b : ℕ}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    (a &&& b) ∈ stepPairs av l acc ∧ (a ||| b) ∈ stepPairs av l acc := by
  induction l generalizing acc with
  | nil => cases ha
  | cons hd tl ih =>
    rcases List.mem_cons.mp ha with rfl | hat
    · rcases List.mem_cons.mp hb with rfl | hbt
      · exact absurd rfl hne
      · have h_in : ∀ (ll : List ℕ) (s : List ℕ), b ∈ ll →
            (a &&& b) ∈ ll.foldl (fun s c => addUniq (a ||| c) (addUniq (a &&& c) s)) s ∧
            (a ||| b) ∈ ll.foldl (fun s c => addUniq (a ||| c) (addUniq (a &&& c) s)) s := by
          intro ll
          induction ll with
          | nil => intro _ h; cases h
          | cons c ctl ihc =>
            intro s hbc
            rcases List.mem_cons.mp hbc with rfl | hbtl
            · simp only [List.foldl_cons]
              constructor
              · apply mem_foldl_addUniq_sub _ (fun s' d y hy => (mem_addUniq _ _ _).mpr (Or.inr ((mem_addUniq _ _ _).mpr (Or.inr hy))))
                exact (mem_addUniq (a ||| b) (a &&& b) _).mpr (Or.inr ((mem_addUniq (a &&& b) (a &&& b) _).mpr (Or.inl rfl)))
              · apply mem_foldl_addUniq_sub _ (fun s' d y hy => (mem_addUniq _ _ _).mpr (Or.inr ((mem_addUniq _ _ _).mpr (Or.inr hy))))
                exact (mem_addUniq (a ||| b) (a ||| b) _).mpr (Or.inl rfl)
            · exact ihc _ hbtl
        have ⟨h1, h2⟩ := h_in tl acc hbt
        exact ⟨mem_stepPairs_sub av tl _ _ h1, mem_stepPairs_sub av tl _ _ h2⟩
    · rcases List.mem_cons.mp hb with rfl | hbt
      · have h_in : ∀ (ll : List ℕ) (s : List ℕ), a ∈ ll →
            (b &&& a) ∈ ll.foldl (fun s c => addUniq (b ||| c) (addUniq (b &&& c) s)) s ∧
            (b ||| a) ∈ ll.foldl (fun s c => addUniq (b ||| c) (addUniq (b &&& c) s)) s := by
          intro ll
          induction ll with
          | nil => intro _ h; cases h
          | cons c ctl ihc =>
            intro s hac
            rcases List.mem_cons.mp hac with rfl | hatl
            · simp only [List.foldl_cons]
              constructor
              · apply mem_foldl_addUniq_sub _ (fun s' d y hy => (mem_addUniq _ _ _).mpr (Or.inr ((mem_addUniq _ _ _).mpr (Or.inr hy))))
                exact (mem_addUniq (b ||| a) (b &&& a) _).mpr (Or.inr ((mem_addUniq (b &&& a) (b &&& a) _).mpr (Or.inl rfl)))
              · apply mem_foldl_addUniq_sub _ (fun s' d y hy => (mem_addUniq _ _ _).mpr (Or.inr ((mem_addUniq _ _ _).mpr (Or.inr hy))))
                exact (mem_addUniq (b ||| a) (b ||| a) _).mpr (Or.inl rfl)
            · exact ihc _ hatl
        have ⟨h1, h2⟩ := h_in tl acc hat
        rw [Nat.land_comm] at h1; rw [Nat.lor_comm] at h2
        exact ⟨mem_stepPairs_sub av tl _ _ h1, mem_stepPairs_sub av tl _ _ h2⟩
      · exact ih _ hat hbt

private lemma stepMasks_complete (allm : ℕ) (av : List ℕ) (c : ℕ)
    (hc_not : c ∉ av)
    (hgen : c = allm ∨ (∃ a ∈ av, c = allm ^^^ a) ∨ (∃ a ∈ av, ∃ b ∈ av, c = a &&& b ∨ c = a ||| b)) :
    c ∈ stepMasks allm av := by
  unfold stepMasks
  rw [List.mem_filter]
  refine ⟨?_, by simp [List.contains_iff_mem, hc_not]⟩
  rcases hgen with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl | rfl⟩
  · apply mem_stepPairs_sub
    apply mem_foldl_addUniq_sub _ (fun s _ y hy => (mem_addUniq _ _ _).mpr (Or.inr hy))
    exact (mem_addUniq _ _ _).mpr (Or.inl rfl)
  · apply mem_stepPairs_sub
    have h_in : ∀ (ll : List ℕ) (s : List ℕ), a ∈ ll →
        (allm ^^^ a) ∈ ll.foldl (fun s x => addUniq (allm ^^^ x) s) s := by
      intro ll; induction ll with
      | nil => intro _ h; cases h
      | cons x tl ih =>
        intro s hax
        rcases List.mem_cons.mp hax with rfl | htl
        · exact mem_foldl_addUniq_sub _ (fun s' _ y hy => (mem_addUniq _ _ _).mpr (Or.inr hy)) tl _ _ ((mem_addUniq _ _ _).mpr (Or.inl rfl))
        · exact ih _ htl
    exact h_in av _ ha
  · by_cases hab : a = b
    · subst hab
      have : a &&& a = a := Nat.eq_of_testBit_eq (fun i => by simp)
      rw [this] at hc_not; exact absurd ha hc_not
    · exact (mem_stepPairs_pair av av _ ha hb hab).1
  · by_cases hab : a = b
    · subst hab
      have : a ||| a = a := Nat.eq_of_testBit_eq (fun i => by simp)
      rw [this] at hc_not; exact absurd ha hc_not
    · exact (mem_stepPairs_pair av av _ ha hb hab).2

private def anyPairs (f : ℕ → ℕ → Bool) : List ℕ → Bool
  | [] => false
  | a :: tl => tl.any (f a) || anyPairs f tl

private lemma anyPairs_of_ne (f : ℕ → ℕ → Bool) (hsym : ∀ a b, f a b = f b a) {l : List ℕ}
    {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) (hf : f a b = true) : anyPairs f l = true := by
  induction l with
  | nil => cases ha
  | cons x tl ih =>
    simp only [anyPairs, Bool.or_eq_true, List.any_eq_true]
    rcases List.mem_cons.mp ha with rfl | hat
    · rcases List.mem_cons.mp hb with rfl | hbt
      · exact absurd rfl hne
      · exact Or.inl ⟨b, hbt, hf⟩
    · rcases List.mem_cons.mp hb with rfl | hbt
      · exact Or.inl ⟨a, hat, by rwa [hsym]⟩
      · exact Or.inr (ih hat hbt)

private lemma anyPairs_elim (f : ℕ → ℕ → Bool) {l : List ℕ} (h : anyPairs f l = true) :
    ∃ a ∈ l, ∃ b ∈ l, f a b = true := by
  induction l with
  | nil => simp [anyPairs] at h
  | cons x tl ih =>
    simp only [anyPairs, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with ⟨b, hb, hf⟩ | hr
    · exact ⟨x, List.mem_cons_self .., b, List.mem_cons_of_mem _ hb, hf⟩
    · obtain ⟨a, ha, b, hb, hf⟩ := ih hr
      exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hf⟩

private def canHit1 (allm tgt : ℕ) (av : List ℕ) : Bool :=
  (tgt == allm) || av.any (fun a => (a == tgt) || ((allm ^^^ a) == tgt)) ||
  anyPairs (fun a b => ((a &&& b) == tgt) || ((a ||| b) == tgt)) av

private def canHit1With (allm tgt c : ℕ) (av : List ℕ) : Bool :=
  (c == tgt) || ((allm ^^^ c) == tgt) ||
  av.any (fun b => ((c &&& b) == tgt) || ((c ||| b) == tgt))

private def canHit2 (allm tgt : ℕ) (av : List ℕ) : Bool :=
  canHit1 allm tgt av ||
  canHit1With allm tgt allm av ||
  av.any (fun a => canHit1With allm tgt (allm ^^^ a) av) ||
  anyPairs (fun a b => canHit1With allm tgt (a &&& b) av || canHit1With allm tgt (a ||| b) av) av

private lemma canHit1_iff (allm tgt : ℕ) (av : List ℕ) :
    canHit1 allm tgt av = true ↔
      tgt = allm ∨ tgt ∈ av ∨ (∃ a ∈ av, allm ^^^ a = tgt) ∨
      (∃ a ∈ av, ∃ b ∈ av, a &&& b = tgt ∨ a ||| b = tgt) := by
  unfold canHit1
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
  constructor
  · rintro ((rfl | ⟨a, ha, rfl | hnot⟩) | hp)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr (Or.inl ⟨a, ha, hnot⟩))
    · obtain ⟨a, ha, b, hb, hab⟩ := anyPairs_elim _ hp
      simp only [Bool.or_eq_true, beq_iff_eq] at hab
      exact Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, hab⟩))
  · rintro (rfl | ht | ⟨a, ha, hnot⟩ | ⟨a, ha, b, hb, h1 | h1⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨tgt, ht, Or.inl rfl⟩)
    · exact Or.inl (Or.inr ⟨a, ha, Or.inr hnot⟩)
    · by_cases hab : a = b
      · subst hab; have : a &&& a = a := Nat.eq_of_testBit_eq (fun i => by simp)
        rw [this] at h1; subst h1; exact Or.inl (Or.inr ⟨a, ha, Or.inl rfl⟩)
      · right; exact anyPairs_of_ne _ (fun x y => by rw [Nat.land_comm, Nat.lor_comm]) ha hb hab (by simp [h1])
    · by_cases hab : a = b
      · subst hab; have : a ||| a = a := Nat.eq_of_testBit_eq (fun i => by simp)
        rw [this] at h1; subst h1; exact Or.inl (Or.inr ⟨a, ha, Or.inl rfl⟩)
      · right; exact anyPairs_of_ne _ (fun x y => by rw [Nat.land_comm, Nat.lor_comm]) ha hb hab (by simp [h1])

private lemma canHit1_mono (allm tgt : ℕ) {av1 av2 : List ℕ} (hsub : ∀ x ∈ av1, x ∈ av2)
    (h1 : canHit1 allm tgt av1 = true) : canHit1 allm tgt av2 = true := by
  rw [canHit1_iff] at h1 ⊢
  rcases h1 with rfl | ht | ⟨a, ha, hnot⟩ | ⟨a, ha, b, hb, hab⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (hsub _ ht))
  · exact Or.inr (Or.inr (Or.inl ⟨a, hsub _ ha, hnot⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, hsub _ ha, b, hsub _ hb, hab⟩))

private lemma canHit1With_iff (allm tgt c : ℕ) (av : List ℕ) :
    canHit1With allm tgt c av = true ↔
      c = tgt ∨ allm ^^^ c = tgt ∨ (∃ b ∈ av, c &&& b = tgt ∨ c ||| b = tgt) := by
  unfold canHit1With
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, or_assoc]

private lemma canHit1_cons_iff (allm tgt c : ℕ) (av : List ℕ) :
    canHit1 allm tgt (c :: av) = true ↔ canHit1 allm tgt av = true ∨ canHit1With allm tgt c av = true := by
  rw [canHit1_iff, canHit1_iff, canHit1With_iff]
  constructor
  · rintro (rfl | hmem | ⟨a, ha, hnot⟩ | ⟨a, ha, b, hb, hab⟩)
    · exact Or.inl (Or.inl rfl)
    · rcases List.mem_cons.mp hmem with rfl | hm
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl hm))
    · rcases List.mem_cons.mp ha with rfl | hm
      · exact Or.inr (Or.inr (Or.inl hnot))
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨a, hm, hnot⟩)))
    · rcases List.mem_cons.mp ha with rfl | hat
      · rcases List.mem_cons.mp hb with rfl | hbt
        · rcases hab with h1 | h1
          · have : b &&& b = b := Nat.eq_of_testBit_eq (fun i => by simp)
            rw [this] at h1; exact Or.inr (Or.inl h1)
          · have : b ||| b = b := Nat.eq_of_testBit_eq (fun i => by simp)
            rw [this] at h1; exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inr ⟨b, hbt, hab⟩))
      · rcases List.mem_cons.mp hb with rfl | hbt
        · refine Or.inr (Or.inr (Or.inr ⟨a, hat, ?_⟩))
          rcases hab with h1 | h1
          · exact Or.inl (by rw [Nat.land_comm]; exact h1)
          · exact Or.inr (by rw [Nat.lor_comm]; exact h1)
        · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨a, hat, b, hbt, hab⟩)))
  · rintro (h | h)
    · exact (canHit1_iff allm tgt (c :: av)).mp (canHit1_mono allm tgt (fun _ hx => List.mem_cons_of_mem _ hx) ((canHit1_iff allm tgt av).mpr h))
    · rcases h with rfl | hnot | ⟨b, hb, hab⟩
      · exact Or.inr (Or.inl (List.mem_cons_self ..))
      · exact Or.inr (Or.inr (Or.inl ⟨c, List.mem_cons_self .., hnot⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨c, List.mem_cons_self .., b, List.mem_cons_of_mem _ hb, hab⟩))

private lemma canHit2_of_step (allm tgt c : ℕ) (av : List ℕ)
    (hgen : c = allm ∨ (∃ a ∈ av, c = allm ^^^ a) ∨ (∃ a ∈ av, ∃ b ∈ av, c = a &&& b ∨ c = a ||| b))
    (h1 : canHit1 allm tgt (c :: av) = true) : canHit2 allm tgt av = true := by
  rw [canHit1_cons_iff] at h1
  unfold canHit2
  simp only [Bool.or_eq_true, List.any_eq_true]
  rcases h1 with h | hw
  · exact Or.inl (Or.inl (Or.inl h))
  · rcases hgen with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl | rfl⟩
    · exact Or.inl (Or.inl (Or.inr hw))
    · exact Or.inl (Or.inr ⟨a, ha, hw⟩)
    · by_cases hab : a = b
      · subst hab; have : a &&& a = a := Nat.eq_of_testBit_eq (fun i => by simp)
        rw [this] at hw
        have : canHit1 allm tgt (a :: av) = true := (canHit1_cons_iff allm tgt a av).mpr (Or.inr hw)
        exact Or.inl (Or.inl (Or.inl (canHit1_mono allm tgt (fun x hx => by rcases List.mem_cons.mp hx with rfl | h; exact ha; exact h) this)))
      · exact Or.inr (anyPairs_of_ne _ (fun x y => by rw [Nat.land_comm, Nat.lor_comm]) ha hb hab (by simp [hw]))
    · by_cases hab : a = b
      · subst hab; have : a ||| a = a := Nat.eq_of_testBit_eq (fun i => by simp)
        rw [this] at hw
        have : canHit1 allm tgt (a :: av) = true := (canHit1_cons_iff allm tgt a av).mpr (Or.inr hw)
        exact Or.inl (Or.inl (Or.inl (canHit1_mono allm tgt (fun x hx => by rcases List.mem_cons.mp hx with rfl | h; exact ha; exact h) this)))
      · exact Or.inr (anyPairs_of_ne _ (fun x y => by rw [Nat.land_comm, Nat.lor_comm]) ha hb hab (by simp [hw]))

private lemma canHit2_mono (allm tgt : ℕ) {av1 av2 : List ℕ} (hsub : ∀ x ∈ av1, x ∈ av2)
    (h1 : canHit2 allm tgt av1 = true) : canHit2 allm tgt av2 = true := by
  unfold canHit2 at h1
  simp only [Bool.or_eq_true, List.any_eq_true] at h1
  have hcw : ∀ c, canHit1With allm tgt c av1 = true → canHit1With allm tgt c av2 = true := by
    intro c hc; rw [canHit1With_iff] at hc ⊢
    rcases hc with h | h | ⟨b, hb, hab⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨b, hsub _ hb, hab⟩)
  rcases h1 with ((h | h) | ⟨a, ha, h⟩) | hp
  · unfold canHit2; simp only [Bool.or_eq_true]; exact Or.inl (Or.inl (Or.inl (canHit1_mono allm tgt hsub h)))
  · exact canHit2_of_step allm tgt allm av2 (Or.inl rfl) ((canHit1_cons_iff allm tgt allm av2).mpr (Or.inr (hcw allm h)))
  · exact canHit2_of_step allm tgt (allm ^^^ a) av2 (Or.inr (Or.inl ⟨a, hsub _ ha, rfl⟩))
      ((canHit1_cons_iff allm tgt _ av2).mpr (Or.inr (hcw _ h)))
  · obtain ⟨a, ha, b, hb, hab⟩ := anyPairs_elim _ hp
    simp only [Bool.or_eq_true] at hab
    rcases hab with h | h
    · exact canHit2_of_step allm tgt (a &&& b) av2 (Or.inr (Or.inr ⟨a, hsub _ ha, b, hsub _ hb, Or.inl rfl⟩))
        ((canHit1_cons_iff allm tgt _ av2).mpr (Or.inr (hcw _ h)))
    · exact canHit2_of_step allm tgt (a ||| b) av2 (Or.inr (Or.inr ⟨a, hsub _ ha, b, hsub _ hb, Or.inr rfl⟩))
        ((canHit1_cons_iff allm tgt _ av2).mpr (Or.inr (hcw _ h)))

private def reachable (allm tgt : ℕ) : ℕ → List ℕ → Bool
  | 0, av => av.contains tgt
  | 1, av => canHit1 allm tgt av
  | 2, av => canHit2 allm tgt av
  | d + 3, av => canHit2 allm tgt av || (stepMasks allm av).any (fun c => reachable allm tgt (d + 2) (c :: av))

private lemma reachable_step_up (allm tgt : ℕ) (d : ℕ) :
    ∀ av : List ℕ, reachable allm tgt d av = true → reachable allm tgt (d + 1) av = true := by
  induction d with
  | zero =>
    intro av h; simp only [reachable, List.contains_iff_mem] at h ⊢
    exact (canHit1_iff allm tgt av).mpr (Or.inr (Or.inl h))
  | succ d ih =>
    cases d with
    | zero =>
      intro av h; simp only [reachable] at h ⊢; unfold canHit2; simp [h]
    | succ d' =>
      cases d' with
      | zero =>
        intro av h; simp only [reachable, Bool.or_eq_true] at h ⊢; exact Or.inl h
      | succ d'' =>
        intro av h
        rw [reachable] at h ⊢
        simp only [Bool.or_eq_true, List.any_eq_true] at h ⊢
        rcases h with h | ⟨c, hc, hr⟩
        · exact Or.inl h
        · exact Or.inr ⟨c, hc, ih (c :: av) hr⟩

private lemma stepMasks_mem_elim (allm : ℕ) (av : List ℕ) {c : ℕ} (hc : c ∈ stepMasks allm av) :
    c = allm ∨ (∃ a ∈ av, c = allm ^^^ a) ∨ (∃ a ∈ av, ∃ b ∈ av, c = a &&& b ∨ c = a ||| b) := by
  have hmem_sp : ∀ (l acc : List ℕ) (x : ℕ), x ∈ stepPairs av l acc →
      x ∈ acc ∨ (∃ a ∈ l, ∃ b ∈ l, x = a &&& b ∨ x = a ||| b) := by
    intro l; induction l with
    | nil => intro acc x hx; exact Or.inl hx
    | cons a tl ihl =>
      intro acc x hx
      rcases ihl _ x hx with hacc | ⟨u, hu, v, hv, huv⟩
      · have hfl : ∀ (ll : List ℕ) (s : List ℕ),
            x ∈ ll.foldl (fun s b => addUniq (a ||| b) (addUniq (a &&& b) s)) s →
            x ∈ s ∨ ∃ b ∈ ll, x = a &&& b ∨ x = a ||| b := by
          intro ll; induction ll with
          | nil => intro s hx'; exact Or.inl hx'
          | cons b btl ihb =>
            intro s hx'
            rcases ihb _ hx' with hs1 | ⟨b', hb', hEq⟩
            · rw [mem_addUniq, mem_addUniq] at hs1
              rcases hs1 with rfl | rfl | hs0
              · exact Or.inr ⟨b, List.mem_cons_self .., Or.inr rfl⟩
              · exact Or.inr ⟨b, List.mem_cons_self .., Or.inl rfl⟩
              · exact Or.inl hs0
            · exact Or.inr ⟨b', List.mem_cons_of_mem _ hb', hEq⟩
        rcases hfl tl acc hacc with h0 | ⟨b, hb, hEq⟩
        · exact Or.inl h0
        · exact Or.inr ⟨a, List.mem_cons_self .., b, List.mem_cons_of_mem _ hb, hEq⟩
      · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, v, List.mem_cons_of_mem _ hv, huv⟩
  unfold stepMasks at hc
  have h1 := (List.mem_filter.mp hc).1
  rcases hmem_sp av _ c h1 with hacc1 | hpair
  · have hfl1 : ∀ (ll : List ℕ) (s : List ℕ),
        c ∈ ll.foldl (fun s a => addUniq (allm ^^^ a) s) s →
        c ∈ s ∨ ∃ a ∈ ll, c = allm ^^^ a := by
      intro ll; induction ll with
      | nil => intro s hx'; exact Or.inl hx'
      | cons a atl iha =>
        intro s hx'
        rcases iha _ hx' with hs1 | ⟨a', ha', hEq⟩
        · rw [mem_addUniq] at hs1
          rcases hs1 with rfl | hs0
          · exact Or.inr ⟨a, List.mem_cons_self .., rfl⟩
          · exact Or.inl hs0
        · exact Or.inr ⟨a', List.mem_cons_of_mem _ ha', hEq⟩
    rcases hfl1 av _ hacc1 with h0 | hnot
    · rw [mem_addUniq] at h0; rcases h0 with rfl | hnil; exact Or.inl rfl; cases hnil
    · exact Or.inr (Or.inl hnot)
  · exact Or.inr (Or.inr hpair)

private lemma reachable_mono_sub (allm tgt : ℕ) (d : ℕ) :
    ∀ av1 av2 : List ℕ, (∀ x ∈ av1, x ∈ av2) → reachable allm tgt d av1 = true → reachable allm tgt d av2 = true := by
  induction d with
  | zero =>
    intro av1 av2 hsub h1
    simp only [reachable, List.contains_iff_mem] at h1 ⊢
    exact hsub _ h1
  | succ d ih =>
    cases d with
    | zero =>
      intro av1 av2 hsub h1
      exact canHit1_mono allm tgt hsub h1
    | succ d' =>
      cases d' with
      | zero =>
        intro av1 av2 hsub h1
        exact canHit2_mono allm tgt hsub h1
      | succ d'' =>
        intro av1 av2 hsub h1
        simp only [reachable, Bool.or_eq_true, List.any_eq_true] at h1 ⊢
        rcases h1 with ht | ⟨c, hc, hrec⟩
        · exact Or.inl (canHit2_mono allm tgt hsub ht)
        · by_cases hc2 : c ∈ av2
          · have hrec2 := ih (c :: av1) av2 (fun x hx => by rcases List.mem_cons.mp hx with rfl | h; exact hc2; exact hsub x h) hrec
            have := reachable_step_up allm tgt (d'' + 2) av2 hrec2
            simp only [reachable, Bool.or_eq_true, List.any_eq_true] at this
            exact this
          · have hc_sm : c ∈ stepMasks allm av2 := by
              apply stepMasks_complete allm av2 c hc2
              rcases stepMasks_mem_elim allm av1 hc with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, hEq⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl ⟨a, hsub a ha, rfl⟩)
              · exact Or.inr (Or.inr ⟨a, hsub a ha, b, hsub b hb, hEq⟩)
            exact Or.inr ⟨c, hc_sm, ih (c :: av1) (c :: av2) (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | h; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ (hsub x h)) hrec⟩

-- Soundness of reachable for any FanInTwo circuit evaluated on m inputs of uniform length L
private lemma circuit_reachable_sound (m : ℕ) (pts : List (List Bool)) (hpts : pts.length = m)
    (L : ℕ) (hsame : ∀ xs ∈ pts, xs.length = L)
    (gs : List Gate) (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (av : List ℕ) (hinit : ∀ w : ℕ, boolsToNat (pts.map (fun xs => xs.getD w false)) ∈ av)
    (outW : ℕ) (tgt : ℕ)
    (hout : boolsToNat (pts.map (fun xs => (gs.foldl stepW xs).getD outW false)) = tgt) :
    reachable (2 ^ m - 1) tgt gs.length av = true := by
  induction gs generalizing pts L av with
  | nil =>
    simp only [List.foldl_nil] at hout
    simp only [List.length_nil, reachable, List.contains_iff_mem]
    rw [← hout]; exact hinit outW
  | cons g tl ih =>
    have hg := hfan g (List.mem_cons_self ..)
    have htl := fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')
    set pts' := pts.map (fun xs => stepW xs g)
    have hpts' : pts'.length = m := by simp [pts', hpts]
    have hsame' : ∀ xs ∈ pts', xs.length = L + 1 := by
      intro xs hxs; rcases List.mem_map.mp hxs with ⟨x, hx, rfl⟩
      simp only [stepW, List.length_append, List.length_singleton, hsame x hx]
    have h0_in : 0 ∈ av := by
      have hmap0 : pts.map (fun xs => xs.getD L false) = List.replicate m false := by
        apply List.ext_getElem (by simp [hpts]); intro i hi _
        have hxi := hsame _ (List.getElem_mem (by simp at hi; exact hi))
        simp only [List.getElem_map, List.getElem_replicate, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega : (pts[i]'(by simp at hi; exact hi)).length ≤ L), Option.getD_none]
      have := hinit L; rw [hmap0, boolsToNat_allFalse] at this; exact this
    set newM := boolsToNat (pts.map (fun xs => g.op.eval (g.inputs.map fun i => xs.getD i false)))
    have hnew_gen : newM ∈ av ∨ newM ∈ stepMasks (2 ^ m - 1) av := by
      by_cases hmem : newM ∈ av
      · exact Or.inl hmem
      · right; apply stepMasks_complete (2 ^ m - 1) av newM hmem
        have hlen_in : g.inputs.length ≤ 2 := hg.2
        have hgetM : ∀ a : ℕ, boolsToNat (pts.map (fun xs => xs.getD a false)) ∈ av := hinit
        rcases hg.1 with hop | hop | hop
        · -- AND
          cases hlin : g.inputs with
          | nil =>
            left; simp only [newM, hop, hlin, List.map_nil, GateOp.eval, List.all_nil]
            rw [show pts.map (fun _ => true) = List.replicate m true by
              apply List.ext_getElem (by simp [hpts]); intro i hi _; simp, boolsToNat_allTrue]
          | cons a t1 =>
            cases t1 with
            | nil =>
              exfalso; apply hmem
              have : newM = boolsToNat (pts.map (fun xs => xs.getD a false)) := by
                simp only [newM, hop, hlin, List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
              rw [this]; exact hgetM a
            | cons b t2 =>
              cases t2 with
              | nil =>
                right; right
                refine ⟨boolsToNat (pts.map (fun xs => xs.getD a false)), hgetM a,
                  boolsToNat (pts.map (fun xs => xs.getD b false)), hgetM b, Or.inl ?_⟩
                rw [← boolsToNat_land _ _ (by simp)]
                simp only [newM, hop, hlin, List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
                congr 1; apply List.ext_getElem (by simp); intro i hi _; simp
              | cons _ _ => rw [hlin] at hlen_in; simp at hlen_in
        · -- OR
          cases hlin : g.inputs with
          | nil =>
            exfalso; apply hmem
            have : newM = 0 := by
              simp only [newM, hop, hlin, List.map_nil, GateOp.eval, List.any_nil]
              rw [show pts.map (fun _ => false) = List.replicate m false by
                apply List.ext_getElem (by simp [hpts]); intro i hi _; simp, boolsToNat_allFalse]
            rw [this]; exact h0_in
          | cons a t1 =>
            cases t1 with
            | nil =>
              exfalso; apply hmem
              have : newM = boolsToNat (pts.map (fun xs => xs.getD a false)) := by
                simp only [newM, hop, hlin, List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
              rw [this]; exact hgetM a
            | cons b t2 =>
              cases t2 with
              | nil =>
                right; right
                refine ⟨boolsToNat (pts.map (fun xs => xs.getD a false)), hgetM a,
                  boolsToNat (pts.map (fun xs => xs.getD b false)), hgetM b, Or.inr ?_⟩
                rw [← boolsToNat_lor _ _ (by simp)]
                simp only [newM, hop, hlin, List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
                congr 1; apply List.ext_getElem (by simp); intro i hi _; simp
              | cons _ _ => rw [hlin] at hlen_in; simp at hlen_in
        · -- NOT
          rw [Set.mem_singleton_iff] at hop
          cases hlin : g.inputs with
          | nil =>
            left
            have hmap : pts.map (fun xs => g.op.eval (List.map (fun i => xs.getD i false) [])) = List.replicate m true := by
              apply List.ext_getElem (by simp [hpts]); intro i hi _
              simp only [List.getElem_map, List.getElem_replicate, hop, List.map_nil]
              rfl
            simp only [newM, hlin, hmap, boolsToNat_allTrue]
          | cons a t1 =>
            right; left
            refine ⟨boolsToNat (pts.map (fun xs => xs.getD a false)), hgetM a, ?_⟩
            have hlen_l : (pts.map (fun xs => xs.getD a false)).length = m := by simp [hpts]
            rw [← hlen_l, ← boolsToNat_not]
            have hmap : pts.map (fun xs => g.op.eval (List.map (fun i => xs.getD i false) (a :: t1))) =
                (pts.map (fun xs => xs.getD a false)).map (! ·) := by
              rw [List.map_map]; apply List.map_congr_left; intro xs _
              simp only [Function.comp, hop, List.map_cons]
              rfl
            simp only [newM, hlin, hmap]
    have hinit' : ∀ w : ℕ, boolsToNat (pts'.map (fun xs => xs.getD w false)) ∈ newM :: av := by
      intro w
      by_cases hwL : w < L
      · have hmap : pts'.map (fun xs => xs.getD w false) = pts.map (fun xs => xs.getD w false) := by
          simp only [pts', List.map_map]
          apply List.map_congr_left
          intro xs hxs; dsimp only [Function.comp]
          have hxl := hsame xs hxs
          simp only [stepW, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : w < xs.length)]
        rw [hmap]; exact List.mem_cons_of_mem _ (hinit w)
      · by_cases hwEq : w = L
        · subst hwEq
          have hmap : pts'.map (fun xs => xs.getD w false) =
              pts.map (fun xs => g.op.eval (g.inputs.map fun i => xs.getD i false)) := by
            simp only [pts', List.map_map]
            apply List.map_congr_left
            intro xs hxs; dsimp only [Function.comp]
            rw [← hsame xs hxs, append_gate_getD]
          rw [hmap]; exact List.mem_cons_self ..
        · have hmap : pts'.map (fun xs => xs.getD w false) = List.replicate m false := by
            apply List.ext_getElem (by simp [hpts']); intro i hi _
            have hxi := hsame' _ (List.getElem_mem (by simp at hi; exact hi))
            simp only [List.getElem_map, List.getElem_replicate, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (by omega : (pts'[i]'(by simp at hi; exact hi)).length ≤ w), Option.getD_none]
          rw [hmap, boolsToNat_allFalse]; exact List.mem_cons_of_mem _ h0_in
    have hout' : boolsToNat (pts'.map (fun xs => (tl.foldl stepW xs).getD outW false)) = tgt := by
      simp only [pts', List.map_map]; exact hout
    have hih := ih pts' hpts' (L + 1) hsame' htl (newM :: av) hinit' hout'
    simp only [List.length_cons]
    rcases hnew_gen with hmem | hsm
    · have hsub : ∀ x ∈ newM :: av, x ∈ av := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact hmem; exact hx'
      exact reachable_step_up (2 ^ m - 1) tgt tl.length av (reachable_mono_sub _ _ _ _ _ hsub hih)
    · cases htl_len : tl.length with
      | zero =>
        rw [htl_len] at hih
        simp only [reachable, List.contains_iff_mem, List.mem_cons] at hih
        simp only [reachable]
        rw [canHit1_iff]
        rcases hih with rfl | h
        · rcases stepMasks_mem_elim (2 ^ m - 1) av hsm with h1 | ⟨a, ha, h1⟩ | ⟨a, ha, b, hb, h1 | h1⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inl ⟨a, ha, h1.symm⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, Or.inl h1.symm⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, Or.inr h1.symm⟩))
        · exact Or.inr (Or.inl h)
      | succ d =>
        cases d with
        | zero =>
          rw [htl_len] at hih
          exact canHit2_of_step (2 ^ m - 1) tgt newM av (stepMasks_mem_elim (2 ^ m - 1) av hsm) hih
        | succ d' =>
          rw [htl_len] at hih
          simp only [reachable, Bool.or_eq_true, List.any_eq_true]
          exact Or.inr ⟨newM, hsm, hih⟩

-- Finite base case verifications via decide
private lemma base_t0_false : reachable 63 33 3 [0, 7, 42, 52] = false := by decide

private lemma stepMasks_t1_eq :
    stepMasks 255 [0, 71, 42, 52, 192] = [244, 234, 62, 32, 199, 64, 119, 4, 111, 2, 63, 203, 213, 184, 255] := by decide

private lemma base_t1_c0 : reachable 255 97 3 (244 :: [0, 71, 42, 52, 192]) = false := by decide
private lemma base_t1_c1 : reachable 255 97 3 (234 :: [0, 71, 42, 52, 192]) = false := by decide
private lemma base_t1_c2 : reachable 255 97 3 (62 :: [0, 71, 42, 52, 192]) = false := by decide
private lemma base_t1_c3 : reachable 255 97 3 (32 :: [0, 71, 42, 52, 192]) = false := by decide
private lemma base_t1_c4 : reachable 255 97 3 (199 :: [0, 71, 42, 52, 192]) = false := by decide
private lemma base_t1_c5 : reachable 255 97 3 (64 :: [0, 71, 42, 52, 192]) = false := by decide
private lemma base_t1_c6 : reachable 255 97 3 (119 :: [0, 71, 42, 52, 192]) = false := by decide
private lemma base_t1_c7 : reachable 255 97 3 (4 :: [0, 71, 42, 52, 192]) = false := by decide
private lemma base_t1_c8 : reachable 255 97 3 (111 :: [0, 71, 42, 52, 192]) = false := by decide
private lemma base_t1_c9 : reachable 255 97 3 (2 :: [0, 71, 42, 52, 192]) = false := by decide
private lemma base_t1_c10 : reachable 255 97 3 (63 :: [0, 71, 42, 52, 192]) = false := by decide
private lemma base_t1_c11 : reachable 255 97 3 (203 :: [0, 71, 42, 52, 192]) = false := by decide
private lemma base_t1_c12 : reachable 255 97 3 (213 :: [0, 71, 42, 52, 192]) = false := by decide
private lemma base_t1_c13 : reachable 255 97 3 (184 :: [0, 71, 42, 52, 192]) = false := by decide
private lemma base_t1_c14 : reachable 255 97 3 (255 :: [0, 71, 42, 52, 192]) = false := by decide

private lemma base_t1_hit2 : canHit2 255 97 [0, 71, 42, 52, 192] = false := by decide

private lemma base_t1_false : reachable 255 97 4 [0, 71, 42, 52, 192] = false := by
  rw [reachable, base_t1_hit2, stepMasks_t1_eq]
  simp only [List.any_cons, List.any_nil, Nat.reduceAdd,
    base_t1_c0, base_t1_c1, base_t1_c2, base_t1_c3, base_t1_c4, base_t1_c5, base_t1_c6, base_t1_c7,
    base_t1_c8, base_t1_c9, base_t1_c10, base_t1_c11, base_t1_c12, base_t1_c13, base_t1_c14,
    Bool.or_false, Bool.false_or]

private lemma reachable_le_of_le (allm tgt : ℕ) {d1 d2 : ℕ} (hle : d1 ≤ d2) (av : List ℕ)
    (h1 : reachable allm tgt d1 av = true) : reachable allm tgt d2 av = true := by
  induction d2 with
  | zero =>
    have hd : d1 = 0 := by omega
    subst hd; exact h1
  | succ d2 ih =>
    by_cases heq : d1 = d2 + 1
    · subst heq; exact h1
    · exact reachable_step_up allm tgt d2 av (ih (by omega))

-- ============================================================
-- Part 4: Main Lower Bound by Induction on Active Blockers
-- ============================================================

private lemma lower_bound (h t : ℕ) :
    let n := 3 + h + t
    let need := h + (if t = 0 then 4 else 5)
    ∀ C : Circuit, FanInTwo C →
      (∀ i j : Fin n,
        let u := min i.val j.val
        let v := max i.val j.val
        C.eval (List.ofFn fun s : Fin n => decide (s = i ∨ s = j)) =
          decide ((u = 0 ∧ (v = 0 ∨ 3 + h ≤ v)) ∨ (u = 1 ∧ v = 2))) →
      need ≤ C.size := by
  set n := 3 + h + t
  let pairL (i j : Fin n) : List Bool := List.ofFn fun s : Fin n => decide (s = i ∨ s = j)
  let tgtFn (i j : Fin n) : Bool :=
    let u := min i.val j.val
    let v := max i.val j.val
    decide ((u = 0 ∧ (v = 0 ∨ 3 + h ≤ v)) ∨ (u = 1 ∧ v = 2))
  have hpair_len : ∀ i j : Fin n, (pairL i j).length = n := fun i j => by simp [pairL]
  have hpair_get : ∀ (i j : Fin n) (w : ℕ),
      (pairL i j).getD w false = decide (w = i.val ∨ w = j.val) := by
    intro i j w
    by_cases hw : w < n
    · have hlt : w < (pairL i j).length := by rw [hpair_len]; exact hw
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      simp only [pairL, List.getElem_ofFn]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact ⟨fun h1 => h1.elim (fun e => Or.inl (congrArg Fin.val e)) (fun e => Or.inr (congrArg Fin.val e)),
             fun h1 => h1.elim (fun e => Or.inl (Fin.ext e)) (fun e => Or.inr (Fin.ext e))⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hpair_len]; omega), Option.getD_none]
      symm; rw [decide_eq_false_iff_not]; rintro (rfl | rfl) <;> [exact hw i.isLt; exact hw j.isLt]
  -- Active blockers induction: for any S ⊆ {s | 3 <= s < 3+h}, a FanInTwo circuit matching tgtFn
  -- on all pairs avoiding {3..2+h} \ S has size >= S.card + (if t = 0 then 4 else 5)!
  have hblock_ind : ∀ (k : ℕ) (S : Finset (Fin n)),
      S.card = k → (∀ s ∈ S, 3 ≤ s.val ∧ s.val < 3 + h) →
      ∀ C : Circuit, FanInTwo C →
        (∀ i j : Fin n, (3 ≤ i.val ∧ i.val < 3 + h → i ∈ S) → (3 ≤ j.val ∧ j.val < 3 + h → j ∈ S) →
          C.eval (pairL i j) = tgtFn i j) →
        k + (if t = 0 then 4 else 5) ≤ C.size := by
    intro k
    induction k with
    | zero =>
      intro S hcard _ C hfan hsat
      simp only [Nat.zero_add]
      set i0 : Fin n := ⟨0, by omega⟩
      set i1 : Fin n := ⟨1, by omega⟩
      set i2 : Fin n := ⟨2, by omega⟩
      have hok : ∀ x : Fin n, x.val < 3 ∨ 3 + h ≤ x.val → (3 ≤ x.val ∧ x.val < 3 + h → x ∈ S) := by
        intro x hx hbad; omega
      by_cases ht : t = 0
      · simp only [ht, ↓reduceIte]
        by_contra hlt
        have hle3 : C.gates.length ≤ 3 := by simp only [Circuit.size] at hlt; omega
        let pts : List (List Bool) :=
          [pairL i0 i0, pairL i0 i1, pairL i0 i2, pairL i1 i1, pairL i2 i2, pairL i1 i2]
        have hinit : ∀ w : ℕ, boolsToNat (pts.map (fun xs => xs.getD w false)) ∈ [0, 7, 42, 52] := by
          intro w
          simp only [pts, List.map_cons, List.map_nil, hpair_get, i0, i1, i2]
          by_cases h0 : w = 0
          · subst h0; simp [boolsToNat]
          · by_cases h1 : w = 1
            · subst h1; simp [boolsToNat]
            · by_cases h2 : w = 2
              · subst h2; simp [boolsToNat]
              · simp only [h0, h1, h2, or_self, decide_false, boolsToNat]
                exact List.mem_cons_self ..
        have hout : boolsToNat (pts.map (fun xs => (C.gates.foldl stepW xs).getD C.output false)) = 33 := by
          have heval : ∀ i j : Fin n, (i.val < 3 ∨ 3 + h ≤ i.val) → (j.val < 3 ∨ 3 + h ≤ j.val) →
              (C.gates.foldl stepW (pairL i j)).getD C.output false = tgtFn i j :=
            fun i j hi hj => hsat i j (hok i hi) (hok j hj)
          simp only [pts, List.map_cons, List.map_nil,
            heval i0 i0 (Or.inl (by simp [i0])) (Or.inl (by simp [i0])),
            heval i0 i1 (Or.inl (by simp [i0])) (Or.inl (by simp [i1])),
            heval i0 i2 (Or.inl (by simp [i0])) (Or.inl (by simp [i2])),
            heval i1 i1 (Or.inl (by simp [i1])) (Or.inl (by simp [i1])),
            heval i2 i2 (Or.inl (by simp [i2])) (Or.inl (by simp [i2])),
            heval i1 i2 (Or.inl (by simp [i1])) (Or.inl (by simp [i2]))]
          have h00 : tgtFn i0 i0 = true := by simp [tgtFn, i0]
          have h01 : tgtFn i0 i1 = false := by simp [tgtFn, i0, i1]; omega
          have h02 : tgtFn i0 i2 = false := by simp [tgtFn, i0, i2]; omega
          have h11 : tgtFn i1 i1 = false := by simp [tgtFn, i1]
          have h22 : tgtFn i2 i2 = false := by simp [tgtFn, i2]
          have h12 : tgtFn i1 i2 = true := by simp [tgtFn, i1, i2]
          rw [h00, h01, h02, h11, h22, h12]; decide
        have hr := circuit_reachable_sound 6 pts rfl n (by intro xs hxs; simp only [pts, List.mem_cons, List.not_mem_nil, or_false] at hxs; rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hpair_len ..)
          C.gates hfan [0, 7, 42, 52] hinit C.output 33 hout
        have hr3 := reachable_le_of_le 63 33 hle3 [0, 7, 42, 52] hr
        rw [base_t0_false] at hr3; cases hr3
      · simp only [ht, ↓reduceIte]
        by_contra hlt
        have hle4 : C.gates.length ≤ 4 := by simp only [Circuit.size] at hlt; omega
        set iz : Fin n := ⟨3 + h, by omega⟩
        let pts : List (List Bool) :=
          [pairL i0 i0, pairL i0 i1, pairL i0 i2, pairL i1 i1, pairL i2 i2, pairL i1 i2, pairL i0 iz, pairL iz iz]
        have hinit : ∀ w : ℕ, boolsToNat (pts.map (fun xs => xs.getD w false)) ∈ [0, 71, 42, 52, 192] := by
          intro w
          simp only [pts, List.map_cons, List.map_nil, hpair_get, i0, i1, i2, iz]
          by_cases h0 : w = 0
          · subst h0
            have hne : ¬ (0 = 3 + h) := by omega
            simp [hne, boolsToNat]
          · by_cases h1 : w = 1
            · subst h1
              have hne : ¬ (1 = 3 + h) := by omega
              simp [hne, boolsToNat]
            · by_cases h2 : w = 2
              · subst h2
                have hne : ¬ (2 = 3 + h) := by omega
                simp [hne, boolsToNat]
              · by_cases hz : w = 3 + h
                · subst hz
                  have hne0 : ¬ (3 + h = 0) := by omega
                  have hne1 : ¬ (3 + h = 1) := by omega
                  have hne2 : ¬ (3 + h = 2) := by omega
                  simp [hne0, hne1, hne2, boolsToNat]
                · simp only [h0, h1, h2, hz, or_self, decide_false, boolsToNat]
                  exact List.mem_cons_self ..
        have hout : boolsToNat (pts.map (fun xs => (C.gates.foldl stepW xs).getD C.output false)) = 97 := by
          have heval : ∀ i j : Fin n, (i.val < 3 ∨ 3 + h ≤ i.val) → (j.val < 3 ∨ 3 + h ≤ j.val) →
              (C.gates.foldl stepW (pairL i j)).getD C.output false = tgtFn i j :=
            fun i j hi hj => hsat i j (hok i hi) (hok j hj)
          simp only [pts, List.map_cons, List.map_nil,
            heval i0 i0 (Or.inl (by simp [i0])) (Or.inl (by simp [i0])),
            heval i0 i1 (Or.inl (by simp [i0])) (Or.inl (by simp [i1])),
            heval i0 i2 (Or.inl (by simp [i0])) (Or.inl (by simp [i2])),
            heval i1 i1 (Or.inl (by simp [i1])) (Or.inl (by simp [i1])),
            heval i2 i2 (Or.inl (by simp [i2])) (Or.inl (by simp [i2])),
            heval i1 i2 (Or.inl (by simp [i1])) (Or.inl (by simp [i2])),
            heval i0 iz (Or.inl (by simp [i0])) (Or.inr (by simp [iz])),
            heval iz iz (Or.inr (by simp [iz])) (Or.inr (by simp [iz]))]
          have h0z : tgtFn i0 iz = true := by simp [tgtFn, i0, iz]
          have hzz : tgtFn iz iz = false := by simp [tgtFn, iz]; omega
          have h00 : tgtFn i0 i0 = true := by simp [tgtFn, i0]
          have h01 : tgtFn i0 i1 = false := by simp [tgtFn, i0, i1]; omega
          have h02 : tgtFn i0 i2 = false := by simp [tgtFn, i0, i2]; omega
          have h11 : tgtFn i1 i1 = false := by simp [tgtFn, i1]
          have h22 : tgtFn i2 i2 = false := by simp [tgtFn, i2]
          have h12 : tgtFn i1 i2 = true := by simp [tgtFn, i1, i2]
          rw [h00, h01, h02, h11, h22, h12, h0z, hzz]; decide
        have hr := circuit_reachable_sound 8 pts rfl n (by intro xs hxs; simp only [pts, List.mem_cons, List.not_mem_nil, or_false] at hxs; rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hpair_len ..)
          C.gates hfan [0, 71, 42, 52, 192] hinit C.output 97 hout
        have hr4 := reachable_le_of_le 255 97 hle4 [0, 71, 42, 52, 192] hr
        rw [base_t1_false] at hr4; cases hr4
    | succ k ih =>
      intro S hcard hsub C hfan hsat
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨b, hb⟩ := hne
      have hb_rng := hsub b hb
      set i0 : Fin n := ⟨0, by omega⟩
      set i1 : Fin n := ⟨1, by omega⟩
      have h00 : C.eval (pairL i0 i0) = true := by
        rw [hsat i0 i0 (fun h => by simp [i0] at h) (fun h => by simp [i0] at h)]
        simp [tgtFn, i0]
      have h0b : C.eval (pairL i0 b) = false := by
        rw [hsat i0 b (fun h => by simp [i0] at h) (fun _ => hb)]
        dsimp only [tgtFn, i0]; rw [decide_eq_false_iff_not]; omega
      have h11 : C.eval (pairL i1 i1) = false := by
        rw [hsat i1 i1 (fun h => by simp [i1] at h) (fun h => by simp [i1] at h)]
        simp [tgtFn, i1]
      have hout_ne : C.output ≠ b.val := by
        intro heq
        have h1 : C.eval (pairL i0 i0) = (pairL i0 i0).getD b.val false := by
          unfold Circuit.eval; rw [heq, wires_getD_input C _ (by rw [hpair_len]; exact b.isLt)]
        rw [h00, hpair_get] at h1
        have : decide (b.val = i0.val ∨ b.val = i0.val) = false := by dsimp only [i0]; rw [decide_eq_false_iff_not]; omega
        rw [this] at h1; cases h1
      have hdep : ∃ xs1 xs2 : List Bool, xs1.length = n ∧ xs2.length = n ∧
          (∀ w, w ≠ b.val → xs1.getD w false = xs2.getD w false) ∧ C.eval xs1 ≠ C.eval xs2 := by
        refine ⟨pairL i0 i0, pairL i0 b, hpair_len .., hpair_len .., ?_, by rw [h00, h0b]; decide⟩
        intro w hwb
        rw [hpair_get, hpair_get]
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, hwb, or_false, or_self]
      have hnot_true : ∃ xs0 : List Bool, xs0.length = n ∧ xs0.getD b.val false = false ∧ C.eval xs0 = false := by
        refine ⟨pairL i1 i1, hpair_len .., ?_, h11⟩
        rw [hpair_get]; dsimp only [i1]; rw [decide_eq_false_iff_not]; omega
      obtain ⟨D, hD_fan, hD_sz, hD_eval⟩ := elimInputFalse n b.val b.isLt C hfan hout_ne hdep hnot_true
      have hS' : (S.erase b).card = k := by rw [Finset.card_erase_of_mem hb, hcard]; simp
      have hsub' : ∀ s ∈ S.erase b, 3 ≤ s.val ∧ s.val < 3 + h := fun s hs => hsub s (Finset.mem_of_mem_erase hs)
      have hD_sat : ∀ i j : Fin n, (3 ≤ i.val ∧ i.val < 3 + h → i ∈ S.erase b) →
          (3 ≤ j.val ∧ j.val < 3 + h → j ∈ S.erase b) → D.eval (pairL i j) = tgtFn i j := by
        intro i j hi hj
        have hib : i ≠ b := by intro heq; subst heq; exact (Finset.mem_erase.mp (hi hb_rng)).1 rfl
        have hjb : j ≠ b := by intro heq; subst heq; exact (Finset.mem_erase.mp (hj hb_rng)).1 rfl
        have hbf : (pairL i j).getD b.val false = false := by
          rw [hpair_get, decide_eq_false_iff_not]; rintro (h1 | h1)
          · exact hib (Fin.ext h1.symm)
          · exact hjb (Fin.ext h1.symm)
        rw [hD_eval (pairL i j) (hpair_len ..) hbf]
        exact hsat i j (fun h => Finset.mem_of_mem_erase (hi h)) (fun h => Finset.mem_of_mem_erase (hj h))
      have hih := ih (S.erase b) hS' hsub' D hD_fan hD_sat
      omega
  -- Instantiate hblock_ind with S = all blockers {s : Fin n | 3 <= s.val /\ s.val < 3 + h}
  dsimp only
  intro C hfan hsat
  set S : Finset (Fin n) := Finset.univ.filter (fun s : Fin n => 3 ≤ s.val ∧ s.val < 3 + h)
  have hS_card : S.card = h := by
    refine Finset.card_bij (fun (s : Fin n) (_ : s ∈ S) => s.val - 3) ?_ ?_ ?_ |>.trans (Finset.card_range h)
    · intro s hs; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact Finset.mem_range.mpr (by omega)
    · intro s1 hs1 s2 hs2 heq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
      exact Fin.ext (by omega)
    · intro r hr
      rw [Finset.mem_range] at hr
      refine ⟨⟨3 + r, by omega⟩, ?_, by dsimp only; omega⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  exact hblock_ind h S hS_card (fun s hs => (Finset.mem_filter.mp hs).2) C hfan (fun i j _ _ => hsat i j)

private lemma main_proof :
∀ (h t : Nat),
  let n := 3 + h + t
  let need := h + (if t = 0 then 4 else 5)
  let fits := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.FanInTwo C ∧ ∀ i j : Fin n,
      let u := min i.val j.val
      let v := max i.val j.val
      C.eval (List.ofFn fun s : Fin n => decide (s = i ∨ s = j)) =
        decide ((u = 0 ∧ (v = 0 ∨ 3+h ≤ v)) ∨ (u = 1 ∧ v = 2))
  (∃ C, fits C ∧ C.size = need) ∧ (∀ C, fits C → need ≤ C.size) := by
  intro h t
  constructor
  · obtain ⟨C, hfan, hev, hsz⟩ := upper_bound h t
    exact ⟨C, ⟨hfan, hev⟩, hsz⟩
  · rintro C ⟨hfan, hev⟩
    exact lower_bound h t C hfan hev

end PEqualNP.Outside.L_meta_25671

theorem PEqualNP.Outside.L_meta_25671 : ∀ (h t : Nat),
  let n := 3 + h + t
  let need := h + (if t = 0 then 4 else 5)
  let fits := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.FanInTwo C ∧ ∀ i j : Fin n,
      let u := min i.val j.val
      let v := max i.val j.val
      C.eval (List.ofFn fun s : Fin n => decide (s = i ∨ s = j)) =
        decide ((u = 0 ∧ (v = 0 ∨ 3+h ≤ v)) ∨ (u = 1 ∧ v = 2))
  (∃ C, fits C ∧ C.size = need) ∧ (∀ C, fits C → need ≤ C.size) := PEqualNP.Outside.L_meta_25671.main_proof

