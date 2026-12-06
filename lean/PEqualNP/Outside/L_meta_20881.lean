import PEqualNP.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace PEqualNP.Outside.L_meta_20881

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

private def stepWireRO (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private lemma foldl_stepWireRO_len (gs : List Gate) (acc : List Bool) :
    (gs.foldl stepWireRO acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, stepWireRO, List.length_append, List.length_cons, List.length_nil]
    omega

private lemma foldl_stepWireRO_getD_lt (gs : List Gate) (acc : List Bool) {i : ℕ}
    (hi : i < acc.length) :
    (gs.foldl stepWireRO acc).getD i false = acc.getD i false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (stepWireRO acc g).length := by
      simp only [stepWireRO, List.length_append, List.length_singleton]; omega
    rw [ih (stepWireRO acc g) hlt]
    simp only [stepWireRO, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma wires_getD_input_ro (F : Circuit) {m : ℕ} (x : Fin m → Bool) (i : Fin m) :
    (F.wires (List.ofFn x)).getD i.val false = x i := by
  change (F.gates.foldl stepWireRO (List.ofFn x)).getD i.val false = x i
  have hi : i.val < (List.ofFn x).length := by simp
  rw [foldl_stepWireRO_getD_lt F.gates (List.ofFn x) hi]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, dite_true, Option.getD_some]

private lemma wires_getD_gate_ro (F : Circuit) {m : ℕ} (x : Fin m → Bool)
    (hback : ReadsBack m F) {j : ℕ} (hj : j < F.size) :
    (F.wires (List.ofFn x)).getD (m + j) false =
      (gateAt F j).op.eval ((gateAt F j).inputs.map fun i => (F.wires (List.ofFn x)).getD i false) := by
  have hgen : ∀ (gs : List Gate) (acc : List Bool) (k : ℕ), k < gs.length →
      (∀ i ∈ (gs.getD k ⟨GateOp.or, []⟩).inputs, i < acc.length + k) →
      (gs.foldl stepWireRO acc).getD (acc.length + k) false =
        (gs.getD k ⟨GateOp.or, []⟩).op.eval
          ((gs.getD k ⟨GateOp.or, []⟩).inputs.map fun i => (gs.foldl stepWireRO acc).getD i false) := by
    intro gs
    induction gs with
    | nil => intro _ k hk; simp at hk
    | cons hd tl ih =>
      intro acc k hk hbk
      simp only [List.foldl_cons]
      cases k with
      | zero =>
        simp only [Nat.add_zero] at hbk ⊢
        have hgd : (hd :: tl).getD 0 ⟨GateOp.or, []⟩ = hd := rfl
        rw [hgd] at hbk ⊢
        set acc1 := stepWireRO acc hd
        have hlt : acc.length < acc1.length := by
          simp only [acc1, stepWireRO, List.length_append, List.length_singleton]; omega
        rw [foldl_stepWireRO_getD_lt tl acc1 hlt]
        have hhd : acc1.getD acc.length false = hd.op.eval (hd.inputs.map fun i => acc.getD i false) := by
          simp only [acc1, stepWireRO, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (le_refl acc.length), Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
        rw [hhd]
        congr 1
        apply List.map_congr_left
        intro i hi
        have hilt : i < acc.length := hbk i hi
        rw [foldl_stepWireRO_getD_lt tl acc1 (by omega)]
        simp only [acc1, stepWireRO, List.getD_eq_getElem?_getD, List.getElem?_append_left hilt]
      | succ k' =>
        have hk' : k' < tl.length := by simp only [List.length_cons] at hk; omega
        set acc1 := stepWireRO acc hd
        have hlen1 : acc1.length = acc.length + 1 := by
          simp only [acc1, stepWireRO, List.length_append, List.length_singleton]
        have hidx : acc.length + (k' + 1) = acc1.length + k' := by omega
        have hgd : (hd :: tl).getD (k' + 1) ⟨GateOp.or, []⟩ = tl.getD k' ⟨GateOp.or, []⟩ := rfl
        rw [hgd] at hbk ⊢
        rw [hidx]
        exact ih acc1 k' hk' (fun i hi => by have := hbk i hi; omega)
  have hlen : (List.ofFn x).length = m := by simp
  have h := hgen F.gates (List.ofFn x) j hj (fun i hi => by rw [hlen]; exact hback j hj i hi)
  unfold stepWireRO at h
  simpa [hlen, gateAt, Circuit.wires] using h

private def subWires (m : ℕ) (F : Circuit) (hback : ReadsBack m F) : ℕ → Finset ℕ
  | w =>
    if h : m ≤ w ∧ w - m < F.size then
      let ins := (gateAt F (w - m)).inputs
      insert w (ins.attach.foldl (fun acc a =>
        if ha : a.1 < w then acc ∪ subWires m F hback a.1 else acc) ∅)
    else {w}
termination_by w => w

private lemma mem_subWires_self (m : ℕ) (F : Circuit) (hback : ReadsBack m F) (w : ℕ) :
    w ∈ subWires m F hback w := by
  rw [subWires]
  split_ifs
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_singleton_self _

private lemma subWires_le (m : ℕ) (F : Circuit) (hback : ReadsBack m F) :
    ∀ w u, u ∈ subWires m F hback w → u ≤ w := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro u hu
    rw [subWires] at hu
    split_ifs at hu with h
    · rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact le_refl _
      · have hfold : ∀ (l : List {a : ℕ // a ∈ (gateAt F (w - m)).inputs}) (acc : Finset ℕ),
            (∀ z ∈ acc, z < w) →
            ∀ z ∈ l.foldl (fun acc a =>
              if ha : a.1 < w then acc ∪ subWires m F hback a.1 else acc) acc, z < w := by
          intro l
          induction l with
          | nil => intro acc hacc z hz; exact hacc z hz
          | cons a l ihl =>
            intro acc hacc z hz
            simp only [List.foldl_cons] at hz
            apply ihl _ _ z hz
            intro y hy
            split_ifs at hy with ha
            · rcases Finset.mem_union.mp hy with hy1 | hy2
              · exact hacc y hy1
              · exact lt_of_le_of_lt (ih a.1 ha y hy2) ha
            · exact hacc y hy
        exact le_of_lt (hfold _ ∅ (fun _ hz => by simp at hz) u hu')
    · rw [Finset.mem_singleton] at hu; omega

private lemma subWires_gate_eq (m : ℕ) (F : Circuit) (hback : ReadsBack m F)
    {j a b : ℕ} (hj : j < F.size) (hin : (gateAt F j).inputs = [a, b]) :
    subWires m F hback (m + j) = insert (m + j) (subWires m F hback a ∪ subWires m F hback b) := by
  have ha : a < m + j := hback j hj a (by rw [hin]; simp)
  have hb : b < m + j := hback j hj b (by rw [hin]; simp)
  rw [subWires]
  have hcond : m ≤ m + j ∧ m + j - m < F.size := ⟨by omega, by omega⟩
  rw [dif_pos hcond, Nat.add_sub_cancel_left]
  dsimp only
  congr 1
  have hfold_eq : ∀ (l : List ℕ) (hl : ∀ x ∈ l, x < m + j) (acc : Finset ℕ),
      l.attach.foldl (fun acc x =>
        if hx : x.1 < m + j then acc ∪ subWires m F hback x.1 else acc) acc =
      l.foldl (fun acc x => acc ∪ subWires m F hback x) acc := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro hl acc
      simp only [List.attach_cons, List.foldl_cons]
      have hx : x < m + j := hl x List.mem_cons_self
      rw [dif_pos hx]
      have hmap : ∀ (ys : List {y : ℕ // y ∈ xs}) (f : {y : ℕ // y ∈ xs} → {y : ℕ // y ∈ x :: xs}),
          (∀ y, (f y).1 = y.1) → ∀ init,
          (ys.map f).foldl (fun acc z =>
            if hz : z.1 < m + j then acc ∪ subWires m F hback z.1 else acc) init =
          ys.foldl (fun acc z =>
            if hz : z.1 < m + j then acc ∪ subWires m F hback z.1 else acc) init := by
        intro ys f hf
        induction ys with
        | nil => intro _; rfl
        | cons y ys ihy =>
          intro init
          simp only [List.map_cons, List.foldl_cons, hf y]
          exact ihy _
      rw [hmap xs.attach _ (fun _ => rfl)]
      exact ih (fun y hy => hl y (List.mem_cons_of_mem x hy)) _
  have h1 := hfold_eq (gateAt F j).inputs (fun x hx => hback j hj x hx) ∅
  rw [h1, hin]
  simp

private lemma subWires_has_reader (m : ℕ) (F : Circuit) (hback : ReadsBack m F)
    (hbin : ∀ j < F.size, (gateAt F j).inputs.length = 2) :
    ∀ w u, u ∈ subWires m F hback w → u ≠ w →
      ∃ j < F.size, m + j ∈ subWires m F hback w ∧ u ∈ (gateAt F j).inputs := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro u hu hne
    by_cases hcond : m ≤ w ∧ w - m < F.size
    · set j := w - m
      have hj : j < F.size := hcond.2
      have hweq : m + j = w := by omega
      have hlen : (gateAt F j).inputs.length = 2 := hbin j hj
      cases hin : (gateAt F j).inputs with
      | nil => rw [hin] at hlen; simp at hlen
      | cons a rest =>
        cases rest with
        | nil => rw [hin] at hlen; simp at hlen
        | cons b rest2 =>
          cases rest2 with
          | cons c rest3 => rw [hin] at hlen; simp at hlen
          | nil =>
            have hsw := subWires_gate_eq m F hback hj hin
            rw [hweq] at hsw
            rw [hsw] at hu
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact absurd rfl hne
            · have ha_lt : a < w := by rw [← hweq]; exact hback j hj a (by rw [hin]; simp)
              have hb_lt : b < w := by rw [← hweq]; exact hback j hj b (by rw [hin]; simp)
              rcases Finset.mem_union.mp hu' with hua | hub
              · by_cases heqa : u = a
                · subst heqa
                  refine ⟨j, hj, ?_, by rw [hin]; simp⟩
                  rw [hweq]; exact mem_subWires_self m F hback w
                · rcases ih a ha_lt u hua heqa with ⟨k, hk, hmk, huk⟩
                  refine ⟨k, hk, ?_, huk⟩
                  rw [hsw]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hmk)
              · by_cases heqb : u = b
                · subst heqb
                  refine ⟨j, hj, ?_, by rw [hin]; simp⟩
                  rw [hweq]; exact mem_subWires_self m F hback w
                · rcases ih b hb_lt u hub heqb with ⟨k, hk, hmk, huk⟩
                  refine ⟨k, hk, ?_, huk⟩
                  rw [hsw]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hmk)
    · rw [subWires, dif_neg hcond, Finset.mem_singleton] at hu
      exact absurd hu hne

private lemma readsIn_ge_two_of_two_gates (F : Circuit) {j1 j2 w : ℕ}
    (h1 : j1 < F.size) (h2 : j2 < F.size) (hne : j1 ≠ j2)
    (hw1 : w ∈ (gateAt F j1).inputs) (hw2 : w ∈ (gateAt F j2).inputs) :
    2 ≤ readsIn F (Finset.range F.size) w := by
  unfold readsIn
  have hc1 : 1 ≤ (gateAt F j1).inputs.count w := List.count_pos_iff.mpr hw1
  have hc2 : 1 ≤ (gateAt F j2).inputs.count w := List.count_pos_iff.mpr hw2
  have hsub : ({j1, j2} : Finset ℕ) ⊆ Finset.range F.size := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk2
    · exact Finset.mem_range.mpr h1
    · rw [Finset.mem_singleton.mp hk2]; exact Finset.mem_range.mpr h2
  calc 2 ≤ (gateAt F j1).inputs.count w + (gateAt F j2).inputs.count w := by omega
    _ = ∑ k ∈ ({j1, j2} : Finset ℕ), (gateAt F k).inputs.count w := by
        rw [Finset.sum_pair hne]
    _ ≤ ∑ k ∈ Finset.range F.size, (gateAt F k).inputs.count w :=
        Finset.sum_le_sum_of_subset hsub

private lemma gate_children_disjoint (m : ℕ) (F : Circuit) (hback : ReadsBack m F)
    (hbin : ∀ j < F.size, (gateAt F j).inputs.length = 2)
    (hro : ∀ w < m + F.size, readsIn F (Finset.range F.size) w ≤ 1)
    {j a b : ℕ} (hj : j < F.size) (hin : (gateAt F j).inputs = [a, b]) :
    Disjoint (subWires m F hback a) (subWires m F hback b) := by
  have ha_lt : a < m + j := hback j hj a (by rw [hin]; simp)
  have hb_lt : b < m + j := hback j hj b (by rw [hin]; simp)
  have hab_ne : a ≠ b := by
    intro heq
    subst heq
    have hc : (gateAt F j).inputs.count a = 2 := by rw [hin]; simp
    have hge : 2 ≤ readsIn F (Finset.range F.size) a := by
      unfold readsIn
      calc 2 = (gateAt F j).inputs.count a := hc.symm
        _ ≤ ∑ k ∈ Finset.range F.size, (gateAt F k).inputs.count a :=
          Finset.single_le_sum (f := fun k => (gateAt F k).inputs.count a)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
    have hle := hro a (by omega)
    omega
  rw [Finset.disjoint_left]
  intro w0 hwa0 hwb0
  set I := subWires m F hback a ∩ subWires m F hback b
  have hIne : I.Nonempty := ⟨w0, Finset.mem_inter.mpr ⟨hwa0, hwb0⟩⟩
  set w := I.max' hIne
  have hwI : w ∈ I := Finset.max'_mem I hIne
  rcases Finset.mem_inter.mp hwI with ⟨hwa, hwb⟩
  have hw_lt : w < m + F.size := by
    have := subWires_le m F hback a w hwa; omega
  have hro_w := hro w hw_lt
  by_cases heqa : w = a
  · have hne_b : w ≠ b := by rw [heqa]; exact hab_ne
    rcases subWires_has_reader m F hback hbin b w hwb hne_b with ⟨k, hk, hmk, hwk⟩
    have hk_lt_j : k < j := by
      have := subWires_le m F hback b (m + k) hmk; omega
    have hge := readsIn_ge_two_of_two_gates F hk hj (by omega) hwk (by rw [heqa, hin]; simp)
    omega
  · by_cases heqb : w = b
    · rcases subWires_has_reader m F hback hbin a w hwa heqa with ⟨k, hk, hmk, hwk⟩
      have hk_lt_j : k < j := by
        have := subWires_le m F hback a (m + k) hmk; omega
      have hge := readsIn_ge_two_of_two_gates F hk hj (by omega) hwk (by rw [heqb, hin]; simp)
      omega
    · rcases subWires_has_reader m F hback hbin a w hwa heqa with ⟨k1, hk1, hmk1, hwk1⟩
      rcases subWires_has_reader m F hback hbin b w hwb heqb with ⟨k2, hk2, hmk2, hwk2⟩
      have hkne : k1 ≠ k2 := by
        intro heqk
        subst heqk
        have hmemI : m + k1 ∈ I := Finset.mem_inter.mpr ⟨hmk1, hmk2⟩
        have hle := Finset.le_max' I (m + k1) hmemI
        have hlt := hback k1 hk1 w hwk1
        omega
      have hge := readsIn_ge_two_of_two_gates F hk1 hk2 hkne hwk1 hwk2
      omega

private lemma ro_wire_props (m : ℕ) (F : Circuit) (hback : ReadsBack m F)
    (hAO : ∀ g ∈ F.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2)
    (hro : ∀ w < m + F.size, readsIn F (Finset.range F.size) w ≤ 1) :
    ∀ w < m + F.size,
      (∀ x y : Fin m → Bool, (∀ i : Fin m, i.val ∈ subWires m F hback w → x i = y i) →
        (F.wires (List.ofFn x)).getD w false = (F.wires (List.ofFn y)).getD w false) ∧
      (∀ x : Fin m → Bool, (∀ i : Fin m, i.val ∈ subWires m F hback w → x i = false) →
        (F.wires (List.ofFn x)).getD w false = false) ∧
      (∀ x y : Fin m → Bool, (∀ i : Fin m, i.val ∈ subWires m F hback w → x i = true → y i = true) →
        (F.wires (List.ofFn x)).getD w false = true →
        (F.wires (List.ofFn y)).getD w false = true) ∧
      (∀ u1 u2 v1 v2 : Fin m, u1 ≠ v1 → u1 ≠ v2 → u2 ≠ v1 → u2 ≠ v2 →
        (F.wires (List.ofFn fun r => decide (r = u1))).getD w false = false →
        (F.wires (List.ofFn fun r => decide (r = u2))).getD w false = false →
        (F.wires (List.ofFn fun r => decide (r = v1))).getD w false = false →
        (F.wires (List.ofFn fun r => decide (r = v2))).getD w false = false →
        (F.wires (List.ofFn fun r => decide (r = u1 ∨ r = v1))).getD w false = true →
        (F.wires (List.ofFn fun r => decide (r = u1 ∨ r = v2))).getD w false = true →
        (F.wires (List.ofFn fun r => decide (r = u2 ∨ r = v2))).getD w false = true →
        (F.wires (List.ofFn fun r => decide (r = u2 ∨ r = v1))).getD w false = true) := by
  have hbin : ∀ j < F.size, (gateAt F j).inputs.length = 2 := by
    intro j hj
    have hmem : gateAt F j ∈ F.gates := by
      unfold gateAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact List.getElem_mem hj
    exact (hAO _ hmem).2
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw
    by_cases hltm : w < m
    · set idx : Fin m := ⟨w, hltm⟩
      have hsw : subWires m F hback w = {w} := by
        rw [subWires, dif_neg (by omega)]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x y hxy
        rw [wires_getD_input_ro F x idx, wires_getD_input_ro F y idx]
        exact hxy idx (by rw [hsw]; exact Finset.mem_singleton_self _)
      · intro x hx
        rw [wires_getD_input_ro F x idx]
        exact hx idx (by rw [hsw]; exact Finset.mem_singleton_self _)
      · intro x y hxy hx
        rw [wires_getD_input_ro F x idx] at hx
        rw [wires_getD_input_ro F y idx]
        exact hxy idx (by rw [hsw]; exact Finset.mem_singleton_self _) hx
      · intro u1 u2 v1 v2 _ _ _ _ hu1 _ hv1 _ h11 _ _
        rw [wires_getD_input_ro F _ idx] at hu1 hv1 h11
        simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hu1 hv1 h11
        rcases h11 with h | h
        · exact absurd h hu1
        · exact absurd h hv1
    · set j := w - m
      have hj : j < F.size := by omega
      have hweq : m + j = w := by omega
      have hmem : gateAt F j ∈ F.gates := by
        unfold gateAt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        exact List.getElem_mem hj
      rcases hAO _ hmem with ⟨hop, hlen⟩
      cases hin : (gateAt F j).inputs with
      | nil => rw [hin] at hlen; simp at hlen
      | cons a rest =>
        cases rest with
        | nil => rw [hin] at hlen; simp at hlen
        | cons b rest2 =>
          cases rest2 with
          | cons c rest3 => rw [hin] at hlen; simp at hlen
          | nil =>
            have ha_lt : a < w := by rw [← hweq]; exact hback j hj a (by rw [hin]; simp)
            have hb_lt : b < w := by rw [← hweq]; exact hback j hj b (by rw [hin]; simp)
            have hsw : subWires m F hback w =
                insert w (subWires m F hback a ∪ subWires m F hback b) := by
              rw [← hweq]; exact subWires_gate_eq m F hback hj hin
            have hdisj := gate_children_disjoint m F hback hbin hro hj hin
            obtain ⟨ha_loc, ha_zero, ha_mono, ha_p4⟩ := ih a ha_lt (by omega)
            obtain ⟨hb_loc, hb_zero, hb_mono, hb_p4⟩ := ih b hb_lt (by omega)
            have heval : ∀ x : Fin m → Bool,
                (F.wires (List.ofFn x)).getD w false =
                  match (gateAt F j).op with
                  | GateOp.and => (F.wires (List.ofFn x)).getD a false && (F.wires (List.ofFn x)).getD b false
                  | _ => (F.wires (List.ofFn x)).getD a false || (F.wires (List.ofFn x)).getD b false := by
              intro x
              rw [← hweq, wires_getD_gate_ro F x hback hj, hin]
              rcases hop with h | h <;> simp [h, GateOp.eval]
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro x y hxy
              rw [heval x, heval y]
              have hae := ha_loc x y (fun i hi => hxy i (by rw [hsw]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hi)))
              have hbe := hb_loc x y (fun i hi => hxy i (by rw [hsw]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hi)))
              rw [hae, hbe]
            · intro x hx
              rw [heval x]
              have ha0 := ha_zero x (fun i hi => hx i (by rw [hsw]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hi)))
              have hb0 := hb_zero x (fun i hi => hx i (by rw [hsw]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hi)))
              rcases hop with h | h
              · rw [h, ha0, hb0]; rfl
              · rw [h, ha0, hb0]; rfl
            · intro x y hxy hx
              rw [heval x] at hx
              rw [heval y]
              have hma := ha_mono x y (fun i hi => hxy i (by rw [hsw]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hi)))
              have hmb := hb_mono x y (fun i hi => hxy i (by rw [hsw]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hi)))
              rcases hop with h1 | h2
              · simp only [h1, Bool.and_eq_true] at hx ⊢
                exact ⟨hma hx.1, hmb hx.2⟩
              · simp only [h2, Bool.or_eq_true] at hx ⊢
                rcases hx with hxa | hxb
                · exact Or.inl (hma hxa)
                · exact Or.inr (hmb hxb)
            · intro u1 u2 v1 v2 h11ne h12ne h21ne h22ne hu1 hu2 hv1 hv2 hp11 hp12 hp22
              rcases hop with h_and | h_or
              · -- AND gate!
                have heval_and : ∀ x : Fin m → Bool,
                    (F.wires (List.ofFn x)).getD w false =
                      ((F.wires (List.ofFn x)).getD a false && (F.wires (List.ofFn x)).getD b false) := by
                  intro x; rw [heval x, h_and]
                rw [heval_and] at hp11 hp12 hp22 ⊢
                simp only [Bool.and_eq_true] at hp11 hp12 hp22 ⊢
                have hit_a : ∀ p q : Fin m, (F.wires (List.ofFn fun r => decide (r = p ∨ r = q))).getD a false = true →
                    p.val ∈ subWires m F hback a ∨ q.val ∈ subWires m F hback a := by
                  intro p q hpq
                  by_contra hnone
                  push_neg at hnone
                  have h0 := ha_zero (fun r => decide (r = p ∨ r = q)) (fun i hi => by
                    simp only [decide_eq_false_iff_not, not_or]
                    exact ⟨fun h => hnone.1 (by subst h; exact hi), fun h => hnone.2 (by subst h; exact hi)⟩)
                  rw [h0] at hpq; cases hpq
                have hit_b : ∀ p q : Fin m, (F.wires (List.ofFn fun r => decide (r = p ∨ r = q))).getD b false = true →
                    p.val ∈ subWires m F hback b ∨ q.val ∈ subWires m F hback b := by
                  intro p q hpq
                  by_contra hnone
                  push_neg at hnone
                  have h0 := hb_zero (fun r => decide (r = p ∨ r = q)) (fun i hi => by
                    simp only [decide_eq_false_iff_not, not_or]
                    exact ⟨fun h => hnone.1 (by subst h; exact hi), fun h => hnone.2 (by subst h; exact hi)⟩)
                  rw [h0] at hpq; cases hpq
                have hdisj_not : ∀ x : Fin m, x.val ∈ subWires m F hback a → x.val ∉ subWires m F hback b :=
                  fun x hx => Finset.disjoint_left.mp hdisj hx
                rcases hit_a u1 v1 hp11.1 with hu1a | hv1a
                · have hv1b : v1.val ∈ subWires m F hback b := by
                    rcases hit_b u1 v1 hp11.2 with hu1b | hv1b
                    · exact absurd hu1b (hdisj_not u1 hu1a)
                    · exact hv1b
                  have hv2b : v2.val ∈ subWires m F hback b := by
                    rcases hit_b u1 v2 hp12.2 with hu1b | hv2b
                    · exact absurd hu1b (hdisj_not u1 hu1a)
                    · exact hv2b
                  have hu2a : u2.val ∈ subWires m F hback a := by
                    rcases hit_a u2 v2 hp22.1 with hu2a | hv2a
                    · exact hu2a
                    · exact absurd hv2b (hdisj_not v2 hv2a)
                  -- Now (u2, v1) agrees with (u2, v2) on subWires a (since v1, v2 ∉ subWires a),
                  -- and agrees with (u1, v1) on subWires b (since u1, u2 ∉ subWires b)!
                  have h_a : (F.wires (List.ofFn fun r => decide (r = u2 ∨ r = v1))).getD a false = true := by
                    rw [ha_loc _ (fun r => decide (r = u2 ∨ r = v2))]
                    · exact hp22.1
                    · intro i hi
                      have hne1 : i ≠ v1 := fun h => hdisj_not v1 (by subst h; exact hi) hv1b
                      have hne2 : i ≠ v2 := fun h => hdisj_not v2 (by subst h; exact hi) hv2b
                      simp [hne1, hne2]
                  have h_b : (F.wires (List.ofFn fun r => decide (r = u2 ∨ r = v1))).getD b false = true := by
                    rw [hb_loc _ (fun r => decide (r = u1 ∨ r = v1))]
                    · exact hp11.2
                    · intro i hi
                      have hne1 : i ≠ u1 := fun h => hdisj_not u1 hu1a (by subst h; exact hi)
                      have hne2 : i ≠ u2 := fun h => hdisj_not u2 hu2a (by subst h; exact hi)
                      simp [hne1, hne2]
                  exact ⟨h_a, h_b⟩
                · -- Symmetric: v1 ∈ a, u1 ∈ b
                  have hu1b : u1.val ∈ subWires m F hback b := by
                    rcases hit_b u1 v1 hp11.2 with hu1b | hv1b
                    · exact hu1b
                    · exact absurd hv1b (hdisj_not v1 hv1a)
                  have hv2a : v2.val ∈ subWires m F hback a := by
                    rcases hit_a u1 v2 hp12.1 with hu1a | hv2a
                    · exact absurd hu1b (hdisj_not u1 hu1a)
                    · exact hv2a
                  have hu2b : u2.val ∈ subWires m F hback b := by
                    rcases hit_b u2 v2 hp22.2 with hu2b | hv2b
                    · exact hu2b
                    · exact absurd hv2b (hdisj_not v2 hv2a)
                  have h_a : (F.wires (List.ofFn fun r => decide (r = u2 ∨ r = v1))).getD a false = true := by
                    rw [ha_loc _ (fun r => decide (r = u1 ∨ r = v1))]
                    · exact hp11.1
                    · intro i hi
                      have hne1 : i ≠ u1 := fun h => hdisj_not u1 (by subst h; exact hi) hu1b
                      have hne2 : i ≠ u2 := fun h => hdisj_not u2 (by subst h; exact hi) hu2b
                      simp [hne1, hne2]
                  have h_b : (F.wires (List.ofFn fun r => decide (r = u2 ∨ r = v1))).getD b false = true := by
                    rw [hb_loc _ (fun r => decide (r = u2 ∨ r = v2))]
                    · exact hp22.2
                    · intro i hi
                      have hne1 : i ≠ v1 := fun h => hdisj_not v1 hv1a (by subst h; exact hi)
                      have hne2 : i ≠ v2 := fun h => hdisj_not v2 hv2a (by subst h; exact hi)
                      simp [hne1, hne2]
                  exact ⟨h_a, h_b⟩
              · -- OR gate!
                have heval_or : ∀ x : Fin m → Bool,
                    (F.wires (List.ofFn x)).getD w false =
                      ((F.wires (List.ofFn x)).getD a false || (F.wires (List.ofFn x)).getD b false) := by
                  intro x; rw [heval x, h_or]
                rw [heval_or] at hu1 hu2 hv1 hv2 hp11 hp12 hp22 ⊢
                simp only [Bool.or_eq_false_iff] at hu1 hu2 hv1 hv2
                simp only [Bool.or_eq_true] at hp11 hp12 hp22 ⊢
                have hboth_a : ∀ p q : Fin m,
                    (F.wires (List.ofFn fun r => decide (r = p))).getD a false = false →
                    (F.wires (List.ofFn fun r => decide (r = q))).getD a false = false →
                    (F.wires (List.ofFn fun r => decide (r = p ∨ r = q))).getD a false = true →
                    p.val ∈ subWires m F hback a ∧ q.val ∈ subWires m F hback a := by
                  intro p q hpa hqa hpq
                  constructor
                  · by_contra hpnot
                    have heq := ha_loc (fun r => decide (r = p ∨ r = q)) (fun r => decide (r = q)) (fun i hi => by
                      have : i ≠ p := fun h => hpnot (by subst h; exact hi)
                      simp [this])
                    rw [heq, hqa] at hpq; cases hpq
                  · by_contra hqnot
                    have heq := ha_loc (fun r => decide (r = p ∨ r = q)) (fun r => decide (r = p)) (fun i hi => by
                      have : i ≠ q := fun h => hqnot (by subst h; exact hi)
                      simp [this])
                    rw [heq, hpa] at hpq; cases hpq
                have hboth_b : ∀ p q : Fin m,
                    (F.wires (List.ofFn fun r => decide (r = p))).getD b false = false →
                    (F.wires (List.ofFn fun r => decide (r = q))).getD b false = false →
                    (F.wires (List.ofFn fun r => decide (r = p ∨ r = q))).getD b false = true →
                    p.val ∈ subWires m F hback b ∧ q.val ∈ subWires m F hback b := by
                  intro p q hpb hqb hpq
                  constructor
                  · by_contra hpnot
                    have heq := hb_loc (fun r => decide (r = p ∨ r = q)) (fun r => decide (r = q)) (fun i hi => by
                      have : i ≠ p := fun h => hpnot (by subst h; exact hi)
                      simp [this])
                    rw [heq, hqb] at hpq; cases hpq
                  · by_contra hqnot
                    have heq := hb_loc (fun r => decide (r = p ∨ r = q)) (fun r => decide (r = p)) (fun i hi => by
                      have : i ≠ q := fun h => hqnot (by subst h; exact hi)
                      simp [this])
                    rw [heq, hpb] at hpq; cases hpq
                have hdisj_not : ∀ x : Fin m, x.val ∈ subWires m F hback a → x.val ∉ subWires m F hback b :=
                  fun x hx => Finset.disjoint_left.mp hdisj hx
                rcases hp11 with hp11a | hp11b
                · have ⟨hu1a, _⟩ := hboth_a u1 v1 hu1.1 hv1.1 hp11a
                  have hp12a : (F.wires (List.ofFn fun r => decide (r = u1 ∨ r = v2))).getD a false = true := by
                    rcases hp12 with h | h
                    · exact h
                    · exact absurd (hboth_b u1 v2 hu1.2 hv2.2 h).1 (hdisj_not u1 hu1a)
                  have ⟨_, hv2a⟩ := hboth_a u1 v2 hu1.1 hv2.1 hp12a
                  have hp22a : (F.wires (List.ofFn fun r => decide (r = u2 ∨ r = v2))).getD a false = true := by
                    rcases hp22 with h | h
                    · exact h
                    · exact absurd (hboth_b u2 v2 hu2.2 hv2.2 h).2 (hdisj_not v2 hv2a)
                  exact Or.inl (ha_p4 u1 u2 v1 v2 h11ne h12ne h21ne h22ne hu1.1 hu2.1 hv1.1 hv2.1 hp11a hp12a hp22a)
                · have ⟨hu1b, _⟩ := hboth_b u1 v1 hu1.2 hv1.2 hp11b
                  have hp12b : (F.wires (List.ofFn fun r => decide (r = u1 ∨ r = v2))).getD b false = true := by
                    rcases hp12 with h | h
                    · exact absurd hu1b (hdisj_not u1 (hboth_a u1 v2 hu1.1 hv2.1 h).1)
                    · exact h
                  have ⟨_, hv2b⟩ := hboth_b u1 v2 hu1.2 hv2.2 hp12b
                  have hp22b : (F.wires (List.ofFn fun r => decide (r = u2 ∨ r = v2))).getD b false = true := by
                    rcases hp22 with h | h
                    · exact absurd hv2b (hdisj_not v2 (hboth_a u2 v2 hu2.1 hv2.1 h).2)
                    · exact h
                  exact Or.inr (hb_p4 u1 u2 v1 v2 h11ne h12ne h21ne h22ne hu1.2 hu2.2 hv1.2 hv2.2 hp11b hp12b hp22b)

private def finSucc {n : ℕ} (hn : 4 ≤ n) (u : Fin n) : Fin n :=
  ⟨(u.val + 1) % n, Nat.mod_lt _ (by omega)⟩

private def finPred {n : ℕ} (hn : 4 ≤ n) (u : Fin n) : Fin n :=
  ⟨(u.val + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩

private lemma finSucc_pred {n : ℕ} (hn : 4 ≤ n) (u : Fin n) :
    finSucc hn (finPred hn u) = u := by
  ext
  simp only [finSucc, finPred]
  have hu := u.isLt
  by_cases h0 : u.val = 0
  · rw [h0]; simp only [Nat.zero_add]
    have h1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : n - 1 + 1 = n := by omega
    rw [h2, Nat.mod_self]
  · have h1 : (u.val + (n - 1)) % n = u.val - 1 := by
      have : u.val + (n - 1) = (u.val - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : u.val - 1 + 1 = u.val := by omega
    rw [h2, Nat.mod_eq_of_lt hu]

private lemma finPred_succ {n : ℕ} (hn : 4 ≤ n) (u : Fin n) :
    finPred hn (finSucc hn u) = u := by
  ext
  simp only [finSucc, finPred]
  have hu := u.isLt
  by_cases hlast : u.val + 1 = n
  · rw [hlast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · have h1 : (u.val + 1) % n = u.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : u.val + 1 + (n - 1) = u.val + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hu]

private lemma main_proof :
∀ (n : ℕ), 4 ≤ n → ∀ (S : Finset (Fin (n + n))) (F : PEqualNP.CircuitLowerBounds.Circuit)
  (b : (Fin (n + n) → Bool) → Bool) (G : Bool → (Fin (n + n) → Bool) → Bool),
  (∀ g ∈ F.gates,
    (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
      g.inputs.length = 2) →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + n) F →
  0 < F.size →
  F.output + 1 = n + n + F.size →
  (∀ i : Fin (n + n), PEqualNP.MetaComplexity.NestedCover.readsIn F (Finset.range F.size) (i : ℕ) =
    if i ∈ S then 1 else 0) →
  (∀ j < F.size, PEqualNP.MetaComplexity.NestedCover.readsIn F (Finset.range F.size) (n + n + j) =
    if j + 1 = F.size then 0 else 1) →
  (∀ x y : Fin (n + n) → Bool, (∀ i, i ∉ S → x i = y i) → b x = b y) →
  (∀ (c : Bool) (x y : Fin (n + n) → Bool), (∀ i, i ∉ S → x i = y i) → G c x = G c y) →
  (∀ (u v : Fin n) (x : Fin (n + n) → Bool),
    x = (fun r : Fin (n + n) => decide ((r : ℕ) = u.val ∨ (r : ℕ) = n + v.val)) →
    decide (v.val ≠ u.val ∧ v.val ≠ (u.val + 1) % n) = G (b x || F.eval (List.ofFn x)) x) →
  S.card ≤ 20 := by
  intro n hn S F b G hAO hback hpos hout hread_in hread_g hb_loc hG_loc hEq
  have hro : ∀ w < (n + n) + F.size, readsIn F (Finset.range F.size) w ≤ 1 := by
    intro w hw
    by_cases hlt : w < n + n
    · have h := hread_in ⟨w, hlt⟩
      change readsIn F (Finset.range F.size) w = _ at h
      rw [h]; split_ifs <;> omega
    · have hj : w - (n + n) < F.size := by omega
      have h := hread_g (w - (n + n)) hj
      have heq : n + n + (w - (n + n)) = w := by omega
      rw [heq] at h; rw [h]; split_ifs <;> omega
  have hbin : ∀ j < F.size, (gateAt F j).inputs.length = 2 := by
    intro j hj
    have hmem : gateAt F j ∈ F.gates := by
      unfold gateAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact List.getElem_mem hj
    exact (hAO _ hmem).2
  have hout_lt : F.output < (n + n) + F.size := by omega
  obtain ⟨hF_loc_sw, hF_zero_sw, hF_mono_sw, hF_p4⟩ := ro_wire_props (n + n) F hback hAO hro F.output hout_lt
  -- Every input wire in subWires F.output lies in S!
  have hsw_sub_S : ∀ i : Fin (n + n), i.val ∈ subWires (n + n) F hback F.output → i ∈ S := by
    intro i hi
    have hne : i.val ≠ F.output := by omega
    rcases subWires_has_reader (n + n) F hback hbin F.output i.val hi hne with ⟨k, hk, _, hik⟩
    have hge1 : 1 ≤ readsIn F (Finset.range F.size) i.val := by
      unfold readsIn
      calc 1 ≤ (gateAt F k).inputs.count i.val := List.count_pos_iff.mpr hik
        _ ≤ ∑ j ∈ Finset.range F.size, (gateAt F j).inputs.count i.val :=
          Finset.single_le_sum (f := fun j => (gateAt F j).inputs.count i.val)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
    have hri := hread_in i
    change readsIn F (Finset.range F.size) i.val = _ at hri
    rw [hri] at hge1
    by_contra hiS
    simp [hiS] at hge1
  have hF_loc : ∀ x y : Fin (n + n) → Bool, (∀ i ∈ S, x i = y i) →
      F.eval (List.ofFn x) = F.eval (List.ofFn y) := fun x y hxy =>
    hF_loc_sw x y (fun i hi => hxy i (hsw_sub_S i hi))
  have hF_zero : ∀ x : Fin (n + n) → Bool, (∀ i ∈ S, x i = false) →
      F.eval (List.ofFn x) = false := fun x hx =>
    hF_zero_sw x (fun i hi => hx i (hsw_sub_S i hi))
  have hF_mono : ∀ x y : Fin (n + n) → Bool, (∀ i ∈ S, x i = true → y i = true) →
      F.eval (List.ofFn x) = true → F.eval (List.ofFn y) = true := fun x y hxy =>
    hF_mono_sw x y (fun i hi => hxy i (hsw_sub_S i hi))
  -- Shorthand definitions
  let pairFn : Fin n → Fin n → (Fin (n + n) → Bool) := fun u v r =>
    decide (r.val = u.val ∨ r.val = n + v.val)
  let sing : Fin (n + n) → Bool := fun i => F.eval (List.ofFn fun r => decide (r = i))
  let dcE : Fin n → Fin n → Bool := fun u v => decide (v.val ≠ u.val ∧ v.val ≠ (u.val + 1) % n)
  have hpair_eq : ∀ u v : Fin n,
      pairFn u v = (fun r : Fin (n + n) => decide (r = Fin.castAdd n u ∨ r = Fin.natAdd n v)) := by
    intro u v; funext r
    simp only [pairFn, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
  have hEq' : ∀ u v : Fin n, dcE u v = G (b (pairFn u v) || F.eval (List.ofFn (pairFn u v))) (pairFn u v) :=
    fun u v => hEq u v (pairFn u v) rfl
  -- Partition S into S_L and S_R, and further into sing=false (0) and sing=true (1)
  let S_L : Finset (Fin n) := Finset.univ.filter (fun u => Fin.castAdd n u ∈ S)
  let S_R : Finset (Fin n) := Finset.univ.filter (fun v => Fin.natAdd n v ∈ S)
  let S_L0 : Finset (Fin n) := S_L.filter (fun u => sing (Fin.castAdd n u) = false)
  let S_L1 : Finset (Fin n) := S_L.filter (fun u => sing (Fin.castAdd n u) = true)
  let S_R0 : Finset (Fin n) := S_R.filter (fun v => sing (Fin.natAdd n v) = false)
  let S_R1 : Finset (Fin n) := S_R.filter (fun v => sing (Fin.natAdd n v) = true)
  have hS_card : S.card = S_L.card + S_R.card := by
    have hsplit : S = S_L.image (Fin.castAdd n) ∪ S_R.image (Fin.natAdd n) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_image, S_L, S_R, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hiS
        by_cases hlt : i.val < n
        · left; refine ⟨⟨i.val, hlt⟩, ?_, Fin.ext rfl⟩
          convert hiS using 1
          exact Fin.ext rfl
        · right; refine ⟨⟨i.val - n, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
          convert hiS using 1
          ext; simp; omega
      · rintro (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩) <;> assumption
    have hdisj : Disjoint (S_L.image (Fin.castAdd n)) (S_R.image (Fin.natAdd n)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rcases Finset.mem_image.mp hi1 with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hi2 with ⟨v, _, heq⟩
      have hv := congrArg Fin.val heq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (Fin.castAdd_injective n n),
      Finset.card_image_of_injective _ (Fin.natAdd_injective n n)]
  have hSL_card : S_L.card = S_L0.card + S_L1.card := by
    have hu : S_L0 ∪ S_L1 = S_L := by
      ext u; simp only [S_L0, S_L1, Finset.mem_union, Finset.mem_filter]
      cases sing (Fin.castAdd n u) <;> simp
    have hd : Disjoint S_L0 S_L1 := by
      rw [Finset.disjoint_left]; intro u h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      rw [h1'] at h2'; cases h2'
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hSR_card : S_R.card = S_R0.card + S_R1.card := by
    have hu : S_R0 ∪ S_R1 = S_R := by
      ext v; simp only [S_R0, S_R1, Finset.mem_union, Finset.mem_filter]
      cases sing (Fin.natAdd n v) <;> simp
    have hd : Disjoint S_R0 S_R1 := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      rw [h1'] at h2'; cases h2'
    rw [← hu, Finset.card_union_of_disjoint hd]
  -- Fundamental double-crown helper facts
  have hdc_false_iff : ∀ u v : Fin n, dcE u v = false ↔ v = u ∨ v = finSucc hn u := by
    intro u v
    simp only [dcE, decide_eq_false_iff_not, not_and_or, not_not, Fin.ext_iff, finSucc]
  have hdc_col_nonedges : ∀ v u : Fin n, dcE u v = false ↔ u = v ∨ u = finPred hn v := by
    intro v u
    rw [hdc_false_iff]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (finPred_succ hn u).symm
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (finSucc_pred hn v).symm
  -- Key Lemma 1: For u1, u2 ∈ S_L with same sing, and any v ∉ S_R, dcE u1 v = dcE u2 v!
  have hsame_L : ∀ u1 u2 : Fin n, u1 ∈ S_L → u2 ∈ S_L →
      sing (Fin.castAdd n u1) = sing (Fin.castAdd n u2) →
      ∀ v : Fin n, v ∉ S_R → dcE u1 v = dcE u2 v := by
    intro u1 u2 hu1 hu2 hsing v hv
    have hu1S : Fin.castAdd n u1 ∈ S := (Finset.mem_filter.mp hu1).2
    have hu2S : Fin.castAdd n u2 ∈ S := (Finset.mem_filter.mp hu2).2
    have hvS : Fin.natAdd n v ∉ S := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
    have hout_eq : ∀ i : Fin (n + n), i ∉ S → pairFn u1 v i = pairFn u2 v i := by
      intro i hiS
      rw [hpair_eq, hpair_eq]
      have h1 : i ≠ Fin.castAdd n u1 := fun h => hiS (h ▸ hu1S)
      have h2 : i ≠ Fin.castAdd n u2 := fun h => hiS (h ▸ hu2S)
      simp only [h1, h2, false_or]
    have hf1 : F.eval (List.ofFn (pairFn u1 v)) = sing (Fin.castAdd n u1) := by
      apply hF_loc
      intro i hiS
      rw [hpair_eq]
      have hne : i ≠ Fin.natAdd n v := fun h => hvS (h ▸ hiS)
      simp only [hne, or_false]
    have hf2 : F.eval (List.ofFn (pairFn u2 v)) = sing (Fin.castAdd n u2) := by
      apply hF_loc
      intro i hiS
      rw [hpair_eq]
      have hne : i ≠ Fin.natAdd n v := fun h => hvS (h ▸ hiS)
      simp only [hne, or_false]
    rw [hEq' u1 v, hEq' u2 v, hb_loc _ _ hout_eq, hf1, hf2, hsing]
    exact hG_loc _ _ _ hout_eq
  -- Symmetric Key Lemma 1R: For v1, v2 ∈ S_R with same sing, and any u ∉ S_L, dcE u v1 = dcE u v2!
  have hsame_R : ∀ v1 v2 : Fin n, v1 ∈ S_R → v2 ∈ S_R →
      sing (Fin.natAdd n v1) = sing (Fin.natAdd n v2) →
      ∀ u : Fin n, u ∉ S_L → dcE u v1 = dcE u v2 := by
    intro v1 v2 hv1 hv2 hsing u hu
    have hv1S : Fin.natAdd n v1 ∈ S := (Finset.mem_filter.mp hv1).2
    have hv2S : Fin.natAdd n v2 ∈ S := (Finset.mem_filter.mp hv2).2
    have huS : Fin.castAdd n u ∉ S := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
    have hout_eq : ∀ i : Fin (n + n), i ∉ S → pairFn u v1 i = pairFn u v2 i := by
      intro i hiS
      rw [hpair_eq, hpair_eq]
      have h1 : i ≠ Fin.natAdd n v1 := fun h => hiS (h ▸ hv1S)
      have h2 : i ≠ Fin.natAdd n v2 := fun h => hiS (h ▸ hv2S)
      simp only [h1, h2, or_false]
    have hf1 : F.eval (List.ofFn (pairFn u v1)) = sing (Fin.natAdd n v1) := by
      apply hF_loc
      intro i hiS
      rw [hpair_eq]
      have hne : i ≠ Fin.castAdd n u := fun h => huS (h ▸ hiS)
      simp only [hne, false_or]
    have hf2 : F.eval (List.ofFn (pairFn u v2)) = sing (Fin.natAdd n v2) := by
      apply hF_loc
      intro i hiS
      rw [hpair_eq]
      have hne : i ≠ Fin.castAdd n u := fun h => huS (h ▸ hiS)
      simp only [hne, false_or]
    rw [hEq' u v1, hEq' u v2, hb_loc _ _ hout_eq, hf1, hf2, hsing]
    exact hG_loc _ _ _ hout_eq
  -- Key Lemma 2: If T ⊆ S_L has card ≥ 3 and constant sing, then ∀ u ∈ T, u ∈ S_R ∧ finSucc hn u ∈ S_R
  have hcover_L : ∀ T : Finset (Fin n), T ⊆ S_L →
      (∀ u1 ∈ T, ∀ u2 ∈ T, sing (Fin.castAdd n u1) = sing (Fin.castAdd n u2)) →
      3 ≤ T.card → ∀ u ∈ T, u ∈ S_R ∧ finSucc hn u ∈ S_R := by
    intro T hTS hTsing hT3 u hu
    have hne_pair : ∀ v : Fin n, dcE u v = false → v ∈ S_R := by
      intro v hne
      by_contra hv_not
      -- Every u' ∈ T has dcE u' v = dcE u v = false, so u' ∈ {v, finPred hn v}!
      have hsub : T ⊆ ({v, finPred hn v} : Finset (Fin n)) := by
        intro u' hu'
        have heq := hsame_L u u' (hTS hu) (hTS hu') (hTsing u hu u' hu') v hv_not
        rw [hne] at heq
        rcases (hdc_col_nonedges v u').mp heq.symm with rfl | rfl <;> simp
      have hcard : T.card ≤ 2 := le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
      omega
    exact ⟨hne_pair u ((hdc_false_iff u u).mpr (Or.inl rfl)),
      hne_pair (finSucc hn u) ((hdc_false_iff u (finSucc hn u)).mpr (Or.inr rfl))⟩
  -- Symmetric Key Lemma 2R: If T ⊆ S_R has card ≥ 3 and constant sing, then ∀ v ∈ T, v ∈ S_L ∧ finPred hn v ∈ S_L
  have hcover_R : ∀ T : Finset (Fin n), T ⊆ S_R →
      (∀ v1 ∈ T, ∀ v2 ∈ T, sing (Fin.natAdd n v1) = sing (Fin.natAdd n v2)) →
      3 ≤ T.card → ∀ v ∈ T, v ∈ S_L ∧ finPred hn v ∈ S_L := by
    intro T hTS hTsing hT3 v hv
    have hne_pair : ∀ u : Fin n, dcE u v = false → u ∈ S_L := by
      intro u hne
      by_contra hu_not
      have hsub : T ⊆ ({u, finSucc hn u} : Finset (Fin n)) := by
        intro v' hv'
        have heq := hsame_R v v' (hTS hv) (hTS hv') (hTsing v hv v' hv') u hu_not
        rw [hne] at heq
        rcases (hdc_false_iff u v').mp heq.symm with rfl | rfl <;> simp
      have hcard : T.card ≤ 2 := le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
      omega
    exact ⟨hne_pair v ((hdc_col_nonedges v v).mpr (Or.inl rfl)),
      hne_pair (finPred hn v) ((hdc_col_nonedges v (finPred hn v)).mpr (Or.inr rfl))⟩
  -- Inside S_L × S_R, x = pairFn u v is 0 outside S, so dcE u v = G0 (b0 || F(pairFn u v))!
  let z0 : Fin (n + n) → Bool := fun _ => false
  let phi : Bool → Bool := fun c => G (b z0 || c) z0
  have hinside : ∀ u ∈ S_L, ∀ v ∈ S_R, dcE u v = phi (F.eval (List.ofFn (pairFn u v))) := by
    intro u hu v hv
    have huS : Fin.castAdd n u ∈ S := (Finset.mem_filter.mp hu).2
    have hvS : Fin.natAdd n v ∈ S := (Finset.mem_filter.mp hv).2
    have hout : ∀ i : Fin (n + n), i ∉ S → pairFn u v i = z0 i := by
      intro i hiS
      rw [hpair_eq]
      have h1 : i ≠ Fin.castAdd n u := fun h => hiS (h ▸ huS)
      have h2 : i ≠ Fin.natAdd n v := fun h => hiS (h ▸ hvS)
      simp only [z0, h1, h2, or_self, decide_false]
    rw [hEq' u v, hb_loc _ _ hout, hG_loc _ _ _ hout]
  -- Bound 1: S_L1.card ≤ 2!
  have hSL1_le2 : S_L1.card ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ S_L1.card := by omega
    have hcov := hcover_L S_L1 (Finset.filter_subset _ _) (fun u1 h1 u2 h2 => by
      rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]) h3
    rcases Finset.card_pos.mp (by omega : 0 < S_L1.card) with ⟨u0, hu0⟩
    have hu0_R : u0 ∈ S_R := (hcov u0 hu0).1
    have hF1 : ∀ u ∈ S_L1, F.eval (List.ofFn (pairFn u u0)) = true := by
      intro u hu
      have hsu : sing (Fin.castAdd n u) = true := (Finset.mem_filter.mp hu).2
      apply hF_mono (fun r => decide (r = Fin.castAdd n u)) (pairFn u u0) _ hsu
      intro i _ hi
      rw [hpair_eq]; simp only [decide_eq_true_eq] at hi ⊢; exact Or.inl hi
    have hphi_false : phi true = false := by
      have h := hinside u0 (Finset.filter_subset _ _ hu0) u0 hu0_R
      rw [hF1 u0 hu0] at h
      have h0 : dcE u0 u0 = false := (hdc_false_iff u0 u0).mpr (Or.inl rfl)
      rw [h0] at h; exact h.symm
    -- Every u ∈ S_L1 has dcE u u0 = phi true = false, so S_L1 ⊆ {u0, finPred hn u0}!
    have hsub : S_L1 ⊆ ({u0, finPred hn u0} : Finset (Fin n)) := by
      intro u hu
      have h := hinside u (Finset.filter_subset _ _ hu) u0 hu0_R
      rw [hF1 u hu, hphi_false] at h
      rcases (hdc_col_nonedges u0 u).mp h with rfl | rfl <;> simp
    have hle : S_L1.card ≤ 2 := le_trans (Finset.card_le_card hsub) Finset.card_le_two
    omega
  -- Bound 2: S_R1.card ≤ 2!
  have hSR1_le2 : S_R1.card ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ S_R1.card := by omega
    have hcov := hcover_R S_R1 (Finset.filter_subset _ _) (fun v1 h1 v2 h2 => by
      rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]) h3
    rcases Finset.card_pos.mp (by omega : 0 < S_R1.card) with ⟨v0, hv0⟩
    have hv0_L : v0 ∈ S_L := (hcov v0 hv0).1
    have hF1 : ∀ v ∈ S_R1, F.eval (List.ofFn (pairFn v0 v)) = true := by
      intro v hv
      have hsv : sing (Fin.natAdd n v) = true := (Finset.mem_filter.mp hv).2
      apply hF_mono (fun r => decide (r = Fin.natAdd n v)) (pairFn v0 v) _ hsv
      intro i _ hi
      rw [hpair_eq]; simp only [decide_eq_true_eq] at hi ⊢; exact Or.inr hi
    have hphi_false : phi true = false := by
      have h := hinside v0 hv0_L v0 (Finset.filter_subset _ _ hv0)
      rw [hF1 v0 hv0] at h
      have h0 : dcE v0 v0 = false := (hdc_false_iff v0 v0).mpr (Or.inl rfl)
      rw [h0] at h; exact h.symm
    have hsub : S_R1 ⊆ ({v0, finSucc hn v0} : Finset (Fin n)) := by
      intro v hv
      have h := hinside v0 hv0_L v (Finset.filter_subset _ _ hv)
      rw [hF1 v hv, hphi_false] at h
      rcases (hdc_false_iff v0 v).mp h with rfl | rfl <;> simp
    have hle : S_R1.card ≤ 2 := le_trans (Finset.card_le_card hsub) Finset.card_le_two
    omega
  -- Helper: P4-free for F on S_L0 × S_R0
  have hF_p4_LR : ∀ u1 ∈ S_L0, ∀ u2 ∈ S_L0, ∀ v1 ∈ S_R0, ∀ v2 ∈ S_R0,
      F.eval (List.ofFn (pairFn u1 v1)) = true →
      F.eval (List.ofFn (pairFn u1 v2)) = true →
      F.eval (List.ofFn (pairFn u2 v2)) = true →
      F.eval (List.ofFn (pairFn u2 v1)) = true := by
    intro u1 hu1 u2 hu2 v1 hv1 v2 hv2 h11 h12 h22
    have hne : ∀ a b : Fin n, Fin.castAdd n a ≠ Fin.natAdd n b := fun a b h => by
      have := congrArg Fin.val h; simp at this; omega
    have hsu1 : (F.wires (List.ofFn fun r => decide (r = Fin.castAdd n u1))).getD F.output false = false :=
      (Finset.mem_filter.mp hu1).2
    have hsu2 : (F.wires (List.ofFn fun r => decide (r = Fin.castAdd n u2))).getD F.output false = false :=
      (Finset.mem_filter.mp hu2).2
    have hsv1 : (F.wires (List.ofFn fun r => decide (r = Fin.natAdd n v1))).getD F.output false = false :=
      (Finset.mem_filter.mp hv1).2
    have hsv2 : (F.wires (List.ofFn fun r => decide (r = Fin.natAdd n v2))).getD F.output false = false :=
      (Finset.mem_filter.mp hv2).2
    rw [hpair_eq] at h11 h12 h22 ⊢
    exact hF_p4 (Fin.castAdd n u1) (Fin.castAdd n u2) (Fin.natAdd n v1) (Fin.natAdd n v2)
      (hne u1 v1) (hne u1 v2) (hne u2 v1) (hne u2 v2) hsu1 hsu2 hsv1 hsv2 h11 h12 h22
  -- Bound 3: S_L0.card ≤ 8!
  have hSL0_le8 : S_L0.card ≤ 8 := by
    by_contra hgt
    have h9 : 9 ≤ S_L0.card := by omega
    have hcovL := hcover_L S_L0 (Finset.filter_subset _ _) (fun u1 h1 u2 h2 => by
      rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]) (by omega)
    have hSL0_sub_SR : S_L0 ⊆ S_R := fun u hu => (hcovL u hu).1
    have hSR0_ge7 : 7 ≤ S_R0.card := by
      have h1 : S_L0.card ≤ S_R.card := Finset.card_le_card hSL0_sub_SR
      omega
    have hcovR := hcover_R S_R0 (Finset.filter_subset _ _) (fun v1 h1 v2 h2 => by
      rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]) (by omega)
    cases hpf : phi false <;> cases hpt : phi true
    · -- phi = const false: dcE u v = false on ALL S_L0 × S_R0!
      rcases Finset.card_pos.mp (by omega : 0 < S_R0.card) with ⟨v0, hv0⟩
      have hsub : S_L0 ⊆ ({v0, finPred hn v0} : Finset (Fin n)) := by
        intro u hu
        have h := hinside u (Finset.filter_subset _ _ hu) v0 (Finset.filter_subset _ _ hv0)
        cases hf : F.eval (List.ofFn (pairFn u v0)) <;> simp [hf, hpf, hpt] at h
        · rcases (hdc_col_nonedges v0 u).mp h with rfl | rfl <;> simp
        · rcases (hdc_col_nonedges v0 u).mp h with rfl | rfl <;> simp
      have hle := le_trans (Finset.card_le_card hsub) Finset.card_le_two
      omega
    · -- phi = id: dcE u v = F(u, v) on S_L0 × S_R0!
      -- Pick u1 ∈ S_L0 with u1 ∈ S_R0 (exists since S_L0 ⊆ S_R and |S_R1| ≤ 2 < 9)
      have hne_u1 : (S_L0 \ S_R1).Nonempty := by
        apply Finset.card_pos.mp
        have hle : S_L0.card ≤ (S_L0 \ S_R1).card + S_R1.card := by
          have := Finset.card_sdiff_add_card_inter S_L0 S_R1
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S_L0) (s₂ := S_R1))
          omega
        omega
      rcases hne_u1 with ⟨u1, hu1_sd⟩
      rcases Finset.mem_sdiff.mp hu1_sd with ⟨hu1_L0, hu1_nR1⟩
      have hu1_R0 : u1 ∈ S_R0 := by
        have hu1_R := hSL0_sub_SR hu1_L0
        refine Finset.mem_filter.mpr ⟨hu1_R, ?_⟩
        cases h : sing (Fin.natAdd n u1)
        · rfl
        · exfalso; exact hu1_nR1 (Finset.mem_filter.mpr ⟨hu1_R, h⟩)
      -- Pick u2 ∈ S_L0 \ {u1, finPred hn u1} (card ≥ 9 - 2 = 7 > 0)
      have hne_u2 : (S_L0 \ ({u1, finPred hn u1} : Finset (Fin n))).Nonempty := by
        apply Finset.card_pos.mp
        have hle : S_L0.card ≤ (S_L0 \ ({u1, finPred hn u1} : Finset (Fin n))).card + 2 := by
          have := Finset.card_sdiff_add_card_inter S_L0 ({u1, finPred hn u1} : Finset (Fin n))
          have := le_trans (Finset.card_le_card (Finset.inter_subset_right (s₁ := S_L0) (s₂ := {u1, finPred hn u1}))) Finset.card_le_two
          omega
        omega
      rcases hne_u2 with ⟨u2, hu2_sd⟩
      rcases Finset.mem_sdiff.mp hu2_sd with ⟨hu2_L0, hu2_not⟩
      -- Pick v2 ∈ S_R0 \ {u1, finSucc hn u1, u2, finSucc hn u2} (card ≥ 7 - 4 = 3 > 0)
      let badV : Finset (Fin n) := {u1, finSucc hn u1, u2, finSucc hn u2}
      have hbadV_le4 : badV.card ≤ 4 := by
        have h1 := Finset.card_insert_le u1 ({finSucc hn u1, u2, finSucc hn u2} : Finset (Fin n))
        have h2 := Finset.card_insert_le (finSucc hn u1) ({u2, finSucc hn u2} : Finset (Fin n))
        have h3 := Finset.card_le_two (a := u2) (b := finSucc hn u2)
        dsimp only [badV]
        omega
      have hne_v2 : (S_R0 \ badV).Nonempty := by
        apply Finset.card_pos.mp
        have hle : S_R0.card ≤ (S_R0 \ badV).card + badV.card := by
          have := Finset.card_sdiff_add_card_inter S_R0 badV
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S_R0) (s₂ := badV))
          omega
        omega
      rcases hne_v2 with ⟨v2, hv2_sd⟩
      rcases Finset.mem_sdiff.mp hv2_sd with ⟨hv2_R0, hv2_not⟩
      have hphi_id : ∀ c, phi c = c := fun c => by cases c <;> assumption
      have h12 : F.eval (List.ofFn (pairFn u1 v2)) = true := by
        have h := hinside u1 (Finset.filter_subset _ _ hu1_L0) v2 (Finset.filter_subset _ _ hv2_R0)
        rw [hphi_id] at h; rw [← h]
        cases he : dcE u1 v2
        · exfalso; rcases (hdc_false_iff u1 v2).mp he with rfl | rfl <;> exact hv2_not (by simp [badV])
        · rfl
      have h22 : F.eval (List.ofFn (pairFn u2 v2)) = true := by
        have h := hinside u2 (Finset.filter_subset _ _ hu2_L0) v2 (Finset.filter_subset _ _ hv2_R0)
        rw [hphi_id] at h; rw [← h]
        cases he : dcE u2 v2
        · exfalso; rcases (hdc_false_iff u2 v2).mp he with rfl | rfl <;> exact hv2_not (by simp [badV])
        · rfl
      have h21 : F.eval (List.ofFn (pairFn u2 u1)) = true := by
        have h := hinside u2 (Finset.filter_subset _ _ hu2_L0) u1 (Finset.filter_subset _ _ hu1_R0)
        rw [hphi_id] at h; rw [← h]
        cases he : dcE u2 u1
        · exfalso; rcases (hdc_col_nonedges u1 u2).mp he with rfl | rfl <;> exact hu2_not (by simp)
        · rfl
      have h11_t := hF_p4_LR u2 hu2_L0 u1 hu1_L0 u1 hu1_R0 v2 hv2_R0 h21 h22 h12
      have h11_f : F.eval (List.ofFn (pairFn u1 u1)) = false := by
        have h := hinside u1 (Finset.filter_subset _ _ hu1_L0) u1 (Finset.filter_subset _ _ hu1_R0)
        rw [hphi_id] at h; rw [← h]
        exact (hdc_false_iff u1 u1).mpr (Or.inl rfl)
      rw [h11_t] at h11_f; cases h11_f
    · -- phi = not: dcE u v = !F(u, v) on S_L0 × S_R0!
      let Bad : Finset (Fin n) := S_R1 ∪ S_R1.image (finPred hn) ∪ S_L1.image (finPred hn) ∪
        S_R1.image (fun x => finPred hn (finPred hn x))
      have hBad_le8 : Bad.card ≤ 8 := by
        have h1 : (S_R1 ∪ S_R1.image (finPred hn)).card ≤ S_R1.card + (S_R1.image (finPred hn)).card :=
          Finset.card_union_le _ _
        have h2 : (S_R1 ∪ S_R1.image (finPred hn) ∪ S_L1.image (finPred hn)).card ≤
            (S_R1 ∪ S_R1.image (finPred hn)).card + (S_L1.image (finPred hn)).card :=
          Finset.card_union_le _ _
        have h3 : Bad.card ≤ (S_R1 ∪ S_R1.image (finPred hn) ∪ S_L1.image (finPred hn)).card +
            (S_R1.image (fun x => finPred hn (finPred hn x))).card :=
          Finset.card_union_le _ _
        have hi1 : (S_R1.image (finPred hn)).card ≤ S_R1.card := Finset.card_image_le
        have hi2 : (S_L1.image (finPred hn)).card ≤ S_L1.card := Finset.card_image_le
        have hi3 : (S_R1.image (fun x => finPred hn (finPred hn x))).card ≤ S_R1.card := Finset.card_image_le
        omega
      have hne_u : (S_L0 \ Bad).Nonempty := by
        apply Finset.card_pos.mp
        have hle : S_L0.card ≤ (S_L0 \ Bad).card + Bad.card := by
          have := Finset.card_sdiff_add_card_inter S_L0 Bad
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S_L0) (s₂ := Bad))
          omega
        omega
      rcases hne_u with ⟨u, hu_sd⟩
      rcases Finset.mem_sdiff.mp hu_sd with ⟨hu_L0, hu_nBad⟩
      have hu_nR1 : u ∉ S_R1 := fun h => hu_nBad (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      have hsu_nR1 : finSucc hn u ∉ S_R1 := fun h => hu_nBad (by
        apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨finSucc hn u, h, finPred_succ hn u⟩)
      have hsu_nL1 : finSucc hn u ∉ S_L1 := fun h => hu_nBad (by
        apply Finset.mem_union_left; apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨finSucc hn u, h, finPred_succ hn u⟩)
      have hssu_nR1 : finSucc hn (finSucc hn u) ∉ S_R1 := fun h => hu_nBad (by
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨finSucc hn (finSucc hn u), h, by rw [finPred_succ, finPred_succ]⟩)
      have hsu_R : finSucc hn u ∈ S_R := (hcovL u hu_L0).2
      have hsu_R0 : finSucc hn u ∈ S_R0 := by
        refine Finset.mem_filter.mpr ⟨hsu_R, ?_⟩
        cases h : sing (Fin.natAdd n (finSucc hn u))
        · rfl
        · exfalso; exact hsu_nR1 (Finset.mem_filter.mpr ⟨hsu_R, h⟩)
      have hsu_L : finSucc hn u ∈ S_L := (hcovR (finSucc hn u) hsu_R0).1
      have hsu_L0 : finSucc hn u ∈ S_L0 := by
        refine Finset.mem_filter.mpr ⟨hsu_L, ?_⟩
        cases h : sing (Fin.castAdd n (finSucc hn u))
        · rfl
        · exfalso; exact hsu_nL1 (Finset.mem_filter.mpr ⟨hsu_L, h⟩)
      have hssu_R : finSucc hn (finSucc hn u) ∈ S_R := (hcovL (finSucc hn u) hsu_L0).2
      have hssu_R0 : finSucc hn (finSucc hn u) ∈ S_R0 := by
        refine Finset.mem_filter.mpr ⟨hssu_R, ?_⟩
        cases h : sing (Fin.natAdd n (finSucc hn (finSucc hn u)))
        · rfl
        · exfalso; exact hssu_nR1 (Finset.mem_filter.mpr ⟨hssu_R, h⟩)
      have hphi_not : ∀ c, phi c = !c := fun c => by cases c <;> assumption
      have hF_of_ne : ∀ a ∈ S_L0, ∀ b ∈ S_R0, dcE a b = false → F.eval (List.ofFn (pairFn a b)) = true := by
        intro a ha b hb hne
        have h := hinside a (Finset.filter_subset _ _ ha) b (Finset.filter_subset _ _ hb)
        rw [hphi_not, hne] at h; simpa using h.symm
      have h12 := hF_of_ne u hu_L0 (finSucc hn u) hsu_R0 ((hdc_false_iff u (finSucc hn u)).mpr (Or.inr rfl))
      have h22 := hF_of_ne (finSucc hn u) hsu_L0 (finSucc hn u) hsu_R0 ((hdc_false_iff _ _).mpr (Or.inl rfl))
      have h21 := hF_of_ne (finSucc hn u) hsu_L0 (finSucc hn (finSucc hn u)) hssu_R0 ((hdc_false_iff _ _).mpr (Or.inr rfl))
      have h11_t := hF_p4_LR (finSucc hn u) hsu_L0 u hu_L0 (finSucc hn (finSucc hn u)) hssu_R0 (finSucc hn u) hsu_R0 h21 h22 h12
      have h11_eq := hinside u (Finset.filter_subset _ _ hu_L0) (finSucc hn (finSucc hn u)) (Finset.filter_subset _ _ hssu_R0)
      rw [hphi_not, h11_t] at h11_eq
      have h11_edge : dcE u (finSucc hn (finSucc hn u)) = true := by
        by_contra hnt
        have hf : dcE u (finSucc hn (finSucc hn u)) = false := by
          cases h : dcE u (finSucc hn (finSucc hn u))
          · rfl
          · exact absurd h hnt
        rcases (hdc_false_iff u (finSucc hn (finSucc hn u))).mp hf with heq | heq
        · have hv := congrArg Fin.val heq
          simp only [finSucc] at hv
          have hu := u.isLt
          have hmod1 : ((u.val + 1) % n + 1) % n = (u.val + 2) % n := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [hmod1] at hv
          by_cases hlt2 : u.val + 2 < n
          · rw [Nat.mod_eq_of_lt hlt2] at hv; omega
          · have h2eq : (u.val + 2) % n = u.val + 2 - n := by
              conv_lhs => rw [show u.val + 2 = (u.val + 2 - n) + n by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h2eq] at hv; omega
        · have heq2 := congrArg (finPred hn) heq
          rw [finPred_succ, finPred_succ] at heq2
          have hv := congrArg Fin.val heq2
          simp only [finSucc] at hv
          have hu := u.isLt
          by_cases hlt1 : u.val + 1 < n
          · rw [Nat.mod_eq_of_lt hlt1] at hv; omega
          · have : u.val + 1 = n := by omega
            rw [this, Nat.mod_self] at hv; omega
      rw [h11_edge] at h11_eq; cases h11_eq
    · -- phi = const true: dcE u v = true on ALL S_L0 × S_R0!
      -- But for every u ∈ S_L0, u ∈ S_R = S_R0 ∪ S_R1, and dcE u u = false -> u ∉ S_R0 -> u ∈ S_R1!
      have hsub : S_L0 ⊆ S_R1 := by
        intro u hu
        have hu_R := hSL0_sub_SR hu
        by_contra hu_nR1
        have hu_R0 : u ∈ S_R0 := by
          refine Finset.mem_filter.mpr ⟨hu_R, ?_⟩
          cases h : sing (Fin.natAdd n u)
          · rfl
          · exfalso; exact hu_nR1 (Finset.mem_filter.mpr ⟨hu_R, h⟩)
        have h := hinside u (Finset.filter_subset _ _ hu) u hu_R
        cases hf : F.eval (List.ofFn (pairFn u u)) <;> simp [hf, hpf, hpt] at h
        · have h0 : dcE u u = false := (hdc_false_iff u u).mpr (Or.inl rfl); rw [h0] at h; cases h
        · have h0 : dcE u u = false := (hdc_false_iff u u).mpr (Or.inl rfl); rw [h0] at h; cases h
      have hle : S_L0.card ≤ S_R1.card := Finset.card_le_card hsub
      omega
  -- Bound 4: S_R0.card ≤ 8 (exact symmetric proof)!
  have hSR0_le8 : S_R0.card ≤ 8 := by
    by_contra hgt
    have h9 : 9 ≤ S_R0.card := by omega
    have hcovR := hcover_R S_R0 (Finset.filter_subset _ _) (fun v1 h1 v2 h2 => by
      rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]) (by omega)
    have hSR0_sub_SL : S_R0 ⊆ S_L := fun v hv => (hcovR v hv).1
    have hSL0_ge7 : 7 ≤ S_L0.card := by
      have h1 : S_R0.card ≤ S_L.card := Finset.card_le_card hSR0_sub_SL
      omega
    have hcovL := hcover_L S_L0 (Finset.filter_subset _ _) (fun u1 h1 u2 h2 => by
      rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]) (by omega)
    cases hpf : phi false <;> cases hpt : phi true
    · rcases Finset.card_pos.mp (by omega : 0 < S_L0.card) with ⟨u0, hu0⟩
      have hsub : S_R0 ⊆ ({u0, finSucc hn u0} : Finset (Fin n)) := by
        intro v hv
        have h := hinside u0 (Finset.filter_subset _ _ hu0) v (Finset.filter_subset _ _ hv)
        cases hf : F.eval (List.ofFn (pairFn u0 v)) <;> simp [hf, hpf, hpt] at h
        · rcases (hdc_false_iff u0 v).mp h with rfl | rfl <;> simp
        · rcases (hdc_false_iff u0 v).mp h with rfl | rfl <;> simp
      have hle := le_trans (Finset.card_le_card hsub) Finset.card_le_two
      omega
    · have hne_v1 : (S_R0 \ S_L1).Nonempty := by
        apply Finset.card_pos.mp
        have hle : S_R0.card ≤ (S_R0 \ S_L1).card + S_L1.card := by
          have := Finset.card_sdiff_add_card_inter S_R0 S_L1
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S_R0) (s₂ := S_L1))
          omega
        omega
      rcases hne_v1 with ⟨v1, hv1_sd⟩
      rcases Finset.mem_sdiff.mp hv1_sd with ⟨hv1_R0, hv1_nL1⟩
      have hv1_L0 : v1 ∈ S_L0 := by
        have hv1_L := hSR0_sub_SL hv1_R0
        refine Finset.mem_filter.mpr ⟨hv1_L, ?_⟩
        cases h : sing (Fin.castAdd n v1)
        · rfl
        · exfalso; exact hv1_nL1 (Finset.mem_filter.mpr ⟨hv1_L, h⟩)
      have hne_v2 : (S_R0 \ ({v1, finSucc hn v1} : Finset (Fin n))).Nonempty := by
        apply Finset.card_pos.mp
        have hle : S_R0.card ≤ (S_R0 \ ({v1, finSucc hn v1} : Finset (Fin n))).card + 2 := by
          have := Finset.card_sdiff_add_card_inter S_R0 ({v1, finSucc hn v1} : Finset (Fin n))
          have := le_trans (Finset.card_le_card (Finset.inter_subset_right (s₁ := S_R0) (s₂ := {v1, finSucc hn v1}))) Finset.card_le_two
          omega
        omega
      rcases hne_v2 with ⟨v2, hv2_sd⟩
      rcases Finset.mem_sdiff.mp hv2_sd with ⟨hv2_R0, hv2_not⟩
      let badU : Finset (Fin n) := {v1, finPred hn v1, v2, finPred hn v2}
      have hbadU_le4 : badU.card ≤ 4 := by
        have h1 := Finset.card_insert_le v1 ({finPred hn v1, v2, finPred hn v2} : Finset (Fin n))
        have h2 := Finset.card_insert_le (finPred hn v1) ({v2, finPred hn v2} : Finset (Fin n))
        have h3 := Finset.card_le_two (a := v2) (b := finPred hn v2)
        dsimp only [badU]
        omega
      have hne_u2 : (S_L0 \ badU).Nonempty := by
        apply Finset.card_pos.mp
        have hle : S_L0.card ≤ (S_L0 \ badU).card + badU.card := by
          have := Finset.card_sdiff_add_card_inter S_L0 badU
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S_L0) (s₂ := badU))
          omega
        omega
      rcases hne_u2 with ⟨u2, hu2_sd⟩
      rcases Finset.mem_sdiff.mp hu2_sd with ⟨hu2_L0, hu2_not⟩
      have hphi_id : ∀ c, phi c = c := fun c => by cases c <;> assumption
      have h12 : F.eval (List.ofFn (pairFn v1 v2)) = true := by
        have h := hinside v1 (Finset.filter_subset _ _ hv1_L0) v2 (Finset.filter_subset _ _ hv2_R0)
        rw [hphi_id] at h; rw [← h]
        cases he : dcE v1 v2
        · exfalso; rcases (hdc_false_iff v1 v2).mp he with rfl | rfl <;> exact hv2_not (by simp)
        · rfl
      have h22 : F.eval (List.ofFn (pairFn u2 v2)) = true := by
        have h := hinside u2 (Finset.filter_subset _ _ hu2_L0) v2 (Finset.filter_subset _ _ hv2_R0)
        rw [hphi_id] at h; rw [← h]
        cases he : dcE u2 v2
        · exfalso; rcases (hdc_col_nonedges v2 u2).mp he with rfl | rfl <;> exact hu2_not (by simp [badU])
        · rfl
      have h21 : F.eval (List.ofFn (pairFn u2 v1)) = true := by
        have h := hinside u2 (Finset.filter_subset _ _ hu2_L0) v1 (Finset.filter_subset _ _ hv1_R0)
        rw [hphi_id] at h; rw [← h]
        cases he : dcE u2 v1
        · exfalso; rcases (hdc_col_nonedges v1 u2).mp he with rfl | rfl <;> exact hu2_not (by simp [badU])
        · rfl
      have h11_t := hF_p4_LR u2 hu2_L0 v1 hv1_L0 v1 hv1_R0 v2 hv2_R0 h21 h22 h12
      have h11_f : F.eval (List.ofFn (pairFn v1 v1)) = false := by
        have h := hinside v1 (Finset.filter_subset _ _ hv1_L0) v1 (Finset.filter_subset _ _ hv1_R0)
        rw [hphi_id] at h; rw [← h]
        exact (hdc_false_iff v1 v1).mpr (Or.inl rfl)
      rw [h11_t] at h11_f; cases h11_f
    · let BadR : Finset (Fin n) := S_L1 ∪ S_L1.image (finSucc hn) ∪ S_R1.image (finSucc hn) ∪
        S_L1.image (fun x => finSucc hn (finSucc hn x))
      have hBadR_le8 : BadR.card ≤ 8 := by
        have h1 : (S_L1 ∪ S_L1.image (finSucc hn)).card ≤ S_L1.card + (S_L1.image (finSucc hn)).card :=
          Finset.card_union_le _ _
        have h2 : (S_L1 ∪ S_L1.image (finSucc hn) ∪ S_R1.image (finSucc hn)).card ≤
            (S_L1 ∪ S_L1.image (finSucc hn)).card + (S_R1.image (finSucc hn)).card :=
          Finset.card_union_le _ _
        have h3 : BadR.card ≤ (S_L1 ∪ S_L1.image (finSucc hn) ∪ S_R1.image (finSucc hn)).card +
            (S_L1.image (fun x => finSucc hn (finSucc hn x))).card :=
          Finset.card_union_le _ _
        have hi1 : (S_L1.image (finSucc hn)).card ≤ S_L1.card := Finset.card_image_le
        have hi2 : (S_R1.image (finSucc hn)).card ≤ S_R1.card := Finset.card_image_le
        have hi3 : (S_L1.image (fun x => finSucc hn (finSucc hn x))).card ≤ S_L1.card := Finset.card_image_le
        omega
      have hne_v : (S_R0 \ BadR).Nonempty := by
        apply Finset.card_pos.mp
        have hle : S_R0.card ≤ (S_R0 \ BadR).card + BadR.card := by
          have := Finset.card_sdiff_add_card_inter S_R0 BadR
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S_R0) (s₂ := BadR))
          omega
        omega
      rcases hne_v with ⟨v, hv_sd⟩
      rcases Finset.mem_sdiff.mp hv_sd with ⟨hv_R0, hv_nBad⟩
      have hpv_nL1 : finPred hn v ∉ S_L1 := fun h => hv_nBad (by
        apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨finPred hn v, h, finSucc_pred hn v⟩)
      have hpv_nR1 : finPred hn v ∉ S_R1 := fun h => hv_nBad (by
        apply Finset.mem_union_left; apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨finPred hn v, h, finSucc_pred hn v⟩)
      have hppv_nL1 : finPred hn (finPred hn v) ∉ S_L1 := fun h => hv_nBad (by
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨finPred hn (finPred hn v), h, by rw [finSucc_pred, finSucc_pred]⟩)
      have hpv_L : finPred hn v ∈ S_L := (hcovR v hv_R0).2
      have hpv_L0 : finPred hn v ∈ S_L0 := by
        refine Finset.mem_filter.mpr ⟨hpv_L, ?_⟩
        cases h : sing (Fin.castAdd n (finPred hn v))
        · rfl
        · exfalso; exact hpv_nL1 (Finset.mem_filter.mpr ⟨hpv_L, h⟩)
      have hpv_R : finPred hn v ∈ S_R := (hcovL (finPred hn v) hpv_L0).1
      have hpv_R0 : finPred hn v ∈ S_R0 := by
        refine Finset.mem_filter.mpr ⟨hpv_R, ?_⟩
        cases h : sing (Fin.natAdd n (finPred hn v))
        · rfl
        · exfalso; exact hpv_nR1 (Finset.mem_filter.mpr ⟨hpv_R, h⟩)
      have hppv_L : finPred hn (finPred hn v) ∈ S_L := (hcovR (finPred hn v) hpv_R0).2
      have hppv_L0 : finPred hn (finPred hn v) ∈ S_L0 := by
        refine Finset.mem_filter.mpr ⟨hppv_L, ?_⟩
        cases h : sing (Fin.castAdd n (finPred hn (finPred hn v)))
        · rfl
        · exfalso; exact hppv_nL1 (Finset.mem_filter.mpr ⟨hppv_L, h⟩)
      have hphi_not : ∀ c, phi c = !c := fun c => by cases c <;> assumption
      have hF_of_ne : ∀ a ∈ S_L0, ∀ b ∈ S_R0, dcE a b = false → F.eval (List.ofFn (pairFn a b)) = true := by
        intro a ha b hb hne
        have h := hinside a (Finset.filter_subset _ _ ha) b (Finset.filter_subset _ _ hb)
        rw [hphi_not, hne] at h; simpa using h.symm
      set u0 := finPred hn (finPred hn v)
      have hu0_succ : finSucc hn u0 = finPred hn v := finSucc_pred hn (finPred hn v)
      have hu0_ssucc : finSucc hn (finSucc hn u0) = v := by rw [hu0_succ, finSucc_pred]
      have h12 := hF_of_ne u0 hppv_L0 (finPred hn v) hpv_R0 ((hdc_false_iff u0 (finPred hn v)).mpr (Or.inr hu0_succ.symm))
      have h22 := hF_of_ne (finPred hn v) hpv_L0 (finPred hn v) hpv_R0 ((hdc_false_iff _ _).mpr (Or.inl rfl))
      have h21 := hF_of_ne (finPred hn v) hpv_L0 v hv_R0 ((hdc_false_iff _ _).mpr (Or.inr (finSucc_pred hn v).symm))
      have h11_t := hF_p4_LR (finPred hn v) hpv_L0 u0 hppv_L0 v hv_R0 (finPred hn v) hpv_R0 h21 h22 h12
      have h11_eq := hinside u0 (Finset.filter_subset _ _ hppv_L0) v (Finset.filter_subset _ _ hv_R0)
      rw [hphi_not, h11_t] at h11_eq
      have h11_edge : dcE u0 v = true := by
        rw [← hu0_ssucc]
        by_contra hnt
        have hf : dcE u0 (finSucc hn (finSucc hn u0)) = false := by
          cases h : dcE u0 (finSucc hn (finSucc hn u0))
          · rfl
          · exact absurd h hnt
        rcases (hdc_false_iff u0 (finSucc hn (finSucc hn u0))).mp hf with heq | heq
        · have hv := congrArg Fin.val heq
          simp only [finSucc] at hv
          have hu := u0.isLt
          have hmod1 : ((u0.val + 1) % n + 1) % n = (u0.val + 2) % n := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [hmod1] at hv
          by_cases hlt2 : u0.val + 2 < n
          · rw [Nat.mod_eq_of_lt hlt2] at hv; omega
          · have h2eq : (u0.val + 2) % n = u0.val + 2 - n := by
              conv_lhs => rw [show u0.val + 2 = (u0.val + 2 - n) + n by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h2eq] at hv; omega
        · have heq2 := congrArg (finPred hn) heq
          rw [finPred_succ, finPred_succ] at heq2
          have hv := congrArg Fin.val heq2
          simp only [finSucc] at hv
          have hu := u0.isLt
          by_cases hlt1 : u0.val + 1 < n
          · rw [Nat.mod_eq_of_lt hlt1] at hv; omega
          · have : u0.val + 1 = n := by omega
            rw [this, Nat.mod_self] at hv; omega
      rw [h11_edge] at h11_eq; cases h11_eq
    · have hsub : S_R0 ⊆ S_L1 := by
        intro v hv
        have hv_L := hSR0_sub_SL hv
        by_contra hv_nL1
        have hv_L0 : v ∈ S_L0 := by
          refine Finset.mem_filter.mpr ⟨hv_L, ?_⟩
          cases h : sing (Fin.castAdd n v)
          · rfl
          · exfalso; exact hv_nL1 (Finset.mem_filter.mpr ⟨hv_L, h⟩)
        have h := hinside v hv_L v (Finset.filter_subset _ _ hv)
        cases hf : F.eval (List.ofFn (pairFn v v)) <;> simp [hf, hpf, hpt] at h
        · have h0 : dcE v v = false := (hdc_false_iff v v).mpr (Or.inl rfl); rw [h0] at h; cases h
        · have h0 : dcE v v = false := (hdc_false_iff v v).mpr (Or.inl rfl); rw [h0] at h; cases h
      have hle : S_R0.card ≤ S_L1.card := Finset.card_le_card hsub
      omega
  omega

end PEqualNP.Outside.L_meta_20881

theorem PEqualNP.Outside.L_meta_20881 :
∀ (n : ℕ), 4 ≤ n → ∀ (S : Finset (Fin (n + n))) (F : PEqualNP.CircuitLowerBounds.Circuit)
  (b : (Fin (n + n) → Bool) → Bool) (G : Bool → (Fin (n + n) → Bool) → Bool),
  (∀ g ∈ F.gates,
    (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
      g.inputs.length = 2) →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + n) F →
  0 < F.size →
  F.output + 1 = n + n + F.size →
  (∀ i : Fin (n + n), PEqualNP.MetaComplexity.NestedCover.readsIn F (Finset.range F.size) (i : ℕ) =
    if i ∈ S then 1 else 0) →
  (∀ j < F.size, PEqualNP.MetaComplexity.NestedCover.readsIn F (Finset.range F.size) (n + n + j) =
    if j + 1 = F.size then 0 else 1) →
  (∀ x y : Fin (n + n) → Bool, (∀ i, i ∉ S → x i = y i) → b x = b y) →
  (∀ (c : Bool) (x y : Fin (n + n) → Bool), (∀ i, i ∉ S → x i = y i) → G c x = G c y) →
  (∀ (u v : Fin n) (x : Fin (n + n) → Bool),
    x = (fun r : Fin (n + n) => decide ((r : ℕ) = u.val ∨ (r : ℕ) = n + v.val)) →
    decide (v.val ≠ u.val ∧ v.val ≠ (u.val + 1) % n) = G (b x || F.eval (List.ofFn x)) x) →
  S.card ≤ 20 := PEqualNP.Outside.L_meta_20881.main_proof
