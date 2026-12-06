import PEqualNP.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace PEqualNP.Outside.L_meta_21435

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover PEqualNP.SyntacticFold

private def stepWireDC (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private lemma foldl_stepWireDC_len (gs : List Gate) (acc : List Bool) :
    (gs.foldl stepWireDC acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, stepWireDC, List.length_append, List.length_cons, List.length_nil]
    omega

private lemma foldl_stepWireDC_getD_lt (gs : List Gate) (acc : List Bool) {i : ℕ}
    (hi : i < acc.length) :
    (gs.foldl stepWireDC acc).getD i false = acc.getD i false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (stepWireDC acc g).length := by
      simp only [stepWireDC, List.length_append, List.length_singleton]; omega
    rw [ih (stepWireDC acc g) hlt]
    simp only [stepWireDC, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_ge_dc (l : List Bool) {i : ℕ} (hi : l.length ≤ i) :
    l.getD i false = false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

private lemma getD_append_right_dc (l : List Bool) (v : Bool) :
    (l ++ [v]).getD l.length false = v := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl l.length),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private def evalVal (ws : List Bool) : Val → Bool
  | Val.const b => b
  | Val.wire u => ws.getD u false

private def redStep (m : ℕ) (st : List Gate × List Val) (g : Gate) : List Gate × List Val :=
  let rs := g.inputs.map fun i => st.2.getD i (Val.const false)
  match g.op with
  | GateOp.not =>
    match rs.headD (Val.const false) with
    | Val.const b => (st.1, st.2 ++ [Val.const (!b)])
    | Val.wire u => (st.1 ++ [⟨GateOp.not, [u]⟩], st.2 ++ [Val.wire (m + st.1.length)])
  | GateOp.and =>
    if Val.const false ∈ rs then (st.1, st.2 ++ [Val.const false])
    else
      match rs.filterMap Val.wireOf with
      | [] => (st.1, st.2 ++ [Val.const true])
      | [u] => (st.1, st.2 ++ [Val.wire u])
      | u :: v :: _ => (st.1 ++ [⟨GateOp.and, [u, v]⟩], st.2 ++ [Val.wire (m + st.1.length)])
  | GateOp.or =>
    if Val.const true ∈ rs then (st.1, st.2 ++ [Val.const true])
    else
      match rs.filterMap Val.wireOf with
      | [] => (st.1, st.2 ++ [Val.const false])
      | [u] => (st.1, st.2 ++ [Val.wire u])
      | u :: v :: _ => (st.1 ++ [⟨GateOp.or, [u, v]⟩], st.2 ++ [Val.wire (m + st.1.length)])
  | _ => (st.1, st.2 ++ [Val.const false])

private lemma eval_and_reduce (rs : List Val) (ws : List Bool) (hlen : rs.length ≤ 2) :
    (rs.map (evalVal ws)).all id =
      if Val.const false ∈ rs then false
      else match rs.filterMap Val.wireOf with
        | [] => true
        | [u] => ws.getD u false
        | u :: v :: _ => ws.getD u false && ws.getD v false := by
  cases rs with
  | nil => simp
  | cons r1 t1 =>
    cases t1 with
    | nil =>
      cases r1 with
      | const b => cases b <;> simp [evalVal, Val.wireOf, List.filterMap_cons, List.filterMap_nil]
      | wire u => simp [evalVal, Val.wireOf, List.filterMap_cons, List.filterMap_nil]
    | cons r2 t2 =>
      cases t2 with
      | nil =>
        cases r1 with
        | const b1 =>
          cases r2 with
          | const b2 => cases b1 <;> cases b2 <;> simp [evalVal, Val.wireOf, List.filterMap_cons, List.filterMap_nil]
          | wire u2 => cases b1 <;> simp [evalVal, Val.wireOf, List.filterMap_cons, List.filterMap_nil]
        | wire u1 =>
          cases r2 with
          | const b2 => cases b2 <;> simp [evalVal, Val.wireOf, List.filterMap_cons, List.filterMap_nil]
          | wire u2 => simp [evalVal, Val.wireOf, List.filterMap_cons, List.filterMap_nil]
      | cons r3 t3 => simp at hlen

private lemma eval_or_reduce (rs : List Val) (ws : List Bool) (hlen : rs.length ≤ 2) :
    (rs.map (evalVal ws)).any id =
      if Val.const true ∈ rs then true
      else match rs.filterMap Val.wireOf with
        | [] => false
        | [u] => ws.getD u false
        | u :: v :: _ => ws.getD u false || ws.getD v false := by
  cases rs with
  | nil => simp
  | cons r1 t1 =>
    cases t1 with
    | nil =>
      cases r1 with
      | const b => cases b <;> simp [evalVal, Val.wireOf, List.filterMap_cons, List.filterMap_nil]
      | wire u => simp [evalVal, Val.wireOf, List.filterMap_cons, List.filterMap_nil]
    | cons r2 t2 =>
      cases t2 with
      | nil =>
        cases r1 with
        | const b1 =>
          cases r2 with
          | const b2 => cases b1 <;> cases b2 <;> simp [evalVal, Val.wireOf, List.filterMap_cons, List.filterMap_nil]
          | wire u2 => cases b1 <;> simp [evalVal, Val.wireOf, List.filterMap_cons, List.filterMap_nil]
        | wire u1 =>
          cases r2 with
          | const b2 => cases b2 <;> simp [evalVal, Val.wireOf, List.filterMap_cons, List.filterMap_nil]
          | wire u2 => simp [evalVal, Val.wireOf, List.filterMap_cons, List.filterMap_nil]
      | cons r3 t3 => simp at hlen

private lemma eval_not_reduce (rs : List Val) (ws : List Bool) :
    (!((rs.map (evalVal ws)).headD false)) =
      match rs.headD (Val.const false) with
      | Val.const b => !b
      | Val.wire u => !(ws.getD u false) := by
  cases rs with
  | nil => simp
  | cons r1 t1 =>
    cases r1 with
    | const b => simp [evalVal]
    | wire u => simp [evalVal]

private lemma redPass_inv (m : ℕ) (gs : List Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    let st := gs.foldl (redStep m) ([], (List.range m).map Val.wire)
    st.1.length ≤ gs.length ∧
    st.2.length = m + gs.length ∧
    (∀ g ∈ st.1,
      ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∨
      (g.op = GateOp.not ∧ g.inputs.length = 1)) ∧
    ReadsBack m ⟨st.1, 0⟩ ∧
    (∀ w < st.2.length, ∀ u, st.2.getD w (Val.const false) = Val.wire u → u < m + st.1.length) ∧
    (∀ x : List Bool, x.length = m →
      ∀ w, evalVal (st.1.foldl stepWireDC x) (st.2.getD w (Val.const false)) =
        (gs.foldl stepWireDC x).getD w false) := by
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨by simp, by simp, fun _ h => by simp at h, fun _ hj => by simp at hj, ?_, ?_⟩
    · intro w hw u hwu
      simp only [List.foldl_nil, List.length_map, List.length_range] at hw
      simp only [List.foldl_nil, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hw, Option.map_some, Option.getD_some, Val.wire.injEq] at hwu
      subst hwu; simp [hw]
    · intro x hx w
      simp only [List.foldl_nil]
      by_cases hw : w < m
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hw,
          Option.map_some, Option.getD_some, evalVal]
      · have hge : ((List.range m).map Val.wire).length ≤ w := by simp; omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none, evalVal]
        exact (getD_ge_dc x (by omega)).symm
  | append_singleton gs g ih =>
    have hfan_pre : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hfan g' (List.mem_append_left _ hg')
    have hfan_g := hfan g (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨hlen_le, hvlen, hgood, hback, hbound, heval⟩ := ih hfan_pre
    set st0 := gs.foldl (redStep m) ([], (List.range m).map Val.wire)
    have hfold : (gs ++ [g]).foldl (redStep m) ([], (List.range m).map Val.wire) = redStep m st0 g := by
      rw [List.foldl_append]; rfl
    rw [hfold]
    set rs := g.inputs.map (fun i => st0.2.getD i (Val.const false))
    have hrs_len : rs.length ≤ 2 := by simp [rs, hfan_g.2]
    have hrs_bound : ∀ u ∈ rs.filterMap Val.wireOf, u < m + st0.1.length := by
      intro u hu
      rw [List.mem_filterMap] at hu
      rcases hu with ⟨v, hv, hvu⟩
      cases v with
      | const b => simp [Val.wireOf] at hvu
      | wire u' =>
        simp only [Val.wireOf, Option.some.injEq] at hvu
        cases hvu
        simp only [rs, List.mem_map] at hv
        rcases hv with ⟨i, _, hiv⟩
        by_cases hilt : i < st0.2.length
        · exact hbound i hilt u hiv
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hilt),
            Option.getD_none] at hiv
          cases hiv
    have hrs_eval : ∀ x : List Bool, x.length = m →
        g.inputs.map (fun i => (gs.foldl stepWireDC x).getD i false) =
          rs.map (evalVal (st0.1.foldl stepWireDC x)) := by
      intro x hx
      simp only [rs, List.map_map]
      apply List.map_congr_left
      intro i _
      exact (heval x hx i).symm
    -- Helper for emitting no gate: (st0.1, st0.2 ++ [v])
    have hno_emit : ∀ v : Val,
        (∀ u, v = Val.wire u → u < m + st0.1.length) →
        (∀ x : List Bool, x.length = m →
          evalVal (st0.1.foldl stepWireDC x) v =
            g.op.eval (g.inputs.map fun i => (gs.foldl stepWireDC x).getD i false)) →
        st0.1.length ≤ (gs ++ [g]).length ∧
        (st0.2 ++ [v]).length = m + (gs ++ [g]).length ∧
        (∀ g' ∈ st0.1,
          ((g'.op = GateOp.and ∨ g'.op = GateOp.or) ∧ g'.inputs.length = 2) ∨
          (g'.op = GateOp.not ∧ g'.inputs.length = 1)) ∧
        ReadsBack m ⟨st0.1, 0⟩ ∧
        (∀ w < (st0.2 ++ [v]).length, ∀ u, (st0.2 ++ [v]).getD w (Val.const false) = Val.wire u → u < m + st0.1.length) ∧
        (∀ x : List Bool, x.length = m →
          ∀ w, evalVal (st0.1.foldl stepWireDC x) ((st0.2 ++ [v]).getD w (Val.const false)) =
            ((gs ++ [g]).foldl stepWireDC x).getD w false) := by
      intro v hvb hve
      refine ⟨by simp only [List.length_append, List.length_singleton]; omega,
        by simp only [List.length_append, List.length_singleton, hvlen]; omega,
        hgood, hback, ?_, ?_⟩
      · intro w hw u hwu
        simp only [List.length_append, List.length_singleton] at hw
        by_cases hlt : w < st0.2.length
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] at hwu
          exact hbound w hlt u (by simpa [List.getD_eq_getElem?_getD] using hwu)
        · have heq : w = st0.2.length := by omega
          subst heq
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl st0.2.length),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hwu
          exact hvb u hwu
      · intro x hx w
        rw [List.foldl_append]; change evalVal (st0.1.foldl stepWireDC x) _ = (stepWireDC (gs.foldl stepWireDC x) g).getD w false
        have hlen_w : (gs.foldl stepWireDC x).length = st0.2.length := by
          rw [foldl_stepWireDC_len, hx, hvlen]
        rcases lt_trichotomy w st0.2.length with hlt | rfl | hgt
        · have h1 : (st0.2 ++ [v]).getD w (Val.const false) = st0.2.getD w (Val.const false) := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          have h2 : (stepWireDC (gs.foldl stepWireDC x) g).getD w false = (gs.foldl stepWireDC x).getD w false := by
            simp only [stepWireDC, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : w < (gs.foldl stepWireDC x).length)]
          rw [h1, h2]; exact heval x hx w
        · have h1 : (st0.2 ++ [v]).getD st0.2.length (Val.const false) = v := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl st0.2.length),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [h1, ← hlen_w, stepWireDC, getD_append_right_dc]
          exact hve x hx
        · have hge1 : (st0.2 ++ [v]).length ≤ w := by simp only [List.length_append, List.length_singleton]; omega
          have hge2 : (stepWireDC (gs.foldl stepWireDC x) g).length ≤ w := by
            simp only [stepWireDC, List.length_append, List.length_singleton]; omega
          have h1 : (st0.2 ++ [v]).getD w (Val.const false) = Val.const false := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge1, Option.getD_none]
          rw [h1, getD_ge_dc _ hge2]; rfl
    -- Helper for emitting one gate gnew: (st0.1 ++ [gnew], st0.2 ++ [Val.wire (m + st0.1.length)])
    have hemit : ∀ gnew : Gate,
        (((gnew.op = GateOp.and ∨ gnew.op = GateOp.or) ∧ gnew.inputs.length = 2) ∨
          (gnew.op = GateOp.not ∧ gnew.inputs.length = 1)) →
        (∀ i ∈ gnew.inputs, i < m + st0.1.length) →
        (∀ x : List Bool, x.length = m →
          gnew.op.eval (gnew.inputs.map fun i => (st0.1.foldl stepWireDC x).getD i false) =
            g.op.eval (g.inputs.map fun i => (gs.foldl stepWireDC x).getD i false)) →
        (st0.1 ++ [gnew]).length ≤ (gs ++ [g]).length ∧
        (st0.2 ++ [Val.wire (m + st0.1.length)]).length = m + (gs ++ [g]).length ∧
        (∀ g' ∈ st0.1 ++ [gnew],
          ((g'.op = GateOp.and ∨ g'.op = GateOp.or) ∧ g'.inputs.length = 2) ∨
          (g'.op = GateOp.not ∧ g'.inputs.length = 1)) ∧
        ReadsBack m ⟨st0.1 ++ [gnew], 0⟩ ∧
        (∀ w < (st0.2 ++ [Val.wire (m + st0.1.length)]).length, ∀ u,
          (st0.2 ++ [Val.wire (m + st0.1.length)]).getD w (Val.const false) = Val.wire u →
          u < m + (st0.1 ++ [gnew]).length) ∧
        (∀ x : List Bool, x.length = m →
          ∀ w, evalVal ((st0.1 ++ [gnew]).foldl stepWireDC x)
              ((st0.2 ++ [Val.wire (m + st0.1.length)]).getD w (Val.const false)) =
            ((gs ++ [g]).foldl stepWireDC x).getD w false) := by
      intro gnew hgnew_ok hgnew_back hgnew_ev
      refine ⟨by simp only [List.length_append, List.length_singleton]; omega,
        by simp only [List.length_append, List.length_singleton, hvlen]; omega,
        ?_, ?_, ?_, ?_⟩
      · intro g' hg'
        simp only [List.mem_append, List.mem_singleton] at hg'
        rcases hg' with h | rfl
        · exact hgood g' h
        · exact hgnew_ok
      · intro j hj i hi
        simp only [List.length_append, List.length_singleton] at hj
        by_cases hlt : j < st0.1.length
        · have hgd : gateAt ⟨st0.1 ++ [gnew], 0⟩ j = gateAt ⟨st0.1, 0⟩ j := by
            simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          rw [hgd] at hi; exact hback j hlt i hi
        · have heq : j = st0.1.length := by omega
          subst heq
          have hgd : gateAt ⟨st0.1 ++ [gnew], 0⟩ st0.1.length = gnew := by
            simp only [gateAt, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (le_refl st0.1.length), Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
          rw [hgd] at hi; exact hgnew_back i hi
      · intro w hw u hwu
        simp only [List.length_append, List.length_singleton] at hw ⊢
        by_cases hlt : w < st0.2.length
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] at hwu
          have := hbound w hlt u (by simpa [List.getD_eq_getElem?_getD] using hwu)
          omega
        · have heq : w = st0.2.length := by omega
          subst heq
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl st0.2.length),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, Val.wire.injEq] at hwu
          omega
      · intro x hx w
        rw [List.foldl_append, List.foldl_append]
        change evalVal (stepWireDC (st0.1.foldl stepWireDC x) gnew) _ =
          (stepWireDC (gs.foldl stepWireDC x) g).getD w false
        have hlen1 : (st0.1.foldl stepWireDC x).length = m + st0.1.length := by
          rw [foldl_stepWireDC_len, hx]
        have hlen2 : (gs.foldl stepWireDC x).length = st0.2.length := by
          rw [foldl_stepWireDC_len, hx, hvlen]
        rcases lt_trichotomy w st0.2.length with hlt | rfl | hgt
        · have h1 : (st0.2 ++ [Val.wire (m + st0.1.length)]).getD w (Val.const false) = st0.2.getD w (Val.const false) := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          have h2 : (stepWireDC (gs.foldl stepWireDC x) g).getD w false = (gs.foldl stepWireDC x).getD w false := by
            simp only [stepWireDC, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : w < (gs.foldl stepWireDC x).length)]
          rw [h1, h2, ← heval x hx w]
          cases hv : st0.2.getD w (Val.const false) with
          | const b => rfl
          | wire u =>
            have hu : u < (st0.1.foldl stepWireDC x).length := by rw [hlen1]; exact hbound w hlt u hv
            simp only [evalVal, stepWireDC, List.getD_eq_getElem?_getD, List.getElem?_append_left hu]
        · have h1 : (st0.2 ++ [Val.wire (m + st0.1.length)]).getD st0.2.length (Val.const false) =
              Val.wire (m + st0.1.length) := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl st0.2.length),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [h1, evalVal, ← hlen1, ← hlen2, stepWireDC, stepWireDC,
            getD_append_right_dc, getD_append_right_dc]
          exact hgnew_ev x hx
        · have hge1 : (st0.2 ++ [Val.wire (m + st0.1.length)]).length ≤ w := by
            simp only [List.length_append, List.length_singleton]; omega
          have hge2 : (stepWireDC (gs.foldl stepWireDC x) g).length ≤ w := by
            simp only [stepWireDC, List.length_append, List.length_singleton]; omega
          have h1 : (st0.2 ++ [Val.wire (m + st0.1.length)]).getD w (Val.const false) = Val.const false := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge1, Option.getD_none]
          rw [h1, getD_ge_dc _ hge2]; rfl
    -- Case split on g.op ∈ {and, or, not}
    have hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by
      simpa using hfan_g.1
    rcases hop with hop | hop | hop
    · -- AND
      simp only [redStep, hop]
      by_cases hf : Val.const false ∈ rs
      · rw [if_pos hf]
        exact hno_emit (Val.const false) (fun _ h => by cases h) (fun x hx => by
          rw [hop, GateOp.eval, hrs_eval x hx, eval_and_reduce rs _ hrs_len, if_pos hf]; rfl)
      · rw [if_neg hf]
        cases hw : rs.filterMap Val.wireOf with
        | nil =>
          exact hno_emit (Val.const true) (fun _ h => by cases h) (fun x hx => by
            rw [hop, GateOp.eval, hrs_eval x hx, eval_and_reduce rs _ hrs_len, if_neg hf, hw]; rfl)
        | cons u rest =>
          cases rest with
          | nil =>
            exact hno_emit (Val.wire u)
              (fun u' h => by cases h; exact hrs_bound u (by rw [hw]; simp))
              (fun x hx => by
                rw [hop, GateOp.eval, hrs_eval x hx, eval_and_reduce rs _ hrs_len, if_neg hf, hw]; rfl)
          | cons v rest2 =>
            exact hemit ⟨GateOp.and, [u, v]⟩ (Or.inl ⟨Or.inl rfl, rfl⟩)
              (fun i hi => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                rcases hi with h | h
                · rw [h]; exact hrs_bound u (by rw [hw]; simp)
                · rw [h]; exact hrs_bound v (by rw [hw]; simp))
              (fun x hx => by
                rw [hop, GateOp.eval, GateOp.eval, hrs_eval x hx, eval_and_reduce rs _ hrs_len, if_neg hf, hw]
                simp)
    · -- OR
      simp only [redStep, hop]
      by_cases ht : Val.const true ∈ rs
      · rw [if_pos ht]
        exact hno_emit (Val.const true) (fun _ h => by cases h) (fun x hx => by
          rw [hop, GateOp.eval, hrs_eval x hx, eval_or_reduce rs _ hrs_len, if_pos ht]; rfl)
      · rw [if_neg ht]
        cases hw : rs.filterMap Val.wireOf with
        | nil =>
          exact hno_emit (Val.const false) (fun _ h => by cases h) (fun x hx => by
            rw [hop, GateOp.eval, hrs_eval x hx, eval_or_reduce rs _ hrs_len, if_neg ht, hw]; rfl)
        | cons u rest =>
          cases rest with
          | nil =>
            exact hno_emit (Val.wire u)
              (fun u' h => by cases h; exact hrs_bound u (by rw [hw]; simp))
              (fun x hx => by
                rw [hop, GateOp.eval, hrs_eval x hx, eval_or_reduce rs _ hrs_len, if_neg ht, hw]; rfl)
          | cons v rest2 =>
            exact hemit ⟨GateOp.or, [u, v]⟩ (Or.inl ⟨Or.inr rfl, rfl⟩)
              (fun i hi => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                rcases hi with h | h
                · rw [h]; exact hrs_bound u (by rw [hw]; simp)
                · rw [h]; exact hrs_bound v (by rw [hw]; simp))
              (fun x hx => by
                rw [hop, GateOp.eval, GateOp.eval, hrs_eval x hx, eval_or_reduce rs _ hrs_len, if_neg ht, hw]
                simp)
    · -- NOT
      simp only [redStep, hop]
      cases hh : rs.headD (Val.const false) with
      | const b =>
        exact hno_emit (Val.const (!b)) (fun _ h => by cases h) (fun x hx => by
          rw [hop, GateOp.eval, hrs_eval x hx, eval_not_reduce rs _, hh]; rfl)
      | wire u =>
        have hu_mem : u ∈ rs.filterMap Val.wireOf := by
          cases hrs : rs with
          | nil => rw [hrs] at hh; simp at hh
          | cons r0 _ =>
            rw [hrs] at hh; simp only [List.headD_cons] at hh; subst hh
            rw [List.mem_filterMap]; exact ⟨Val.wire u, List.mem_cons_self, rfl⟩
        exact hemit ⟨GateOp.not, [u]⟩ (Or.inr ⟨rfl, rfl⟩)
          (fun i hi => by
            simp only [List.mem_singleton] at hi; rw [hi]; exact hrs_bound u hu_mem)
          (fun x hx => by
            rw [hop, GateOp.eval, GateOp.eval, hrs_eval x hx, eval_not_reduce rs _, hh]; simp)

-- Delete an unread gate k < D.size (assuming D.output ≠ m + k and ReadsBack m D)
private lemma delete_unread_gate (m : ℕ) (D : Circuit) (k : ℕ)
    (hfan : FanInTwo D) (hback : ReadsBack m D)
    (hk : k < D.size) (hout_ne : D.output ≠ m + k)
    (hunread : readsIn D (Finset.range D.size) (m + k) = 0) :
    ∃ D' : Circuit, FanInTwo D' ∧ D'.size + 1 = D.size ∧
      ∀ x : List Bool, x.length = m → D'.eval x = D.eval x := by
  let shift : ℕ → ℕ := fun w => if m + k < w then w - 1 else w
  let gs1 := D.gates.take k
  let gs2 : List Gate := (D.gates.drop (k + 1)).map fun g => ⟨g.op, g.inputs.map shift⟩
  set D' : Circuit := ⟨gs1 ++ gs2, shift D.output⟩
  have hno_read : ∀ j < D.size, m + k ∉ (gateAt D j).inputs := by
    intro j hj hmem
    have hc : 1 ≤ (gateAt D j).inputs.count (m + k) := List.count_pos_iff.mpr hmem
    have hle : (gateAt D j).inputs.count (m + k) ≤ readsIn D (Finset.range D.size) (m + k) :=
      Finset.single_le_sum (f := fun t => (gateAt D t).inputs.count (m + k))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
    omega
  refine ⟨D', ?_, ?_, ?_⟩
  · -- FanInTwo D'
    intro g hg
    simp only [D', gs1, gs2, List.mem_append, List.mem_map] at hg
    rcases hg with h1 | ⟨g0, hg0, rfl⟩
    · exact hfan g (List.mem_of_mem_take h1)
    · rcases hfan g0 (List.mem_of_mem_drop hg0) with ⟨hop, hlen⟩
      exact ⟨hop, by simpa using hlen⟩
  · -- D'.size + 1 = D.size
    simp only [D', Circuit.size, gs1, gs2, List.length_append, List.length_take,
      List.length_map, List.length_drop]
    have hkl : k < D.gates.length := hk
    omega
  · -- D'.eval x = D.eval x
    intro x hx
    set wPre := gs1.foldl stepWireDC x
    have hD_split : D.gates = gs1 ++ [gateAt D k] ++ D.gates.drop (k + 1) := by
      have h1 : D.gates = D.gates.take k ++ D.gates.drop k := (List.take_append_drop k D.gates).symm
      have h2 : D.gates.drop k = gateAt D k :: D.gates.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons hk]
        congr 1
        simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      conv_lhs => rw [h1, h2]
      simp [gs1]
    set wMid := (gs1 ++ [gateAt D k]).foldl stepWireDC x
    have hwPre_len : wPre.length = m + k := by
      rw [foldl_stepWireDC_len, hx, List.length_take]; have : k < D.gates.length := hk; omega
    have hwMid_len : wMid.length = m + k + 1 := by
      rw [foldl_stepWireDC_len, hx, List.length_append, List.length_take, List.length_singleton]
      have : k < D.gates.length := hk; omega
    have hsync0 : ∀ w, w ≠ m + k → wPre.getD (shift w) false = wMid.getD w false := by
      intro w hne
      rcases lt_trichotomy w (m + k) with hlt | heq | hgt
      · have hsh : shift w = w := if_neg (by omega)
        have hmid : wMid = stepWireDC wPre (gateAt D k) := by
          simp only [wMid, wPre, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hsh, hmid]
        simp only [stepWireDC, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : w < wPre.length)]
      · exact absurd heq hne
      · have hsh : shift w = w - 1 := if_pos hgt
        rw [hsh, getD_ge_dc wPre (by omega), getD_ge_dc wMid (by omega)]
    have hsync_tail : ∀ (tl : List Gate) (acc1 acc2 : List Bool),
        acc1.length + 1 = acc2.length → m + k ≤ acc1.length →
        (∀ g ∈ tl, m + k ∉ g.inputs) →
        (∀ w, w ≠ m + k → acc1.getD (shift w) false = acc2.getD w false) →
        ∀ w, w ≠ m + k →
          ((tl.map fun g => ⟨g.op, g.inputs.map shift⟩).foldl stepWireDC acc1).getD (shift w) false =
            (tl.foldl stepWireDC acc2).getD w false := by
      intro tl
      induction tl with
      | nil => intro acc1 acc2 _ _ _ hs w hw; exact hs w hw
      | cons g tl ih =>
        intro acc1 acc2 hlen hge hno hs w hw
        simp only [List.map_cons, List.foldl_cons]
        have hval : g.op.eval ((g.inputs.map shift).map fun i => acc1.getD i false) =
            g.op.eval (g.inputs.map fun i => acc2.getD i false) := by
          congr 1
          rw [List.map_map]
          apply List.map_congr_left
          intro i hi
          have hine : i ≠ m + k := fun heq => hno g List.mem_cons_self (heq ▸ hi)
          exact hs i hine
        apply ih (stepWireDC acc1 ⟨g.op, g.inputs.map shift⟩) (stepWireDC acc2 g)
          (by simp only [stepWireDC, List.length_append, List.length_singleton]; omega)
          (by simp only [stepWireDC, List.length_append, List.length_singleton]; omega)
          (fun g' hg' => hno g' (List.mem_cons_of_mem g hg'))
          _ w hw
        intro u hune
        rcases lt_trichotomy u acc2.length with hlt | rfl | hgt
        · have hu1 : shift u < acc1.length := by
            simp only [shift]; split_ifs <;> omega
          simp only [stepWireDC, List.getD_eq_getElem?_getD,
            List.getElem?_append_left hu1, List.getElem?_append_left hlt]
          simpa [List.getD_eq_getElem?_getD] using hs u hune
        · have hsh : shift acc2.length = acc1.length := by
            simp only [shift, if_pos (by omega : m + k < acc2.length)]; omega
          rw [hsh, stepWireDC, stepWireDC, getD_append_right_dc, getD_append_right_dc, hval]
        · have hge1 : (stepWireDC acc1 ⟨g.op, g.inputs.map shift⟩).length ≤ shift u := by
            simp only [shift, stepWireDC, List.length_append, List.length_singleton]
            split_ifs <;> omega
          have hge2 : (stepWireDC acc2 g).length ≤ u := by
            simp only [stepWireDC, List.length_append, List.length_singleton]; omega
          rw [getD_ge_dc _ hge1, getD_ge_dc _ hge2]
    have hno_drop : ∀ g ∈ D.gates.drop (k + 1), m + k ∉ g.inputs := by
      intro g hg
      rw [List.mem_iff_getElem] at hg
      rcases hg with ⟨t, ht, rfl⟩
      simp only [List.length_drop] at ht
      have hidx : k + 1 + t < D.size := by change k + 1 + t < D.gates.length; omega
      have hgd : (D.gates.drop (k + 1))[t] = gateAt D (k + 1 + t) := by
        simp only [List.getElem_drop, gateAt, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hidx, Option.getD_some]
        rfl
      rw [hgd]
      exact hno_read (k + 1 + t) hidx
    have hfin := hsync_tail (D.gates.drop (k + 1)) wPre wMid (by omega) (by omega) hno_drop hsync0 D.output hout_ne
    change ((gs1 ++ gs2).foldl stepWireDC x).getD (shift D.output) false =
      (D.gates.foldl stepWireDC x).getD D.output false
    rw [List.foldl_append]
    conv_rhs => rw [hD_split, List.foldl_append]
    exact hfin

private lemma main_proof :
∀ (n : ℕ), 3 ≤ n → ∀ (C : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.Represents.Represents (fun u1 v1 : Fin n => decide (v1.val ≠ u1.val ∧ v1.val ≠ (u1.val + 1) % n)) C →
  ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo D ∧
    PEqualNP.Represents.Represents (fun u2 v2 : Fin n => decide (v2.val ≠ u2.val ∧ v2.val ≠ (u2.val + 1) % n)) D ∧
    D.size ≤ C.size ∧
    (∀ E : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo E →
      PEqualNP.Represents.Represents (fun u3 v3 : Fin n => decide (v3.val ≠ u3.val ∧ v3.val ≠ (u3.val + 1) % n)) E →
      D.size ≤ E.size) ∧
    (∀ g ∈ D.gates,
      ((g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
          g.inputs.length = 2) ∨
        (g.op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ g.inputs.length = 1)) ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + n) D ∧
    0 < D.size ∧ D.output + 1 = n + n + D.size ∧
    (∀ j < D.size,
      (PEqualNP.MetaComplexity.NestedCover.readsIn D (Finset.range D.size) (n + n + j) = 0 ↔ j + 1 = D.size)) := by
  intro n hn C hCfan hCrep
  let dc : Fin n → Fin n → Bool := fun u v => decide (v.val ≠ u.val ∧ v.val ≠ (u.val + 1) % n)
  -- Pick a minimum-size FanInTwo circuit representing dc
  have hex : ∃ s, ∃ D0 : Circuit, FanInTwo D0 ∧ Represents dc D0 ∧ D0.size = s :=
    ⟨C.size, C, hCfan, hCrep, rfl⟩
  classical
  set sMin := Nat.find hex
  obtain ⟨D0, hD0fan, hD0rep, hD0sz⟩ := Nat.find_spec hex
  have hsMin_le : ∀ E : Circuit, FanInTwo E → Represents dc E → sMin ≤ E.size :=
    fun E hEf hEr => Nat.find_min' hex ⟨E, hEf, hEr, rfl⟩
  -- Fold D0 via redPass_inv
  obtain ⟨hD1_le, hD1_vlen, hD1_good, hD1_back, hD1_bound, hD1_eval⟩ := redPass_inv (n + n) D0.gates hD0fan
  set st := D0.gates.foldl (redStep (n + n)) ([], (List.range (n + n)).map Val.wire)
  -- Show st.2.getD D0.output (Val.const false) must be Val.wire out' (cannot be constant since dc has both 0 and 1!)
  have hdc00 : dc ⟨0, by omega⟩ ⟨0, by omega⟩ = false := by simp [dc]
  have hdc02 : dc ⟨0, by omega⟩ ⟨2, by omega⟩ = true := by
    have hmod : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
    simp only [dc, decide_eq_true_eq, hmod]
    omega
  have hout_wire : ∃ out', st.2.getD D0.output (Val.const false) = Val.wire out' ∧ out' < (n + n) + st.1.length := by
    cases hv : st.2.getD D0.output (Val.const false) with
    | const b =>
      exfalso
      let u0 : Fin n := ⟨0, by omega⟩
      let v2 : Fin n := ⟨2, by omega⟩
      have h00 := hD1_eval (oneEach u0 u0) (by simp [oneEach]) D0.output
      have h02 := hD1_eval (oneEach u0 v2) (by simp [oneEach]) D0.output
      rw [hv, evalVal] at h00 h02
      have r00 : (D0.gates.foldl stepWireDC (oneEach u0 u0)).getD D0.output false = false := by
        have hr := hD0rep u0 u0
        change (D0.gates.foldl stepWireDC (oneEach u0 u0)).getD D0.output false = dc u0 u0 at hr
        rw [hr]; exact hdc00
      have r02 : (D0.gates.foldl stepWireDC (oneEach u0 v2)).getD D0.output false = true := by
        have hr := hD0rep u0 v2
        change (D0.gates.foldl stepWireDC (oneEach u0 v2)).getD D0.output false = dc u0 v2 at hr
        rw [hr]; exact hdc02
      rw [r00] at h00; rw [r02] at h02; rw [h00] at h02; cases h02
    | wire out' =>
      by_cases hlt : D0.output < st.2.length
      · exact ⟨out', rfl, hD1_bound D0.output hlt out' hv⟩
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hlt),
          Option.getD_none] at hv
        cases hv
  rcases hout_wire with ⟨out', hout_val, hout_lt⟩
  set D : Circuit := ⟨st.1, out'⟩
  have hD_fan : FanInTwo D := by
    intro g hg
    rcases hD1_good g hg with ⟨h1 | h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hD_rep : Represents dc D := by
    intro u v
    have hev := hD1_eval (oneEach u v) (by simp [oneEach]) D0.output
    rw [hout_val, evalVal] at hev
    have hr := hD0rep u v
    change (D0.gates.foldl stepWireDC (oneEach u v)).getD D0.output false = dc u v at hr
    change (st.1.foldl stepWireDC (oneEach u v)).getD out' false = dc u v
    exact hev.trans hr
  have hD_min : ∀ E : Circuit, FanInTwo E → Represents dc E → D.size ≤ E.size := by
    intro E hEf hEr
    have h1 := hsMin_le E hEf hEr
    have h2 : D.size ≤ sMin := by change st.1.length ≤ Nat.find hex; rw [← hD0sz]; exact hD1_le
    omega
  have hD_pos : 0 < D.size := by
    by_contra h0
    have hnil : D.gates = [] := List.eq_nil_of_length_eq_zero (by change D.size = 0; omega)
    have hev : ∀ u v : Fin n, dc u v = (oneEach u v).getD D.output false := by
      intro u v
      have hr := hD_rep u v
      simp only [Circuit.eval, Circuit.wires, hnil, List.foldl_nil] at hr
      exact hr.symm
    by_cases h1 : D.output < n
    · -- output is left wire u0: pick u ≠ u0, has an edge!
      let u0 : Fin n := ⟨D.output, h1⟩
      let u1 : Fin n := ⟨(D.output + 1) % n, Nat.mod_lt _ (by omega)⟩
      let v1 : Fin n := ⟨(u1.val + 2) % n, Nat.mod_lt _ (by omega)⟩
      have hu_ne : u1.val ≠ D.output := by
        simp only [u1]
        by_cases hlast : D.output + 1 < n
        · rw [Nat.mod_eq_of_lt hlast]; omega
        · have : D.output + 1 = n := by omega
          rw [this, Nat.mod_self]; omega
      have hfalse : (oneEach u1 v1).getD D.output false = false := by
        simp only [oneEach, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simp; omega)]
        simp only [List.getElem?_ofFn, h1, dite_true, Option.getD_some, decide_eq_false_iff_not, Fin.ext_iff]
        exact hu_ne.symm
      have htrue : dc u1 v1 = true := by
        simp only [dc, v1, decide_eq_true_eq]
        have hu1 := u1.isLt
        constructor
        · by_cases h2 : u1.val + 2 < n
          · rw [Nat.mod_eq_of_lt h2]; omega
          · have h2eq : (u1.val + 2) % n = u1.val + 2 - n := by
              conv_lhs => rw [show u1.val + 2 = (u1.val + 2 - n) + n by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h2eq]; omega
        · by_cases h2 : u1.val + 2 < n
          · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega)]; omega
          · have h2eq : (u1.val + 2) % n = u1.val + 2 - n := by
              conv_lhs => rw [show u1.val + 2 = (u1.val + 2 - n) + n by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h2eq]
            by_cases h1' : u1.val + 1 < n
            · rw [Nat.mod_eq_of_lt h1']; omega
            · have : u1.val + 1 = n := by omega
              rw [this, Nat.mod_self]; omega
      have h := hev u1 v1; rw [htrue, hfalse] at h; cases h
    · by_cases h2 : D.output < n + n
      · -- output is right wire n + v0: pick v ≠ v0, has an edge!
        let v1 : Fin n := ⟨(D.output - n + 1) % n, Nat.mod_lt _ (by omega)⟩
        let u1 : Fin n := ⟨(v1.val + 1) % n, Nat.mod_lt _ (by omega)⟩
        have hv_ne : v1.val ≠ D.output - n := by
          simp only [v1]
          by_cases hlast : D.output - n + 1 < n
          · rw [Nat.mod_eq_of_lt hlast]; omega
          · have : D.output - n + 1 = n := by omega
            rw [this, Nat.mod_self]; omega
        have hfalse : (oneEach u1 v1).getD D.output false = false := by
          simp only [oneEach, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by simp; omega)]
          simp only [List.length_ofFn, List.getElem?_ofFn, show D.output - n < n by omega,
            dite_true, Option.getD_some, decide_eq_false_iff_not, Fin.ext_iff]
          exact hv_ne.symm
        have htrue : dc u1 v1 = true := by
          simp only [dc, u1, decide_eq_true_eq]
          have hv1 := v1.isLt
          have hmod2 : ((v1.val + 1) % n + 1) % n = (v1.val + 2) % n := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [hmod2]
          constructor
          · by_cases hl1 : v1.val + 1 < n
            · rw [Nat.mod_eq_of_lt hl1]; omega
            · have : v1.val + 1 = n := by omega
              rw [this, Nat.mod_self]; omega
          · by_cases hl2 : v1.val + 2 < n
            · rw [Nat.mod_eq_of_lt hl2]; omega
            · have h2eq : (v1.val + 2) % n = v1.val + 2 - n := by
                conv_lhs => rw [show v1.val + 2 = (v1.val + 2 - n) + n by omega]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [h2eq]; omega
        have h := hev u1 v1; rw [htrue, hfalse] at h; cases h
      · have h := hev ⟨0, by omega⟩ ⟨2, by omega⟩
        rw [hdc02, getD_ge_dc _ (by simp [oneEach]; omega)] at h; cases h
  have hD_back : ReadsBack (n + n) D := hD1_back
  -- No non-output gate can be unread!
  have hread_nonout : ∀ j < D.size, D.output ≠ (n + n) + j →
      readsIn D (Finset.range D.size) ((n + n) + j) ≠ 0 := by
    intro j hj hne hzero
    rcases delete_unread_gate (n + n) D j hD_fan hD_back hj hne hzero with ⟨D', hD'f, hD'sz, hD'ev⟩
    have hD'rep : Represents dc D' := fun u v => by
      rw [hD'ev (oneEach u v) (by simp [oneEach])]; exact hD_rep u v
    have hle := hD_min D' hD'f hD'rep
    omega
  -- The last gate D.size - 1 is NEVER read by any gate (by ReadsBack)!
  have hlast_unread : readsIn D (Finset.range D.size) ((n + n) + (D.size - 1)) = 0 := by
    unfold readsIn
    apply Finset.sum_eq_zero
    intro j hj
    have hj_lt : j < D.size := Finset.mem_range.mp hj
    rw [List.count_eq_zero]
    intro hmem
    have hlt := hD_back j hj_lt _ hmem
    omega
  -- Therefore D.output MUST be (n + n) + (D.size - 1)!
  have hD_out : D.output + 1 = n + n + D.size := by
    by_contra hne
    have hne' : D.output ≠ (n + n) + (D.size - 1) := by omega
    exact hread_nonout (D.size - 1) (by omega) hne' hlast_unread
  -- And readsIn (n + n + j) = 0 ↔ j + 1 = D.size!
  have hD_reads : ∀ j < D.size, readsIn D (Finset.range D.size) (n + n + j) = 0 ↔ j + 1 = D.size := by
    intro j hj
    constructor
    · intro h0
      by_contra hne
      have hne_out : D.output ≠ (n + n) + j := by omega
      exact hread_nonout j hj hne_out h0
    · intro heq
      have hjeq : j = D.size - 1 := by omega
      rw [hjeq]; exact hlast_unread
  exact ⟨D, hD_fan, hD_rep, hD_min C hCfan hCrep, hD_min, hD1_good, hD_back, hD_pos, hD_out, hD_reads⟩

end PEqualNP.Outside.L_meta_21435

theorem PEqualNP.Outside.L_meta_21435 :
∀ (n : ℕ), 3 ≤ n → ∀ (C : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.Represents.Represents (fun u1 v1 : Fin n => decide (v1.val ≠ u1.val ∧ v1.val ≠ (u1.val + 1) % n)) C →
  ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo D ∧
    PEqualNP.Represents.Represents (fun u2 v2 : Fin n => decide (v2.val ≠ u2.val ∧ v2.val ≠ (u2.val + 1) % n)) D ∧
    D.size ≤ C.size ∧
    (∀ E : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo E →
      PEqualNP.Represents.Represents (fun u3 v3 : Fin n => decide (v3.val ≠ u3.val ∧ v3.val ≠ (u3.val + 1) % n)) E →
      D.size ≤ E.size) ∧
    (∀ g ∈ D.gates,
      ((g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
          g.inputs.length = 2) ∨
        (g.op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ g.inputs.length = 1)) ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n + n) D ∧
    0 < D.size ∧ D.output + 1 = n + n + D.size ∧
    (∀ j < D.size,
      (PEqualNP.MetaComplexity.NestedCover.readsIn D (Finset.range D.size) (n + n + j) = 0 ↔ j + 1 = D.size)) := PEqualNP.Outside.L_meta_21435.main_proof
