import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_2013

private def canon {n : Nat} (u v : Fin n) : Fin n × Fin n :=
  if u < v then (u, v) else (v, u)

private lemma canon_symm {n : Nat} (u v : Fin n) : canon u v = canon v u := by
  unfold canon
  by_cases h1 : u < v
  · have h2 : ¬ v < u := lt_asymm h1
    simp [h1, h2]
  · by_cases h2 : v < u
    · simp [h1, h2]
    · have heq : u = v := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      subst heq; simp

private lemma canon_fst_lt_snd {n : Nat} {u v : Fin n} (h : u ≠ v) :
    (canon u v).1 < (canon u v).2 := by
  unfold canon
  rcases lt_or_gt_of_ne h with hlt | hgt
  · simp [hlt]
  · have hnl : ¬ u < v := lt_asymm hgt
    simp [hnl, hgt]

private lemma canon_eq_self {n : Nat} {e : Fin n × Fin n} (h : e.1 < e.2) :
    canon e.1 e.2 = e := by
  cases e with
  | mk a b => simp [canon, h]

private lemma canon_eq_iff {n : Nat} {a b c d : Fin n} :
    canon a b = canon c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold canon
  split_ifs with h1 h2 h2
  · constructor
    · intro h; left; exact Prod.mk.inj h
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact absurd (lt_trans h1 h2) (lt_irrefl _)
  · constructor
    · intro h; right; exact Prod.mk.inj h
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact absurd h1 h2
      · rfl
  · constructor
    · intro h; right; exact (Prod.mk.inj h).symm
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact absurd h2 h1
      · rfl
  · constructor
    · intro h; left; exact (Prod.mk.inj h).symm
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · have : a = b := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        subst this; rfl

private lemma mem_canon_endpoints {n : Nat} {a b u v : Fin n}
    (h : canon a b = canon u v) : (a = u ∨ a = v) ∧ (b = u ∨ b = v) := by
  rw [canon_eq_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private def walkEdges {n : Nat} {T : SimpleGraph (Fin n)} :
    ∀ {u v : Fin n}, T.Walk u v → List (Fin n × Fin n)
  | _, _, .nil => []
  | a, _, @SimpleGraph.Walk.cons _ _ _ b _ _ q => canon a b :: walkEdges q

private lemma walkEdges_append {n : Nat} {T : SimpleGraph (Fin n)}
    {u v w : Fin n} (p : T.Walk u v) (q : T.Walk v w) :
    walkEdges (p.append q) = walkEdges p ++ walkEdges q := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [walkEdges, ih]

private lemma walkEdges_reverse {n : Nat} {T : SimpleGraph (Fin n)}
    {u v : Fin n} (p : T.Walk u v) :
    walkEdges p.reverse = (walkEdges p).reverse := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    simp [SimpleGraph.Walk.reverse_cons, walkEdges, walkEdges_append, ih, canon_symm]

private lemma mem_support_of_mem_walkEdges {n : Nat} {T : SimpleGraph (Fin n)}
    {u v : Fin n} {p : T.Walk u v} {e : Fin n × Fin n} (he : e ∈ walkEdges p) :
    e.1 ∈ p.support ∧ e.2 ∈ p.support := by
  induction p with
  | nil => simp [walkEdges] at he
  | @cons a b _ h q ih =>
    simp [walkEdges] at he
    rcases he with rfl | he
    · unfold canon
      split_ifs <;> simp [SimpleGraph.Walk.start_mem_support]
    · obtain ⟨h1, h2⟩ := ih he
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

private lemma walkEdges_adj {n : Nat} {T : SimpleGraph (Fin n)}
    {u v : Fin n} {p : T.Walk u v} {e : Fin n × Fin n} (he : e ∈ walkEdges p) :
    e.1 < e.2 ∧ T.Adj e.1 e.2 := by
  induction p with
  | nil => simp [walkEdges] at he
  | @cons a b _ h q ih =>
    simp [walkEdges] at he
    rcases he with rfl | he
    · refine ⟨canon_fst_lt_snd (T.ne_of_adj h), ?_⟩
      unfold canon
      split_ifs
      · exact h
      · exact h.symm
    · exact ih he

private lemma walkEdges_nodup {n : Nat} {T : SimpleGraph (Fin n)}
    {u v : Fin n} {p : T.Walk u v} (hp : p.IsPath) : (walkEdges p).Nodup := by
  induction p with
  | nil => simp [walkEdges]
  | @cons a b _ h q ih =>
    have hnd := hp.support_nodup
    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    have hq : q.IsPath := hp.of_cons
    rw [walkEdges, List.nodup_cons]
    refine ⟨?_, ih hq⟩
    intro hmem
    obtain ⟨h1, h2⟩ := mem_support_of_mem_walkEdges hmem
    unfold canon at h1 h2
    split_ifs at h1 h2
    · exact hnd.1 h1
    · exact hnd.1 h2

private lemma walkEdges_length {n : Nat} {T : SimpleGraph (Fin n)}
    {u v : Fin n} (p : T.Walk u v) : (walkEdges p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ q ih => simp [walkEdges, ih]

private lemma list_sum_map_eq_finset_sum {α : Type*} [DecidableEq α]
    {l : List α} (hl : l.Nodup) (f : α → Nat) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using hl.1), ih hl.2]

private lemma walk_first_hit {n : Nat} {T : SimpleGraph (Fin n)}
    {u v : Fin n} (p : T.Walk u v) (hp : p.IsPath)
    (S : List (Fin n)) (hv : v ∈ S) :
    ∃ x : Fin n, ∃ hx : x ∈ p.support, x ∈ S ∧
      ∀ y ∈ (p.takeUntil x hx).support, y ∈ S → y = x := by
  classical
  induction p with
  | nil =>
    exact ⟨_, List.mem_cons_self, hv, fun y hy _ => by
      simp at hy; exact hy⟩
  | @cons a b _ h q ih =>
    by_cases ha : a ∈ S
    · refine ⟨a, SimpleGraph.Walk.start_mem_support _, ha, fun y hy _ => ?_⟩
      simp at hy; exact hy
    · obtain ⟨x, hx, hxS, hmin⟩ := ih hp.of_cons hv
      have hx' : x ∈ (SimpleGraph.Walk.cons h q).support := List.mem_cons_of_mem _ hx
      have hne : a ≠ x := fun heq => ha (heq ▸ hxS)
      refine ⟨x, hx', hxS, fun y hy hyS => ?_⟩
      rw [SimpleGraph.Walk.takeUntil_cons hx hne] at hy
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact absurd hyS ha
      · exact hmin y hy hyS

section TreeCtx

variable {n : Nat} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (hT : T.IsTree)

private noncomputable def tpath (u v : Fin n) : T.Walk u v :=
  (hT.existsUnique_path u v).choose

private lemma tpath_isPath (u v : Fin n) : (tpath hT u v).IsPath :=
  (hT.existsUnique_path u v).choose_spec.1

private lemma tpath_unique {u v : Fin n} {p : T.Walk u v} (hp : p.IsPath) :
    p = tpath hT u v :=
  (hT.existsUnique_path u v).choose_spec.2 p hp

private lemma tpath_self (u : Fin n) : tpath hT u u = .nil :=
  (tpath_unique hT .nil).symm

private lemma tpath_reverse (u v : Fin n) :
    (tpath hT u v).reverse = tpath hT v u :=
  tpath_unique hT (tpath_isPath hT u v).reverse

private lemma tpath_adj {u v : Fin n} (h : T.Adj u v) :
    tpath hT u v = .cons h .nil :=
  (tpath_unique hT (SimpleGraph.Walk.IsPath.cons .nil (by simp [T.ne_of_adj h]))).symm

private noncomputable def pathEdges (u v : Fin n) : Finset (Fin n × Fin n) :=
  (walkEdges (tpath hT u v)).toFinset

private lemma pathEdges_self (u : Fin n) : pathEdges hT u u = ∅ := by
  simp [pathEdges, tpath_self, walkEdges]

private lemma pathEdges_symm (u v : Fin n) : pathEdges hT u v = pathEdges hT v u := by
  unfold pathEdges
  rw [← tpath_reverse hT u v, walkEdges_reverse]
  ext e; simp

private lemma pathEdges_adj {u v : Fin n} (h : T.Adj u v) :
    pathEdges hT u v = {canon u v} := by
  simp [pathEdges, tpath_adj hT h, walkEdges]

private lemma pathEdges_card_eq_length (u v : Fin n) :
    (pathEdges hT u v).card = (tpath hT u v).length := by
  unfold pathEdges
  rw [List.toFinset_card_of_nodup (walkEdges_nodup (tpath_isPath hT u v)), walkEdges_length]

private lemma pathEdges_nonempty {u v : Fin n} (hne : u ≠ v) :
    (pathEdges hT u v).Nonempty := by
  have hlen : 0 < (tpath hT u v).length := by
    cases hp : tpath hT u v with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  rw [← Finset.card_pos, pathEdges_card_eq_length]
  exact hlen

private lemma mem_E_of_mem_pathEdges {u v : Fin n} {e : Fin n × Fin n}
    (he : e ∈ pathEdges hT u v) :
    e ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2) := by
  rw [pathEdges, List.mem_toFinset] at he
  simpa using walkEdges_adj he

private lemma tpath_split_of_mem_support {u v x : Fin n}
    (hx : x ∈ (tpath hT u v).support) :
    (tpath hT u x).append (tpath hT x v) = tpath hT u v := by
  have h1 : (tpath hT u v).takeUntil x hx = tpath hT u x :=
    tpath_unique hT ((tpath_isPath hT u v).takeUntil hx)
  have h2 : (tpath hT u v).dropUntil x hx = tpath hT x v :=
    tpath_unique hT ((tpath_isPath hT u v).dropUntil hx)
  rw [← h1, ← h2]
  exact SimpleGraph.Walk.take_spec (tpath hT u v) hx

private lemma pathEdges_split_of_mem_support {u v x : Fin n}
    (hx : x ∈ (tpath hT u v).support) :
    pathEdges hT u v = pathEdges hT u x ∪ pathEdges hT x v ∧
      Disjoint (pathEdges hT u x) (pathEdges hT x v) := by
  have hsp := tpath_split_of_mem_support hT hx
  have hwe : walkEdges (tpath hT u v) =
      walkEdges (tpath hT u x) ++ walkEdges (tpath hT x v) := by
    rw [← hsp, walkEdges_append]
  have hnd : (walkEdges (tpath hT u x) ++ walkEdges (tpath hT x v)).Nodup := by
    rw [← hwe]; exact walkEdges_nodup (tpath_isPath hT u v)
  rw [List.nodup_append] at hnd
  refine ⟨?_, ?_⟩
  · ext e; simp [pathEdges, hwe]
  · rw [Finset.disjoint_left]
    intro e he1 he2
    rw [pathEdges, List.mem_toFinset] at he1 he2
    exact hnd.2.2 e he1 e he2 rfl

private lemma exists_lca (r a b : Fin n) :
    ∃ u : Fin n,
      u ∈ (tpath hT r a).support ∧
      u ∈ (tpath hT r b).support ∧
      u ∈ (tpath hT a b).support ∧
      pathEdges hT r a = pathEdges hT r u ∪ pathEdges hT u a ∧
      Disjoint (pathEdges hT r u) (pathEdges hT u a) ∧
      pathEdges hT r b = pathEdges hT r u ∪ pathEdges hT u b ∧
      Disjoint (pathEdges hT r u) (pathEdges hT u b) ∧
      pathEdges hT a b = pathEdges hT u a ∪ pathEdges hT u b ∧
      Disjoint (pathEdges hT u a) (pathEdges hT u b) := by
  classical
  have hr : r ∈ (tpath hT r b).support := SimpleGraph.Walk.start_mem_support _
  obtain ⟨u, hu_ar, hu_rb, hmin⟩ :=
    walk_first_hit (tpath hT a r) (tpath_isPath hT a r) (tpath hT r b).support hr
  have hu_ra : u ∈ (tpath hT r a).support := by
    rw [← tpath_reverse hT a r, SimpleGraph.Walk.support_reverse, List.mem_reverse]
    exact hu_ar
  have h1 : (tpath hT a r).takeUntil u hu_ar = tpath hT a u :=
    tpath_unique hT ((tpath_isPath hT a r).takeUntil hu_ar)
  have h2 : (tpath hT r b).dropUntil u hu_rb = tpath hT u b :=
    tpath_unique hT ((tpath_isPath hT r b).dropUntil hu_rb)
  have hap : ((tpath hT a u).append (tpath hT u b)).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
    refine ⟨(tpath_isPath hT a u).support_nodup, ?_, ?_⟩
    · have hnd := (tpath_isPath hT u b).support_nodup
      cases hsup : (tpath hT u b).support with
      | nil => simp
      | cons hd tl =>
        rw [hsup, List.nodup_cons] at hnd
        exact hnd.2
    · intro x hx1 y hy2 hxy
      subst hxy
      have hy_ub : x ∈ (tpath hT u b).support := List.mem_of_mem_tail hy2
      have hne_u : x ≠ u := by
        have hnd := (tpath_isPath hT u b).support_nodup
        have hhd : (tpath hT u b).support = u :: (tpath hT u b).support.tail := by
          cases tpath hT u b <;> simp
        rw [hhd, List.nodup_cons] at hnd
        intro heq; subst heq; exact hnd.1 hy2
      have hx_rb : x ∈ (tpath hT r b).support := by
        rw [← tpath_split_of_mem_support hT hu_rb, SimpleGraph.Walk.support_append]
        have : x ∈ (tpath hT u b).support.tail := hy2
        exact List.mem_append_right _ this
      rw [← h1] at hx1
      exact hne_u (hmin x hx1 hx_rb)
  have hab_eq : (tpath hT a u).append (tpath hT u b) = tpath hT a b :=
    tpath_unique hT hap
  have hu_ab : u ∈ (tpath hT a b).support := by
    rw [← hab_eq]
    rw [SimpleGraph.Walk.support_append]; exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _)
  obtain ⟨hra_u, hra_d⟩ := pathEdges_split_of_mem_support hT hu_ra
  obtain ⟨hrb_u, hrb_d⟩ := pathEdges_split_of_mem_support hT hu_rb
  obtain ⟨hab_u, hab_d⟩ := pathEdges_split_of_mem_support hT hu_ab
  rw [pathEdges_symm hT a u] at hab_u hab_d
  exact ⟨u, hu_ra, hu_rb, hu_ab, hra_u, hra_d, hrb_u, hrb_d, hab_u, hab_d⟩

private lemma pathEdges_symmDiff (r a b : Fin n) :
    pathEdges hT a b = symmDiff (pathEdges hT r a) (pathEdges hT r b) := by
  obtain ⟨u, _, _, _, hra_u, hra_d, hrb_u, hrb_d, hab_u, hab_d⟩ := exists_lca hT r a b
  ext e
  rw [hab_u, Finset.mem_union, Finset.mem_symmDiff, hra_u, hrb_u,
    Finset.mem_union, Finset.mem_union]
  have h1 : ¬ (e ∈ pathEdges hT r u ∧ e ∈ pathEdges hT u a) :=
    fun ⟨h1, h2⟩ => Finset.disjoint_left.mp hra_d h1 h2
  have h2 : ¬ (e ∈ pathEdges hT r u ∧ e ∈ pathEdges hT u b) :=
    fun ⟨h1, h2⟩ => Finset.disjoint_left.mp hrb_d h1 h2
  have h3 : ¬ (e ∈ pathEdges hT u a ∧ e ∈ pathEdges hT u b) :=
    fun ⟨h1, h2⟩ => Finset.disjoint_left.mp hab_d h1 h2
  tauto

private lemma mem_pathEdges_adj_xor {u v x y : Fin n} (h : T.Adj u v) :
    canon u v ∈ pathEdges hT x y ↔
      (canon u v ∈ pathEdges hT u x ↔ canon u v ∉ pathEdges hT u y) := by
  rw [pathEdges_symmDiff hT u x y, Finset.mem_symmDiff]
  tauto

private lemma mem_pathEdges_adj_side {u v x : Fin n} (h : T.Adj u v) :
    canon u v ∈ pathEdges hT v x ↔ canon u v ∉ pathEdges hT u x := by
  have h1 := pathEdges_symmDiff hT u v x
  rw [pathEdges_adj hT h] at h1
  have : canon u v ∈ pathEdges hT v x ↔ canon u v ∈ symmDiff {canon u v} (pathEdges hT u x) := by
    rw [h1]
  rw [this, Finset.mem_symmDiff]
  simp

private lemma pathEdges_step_away {u v x : Fin n} (h : T.Adj u v)
    (hx : canon u v ∉ pathEdges hT u x) :
    pathEdges hT v x = insert (canon u v) (pathEdges hT u x) := by
  rw [pathEdges_symmDiff hT u v x, pathEdges_adj hT h]
  ext e
  rw [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨rfl, _⟩ | ⟨he, _⟩)
    · exact Or.inl rfl
    · exact Or.inr he
  · rintro (rfl | he)
    · exact Or.inl ⟨rfl, hx⟩
    · refine Or.inr ⟨he, ?_⟩
      intro heq; subst heq; exact hx he

private lemma pathEdges_two_neighbors {u v z x y : Fin n}
    (hv : T.Adj u v) (hz : T.Adj u z) (hvz : v ≠ z)
    (hx : canon u v ∉ pathEdges hT v x) (hy : canon u z ∉ pathEdges hT z y) :
    canon u v ∉ pathEdges hT u z ∧
    canon u v ∉ pathEdges hT z y ∧
    canon u z ∉ pathEdges hT v x ∧
    pathEdges hT u x = insert (canon u v) (pathEdges hT v x) ∧
    pathEdges hT u y = insert (canon u z) (pathEdges hT z y) ∧
    Disjoint (pathEdges hT u x) (pathEdges hT u y) ∧
    pathEdges hT x y = pathEdges hT u x ∪ pathEdges hT u y := by
  have h1 : pathEdges hT u x = insert (canon u v) (pathEdges hT v x) := by
    rw [canon_symm]; exact pathEdges_step_away hT hv.symm (by rwa [canon_symm])
  have h2 : pathEdges hT u y = insert (canon u z) (pathEdges hT z y) := by
    rw [canon_symm]; exact pathEdges_step_away hT hz.symm (by rwa [canon_symm])
  have hne_e : canon u v ≠ canon u z := by
    intro heq
    rw [canon_eq_iff] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨he1, he2⟩
    · exact hvz rfl
    · exact T.ne_of_adj hz he1
  have huv_uz : canon u v ∉ pathEdges hT u z := by
    rw [pathEdges_adj hT hz, Finset.mem_singleton]; exact hne_e
  have huv_ux : canon u v ∈ pathEdges hT u x := by rw [h1]; simp
  have huz_uy : canon u z ∈ pathEdges hT u y := by rw [h2]; simp
  have hu_path : ∀ a : Fin n, canon u v ∈ pathEdges hT u a → canon u z ∉ pathEdges hT u a := by
    intro a hma hmb
    have hfirst : ∀ (p : T.Walk u a), p.IsPath →
        ∀ w, T.Adj u w → canon u w ∈ walkEdges p →
          ∃ hw : T.Adj u w, ∃ q : T.Walk w a, p = .cons hw q := by
      intro p hp w hw hmem
      cases p with
      | nil => simp [walkEdges] at hmem
      | @cons _ b _ h0 q =>
        simp [walkEdges] at hmem
        rcases hmem with heq | hmem
        · rw [canon_eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨he1, _⟩
          · exact ⟨h0, q, rfl⟩
          · exact absurd he1 (T.ne_of_adj h0)
        · have hnd := hp.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          obtain ⟨hs1, hs2⟩ := mem_support_of_mem_walkEdges hmem
          unfold canon at hs1 hs2
          split_ifs at hs1 hs2
          · exact absurd hs1 hnd.1
          · exact absurd hs2 hnd.1
    rw [pathEdges, List.mem_toFinset] at hma hmb
    obtain ⟨_, q1, hp1⟩ := hfirst _ (tpath_isPath hT u a) v hv hma
    obtain ⟨_, q2, hp2⟩ := hfirst _ (tpath_isPath hT u a) z hz hmb
    rw [hp1] at hp2
    cases hp2
    exact hvz rfl
  have hdisj : Disjoint (pathEdges hT u x) (pathEdges hT u y) := by
    rw [Finset.disjoint_left]
    intro e hex hey
    obtain ⟨w, _, _, _, hux_u, hux_d, huy_u, huy_d, hxy_u, hxy_d⟩ := exists_lca hT u x y
    have hru_empty : pathEdges hT u w = ∅ := by
      by_contra hne
      obtain ⟨f, hf⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hfu : f ∈ pathEdges hT u x := by rw [hux_u]; exact Finset.mem_union_left _ hf
      have hfw : w ≠ u := by intro heq; subst heq; simp [pathEdges_self] at hf
      cases hp : tpath hT u w with
      | nil => exact hfw rfl
      | @cons _ b _ hb q =>
        have hbw : canon u b ∈ pathEdges hT u w := by
          rw [pathEdges, hp, walkEdges]; simp
        have hbx : canon u b ∈ pathEdges hT u x := by rw [hux_u]; exact Finset.mem_union_left _ hbw
        have hby : canon u b ∈ pathEdges hT u y := by rw [huy_u]; exact Finset.mem_union_left _ hbw
        by_cases hbv : b = v
        · subst hbv; exact hu_path y hby huz_uy
        · have : canon u b ∉ pathEdges hT u x := fun h => by
            have := hu_path x huv_ux
            have hstep : ∀ w1 w2, T.Adj u w1 → T.Adj u w2 →
                canon u w1 ∈ pathEdges hT u x → canon u w2 ∈ pathEdges hT u x → w1 = w2 := by
              intro w1 w2 hw1 hw2 hm1 hm2
              rw [pathEdges, List.mem_toFinset] at hm1 hm2
              cases hpx : tpath hT u x with
              | nil => rw [hpx, walkEdges] at hm1; simp at hm1
              | @cons _ c _ hc qx =>
                have hnd := (tpath_isPath hT u x).support_nodup
                rw [hpx, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                rw [hpx, walkEdges, List.mem_cons] at hm1 hm2
                have hf1 : w1 = c := by
                  rcases hm1 with heq | hmem
                  · rw [canon_eq_iff] at heq
                    rcases heq with ⟨_, rfl⟩ | ⟨he1, _⟩
                    · rfl
                    · exact absurd he1 (T.ne_of_adj hc)
                  · obtain ⟨s1, s2⟩ := mem_support_of_mem_walkEdges hmem
                    unfold canon at s1 s2
                    split_ifs at s1 s2
                    · exact absurd s1 hnd.1
                    · exact absurd s2 hnd.1
                have hf2 : w2 = c := by
                  rcases hm2 with heq | hmem
                  · rw [canon_eq_iff] at heq
                    rcases heq with ⟨_, rfl⟩ | ⟨he1, _⟩
                    · rfl
                    · exact absurd he1 (T.ne_of_adj hc)
                  · obtain ⟨s1, s2⟩ := mem_support_of_mem_walkEdges hmem
                    unfold canon at s1 s2
                    split_ifs at s1 s2
                    · exact absurd s1 hnd.1
                    · exact absurd s2 hnd.1
                exact hf1.trans hf2.symm
            exact hbv (hstep b v hb hv h huv_ux)
          exact this hbx
    rw [hux_u, hru_empty, Finset.empty_union] at hex
    rw [huy_u, hru_empty, Finset.empty_union] at hey
    exact Finset.disjoint_left.mp hxy_d hex hey
  have huv_zy : canon u v ∉ pathEdges hT z y := fun hm =>
    Finset.disjoint_left.mp hdisj huv_ux (by rw [h2]; exact Finset.mem_insert_of_mem hm)
  have huz_vx : canon u z ∉ pathEdges hT v x := fun hm =>
    Finset.disjoint_left.mp hdisj (by rw [h1]; exact Finset.mem_insert_of_mem hm) huz_uy
  have hxy : pathEdges hT x y = pathEdges hT u x ∪ pathEdges hT u y := by
    rw [pathEdges_symmDiff hT u x y]
    ext e
    rw [Finset.mem_symmDiff, Finset.mem_union]
    have hd : ¬ (e ∈ pathEdges hT u x ∧ e ∈ pathEdges hT u y) :=
      fun ⟨h1', h2'⟩ => Finset.disjoint_left.mp hdisj h1' h2'
    tauto
  exact ⟨huv_uz, huv_zy, huz_vx, h1, h2, hdisj, hxy⟩

private lemma unique_first_edge_from (u x v z : Fin n)
    (hv : T.Adj u v) (hz : T.Adj u z)
    (hmv : canon u v ∈ pathEdges hT u x) (hmz : canon u z ∈ pathEdges hT u x) :
    v = z := by
  by_contra hne
  have h1 : canon u v ∉ pathEdges hT v x := by
    rw [mem_pathEdges_adj_side hT hv]; exact not_not.mpr hmv
  have h2 : canon u z ∉ pathEdges hT z x := by
    rw [mem_pathEdges_adj_side hT hz]; exact not_not.mpr hmz
  obtain ⟨_, _, _, _, _, hdisj, _⟩ := pathEdges_two_neighbors hT hv hz hne h1 h2
  exact Finset.disjoint_left.mp hdisj hmv hmv

private lemma leaf_first_edge {i j x : Fin n}
    (hdeg : (Finset.univ.filter (fun v => T.Adj i v)).card = 1)
    (hij : T.Adj i j) (hne : x ≠ i) :
    canon i j ∈ pathEdges hT i x := by
  cases hp : tpath hT i x with
  | nil => exact absurd rfl hne
  | cons hb q =>
    rename_i b
    have hbj : b = j := by
      have h1 : b ∈ Finset.univ.filter (fun v => T.Adj i v) := by simpa using hb
      have h2 : j ∈ Finset.univ.filter (fun v => T.Adj i v) := by simpa using hij
      exact Finset.card_le_one.mp (le_of_eq hdeg) b h1 j h2
    subst hbj
    rw [pathEdges, hp, walkEdges]
    simp

include hT in
private lemma exists_nonleaf
    (hL3 : 3 ≤ (Finset.univ.filter (fun u => (Finset.univ.filter (fun v => T.Adj u v)).card = 1)).card) :
    ∃ r : Fin n, (Finset.univ.filter (fun v => T.Adj r v)).card ≠ 1 := by
  classical
  set L := Finset.univ.filter (fun u => (Finset.univ.filter (fun v => T.Adj u v)).card = 1)
  have h2 : 1 < L.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
  have hda : (Finset.univ.filter (fun v => T.Adj a v)).card = 1 := (Finset.mem_filter.mp ha).2
  have hdb : (Finset.univ.filter (fun v => T.Adj b v)).card = 1 := (Finset.mem_filter.mp hb).2
  cases hp : tpath hT a b with
  | nil => exact absurd rfl hab
  | cons hac q =>
    rename_i c
    cases q with
    | nil =>
      have h3 : 2 < L.card := by omega
      have hcard_er : 0 < ((L.erase a).erase b).card := by
        have h1 : (L.erase a).card = L.card - 1 := Finset.card_erase_of_mem ha
        have h2 : ((L.erase a).erase b).card = (L.erase a).card - 1 :=
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)
        omega
      obtain ⟨d, hd⟩ := Finset.card_pos.mp hcard_er
      have hdc : d ≠ b := (Finset.mem_erase.mp hd).1
      have hda' : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
      cases hp2 : tpath hT a d with
      | nil => exact absurd rfl hda'
      | cons hae q2 =>
        rename_i e
        have hec : e = b := by
          have h1 : e ∈ Finset.univ.filter (fun v => T.Adj a v) := by simpa using hae
          have h2 : b ∈ Finset.univ.filter (fun v => T.Adj a v) := by simpa using hac
          exact Finset.card_le_one.mp (le_of_eq hda) e h1 b h2
        subst e
        cases q2 with
        | nil => exact absurd rfl hdc
        | cons hcf q3 =>
          rename_i f
          have hfa : f = a := by
            have h1 : f ∈ Finset.univ.filter (fun v => T.Adj b v) := by simpa using hcf
            have h2 : a ∈ Finset.univ.filter (fun v => T.Adj b v) := by simpa using hac.symm
            exact Finset.card_le_one.mp (le_of_eq hdb) f h1 a h2
          subst f
          have hnd := (tpath_isPath hT a d).support_nodup
          rw [hp2] at hnd
          simp at hnd
    | cons hcd q' =>
      rename_i d
      refine ⟨c, ?_⟩
      have hne : a ≠ d := by
        have hnd := (tpath_isPath hT a b).support_nodup
        rw [hp] at hnd
        simp at hnd
        intro heq; subst heq; exact hnd.1.2 (SimpleGraph.Walk.start_mem_support _)

      have h1 : a ∈ Finset.univ.filter (fun v => T.Adj c v) := by simpa using hac.symm
      have h2 : d ∈ Finset.univ.filter (fun v => T.Adj c v) := by simpa using hcd
      have hgt : 1 < (Finset.univ.filter (fun v => T.Adj c v)).card :=
        Finset.one_lt_card.mpr ⟨a, h1, d, h2, hne⟩
      omega

private noncomputable def dist (s : Fin n × Fin n → Nat) (u v : Fin n) : Nat :=
  ∑ e ∈ pathEdges hT u v, s e

private lemma dist_self (s : Fin n × Fin n → Nat) (u : Fin n) : dist hT s u u = 0 := by
  simp [dist, pathEdges_self]

private lemma dist_symm (s : Fin n × Fin n → Nat) (u v : Fin n) :
    dist hT s u v = dist hT s v u := by
  simp [dist, pathEdges_symm]

private lemma dist_adj (s : Fin n × Fin n → Nat) {u v : Fin n} (h : T.Adj u v) :
    dist hT s u v = s (canon u v) := by
  simp [dist, pathEdges_adj hT h]

private lemma dist_zero (u v : Fin n) : dist hT (fun _ => 0) u v = 0 := by
  simp [dist]

private lemma dist_add (s1 s2 : Fin n × Fin n → Nat) (u v : Fin n) :
    dist hT (fun e => s1 e + s2 e) u v = dist hT s1 u v + dist hT s2 u v := by
  simp [dist, Finset.sum_add_distrib]

private lemma dist_sub (s c : Fin n × Fin n → Nat) (hle : ∀ e, c e ≤ s e) (u v : Fin n) :
    dist hT (fun e => s e - c e) u v = dist hT s u v - dist hT c u v := by
  unfold dist
  have h1 : (∑ e ∈ pathEdges hT u v, (s e - c e)) + (∑ e ∈ pathEdges hT u v, c e) =
      ∑ e ∈ pathEdges hT u v, s e := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => Nat.sub_add_cancel (hle e)
  dsimp only; omega

private lemma dist_mono {s1 s2 : Fin n × Fin n → Nat} (hle : ∀ e, s1 e ≤ s2 e) (u v : Fin n) :
    dist hT s1 u v ≤ dist hT s2 u v :=
  Finset.sum_le_sum fun e _ => hle e

private lemma dist_sum {ι : Type*} (S : Finset ι) (f : ι → Fin n × Fin n → Nat) (u v : Fin n) :
    dist hT (fun e => ∑ x ∈ S, f x e) u v = ∑ x ∈ S, dist hT (f x) u v := by
  unfold dist
  rw [Finset.sum_comm]

private lemma dist_smul (k : Nat) (s : Fin n × Fin n → Nat) (u v : Fin n) :
    dist hT (fun e => k * s e) u v = k * dist hT s u v := by
  unfold dist
  rw [Finset.mul_sum]

private noncomputable def cost (E : Finset (Fin n × Fin n)) (w : Fin n × Fin n → Nat)
    (s : Fin n × Fin n → Nat) : Nat :=
  ∑ e ∈ E, w e * s e

private lemma cost_zero (E : Finset (Fin n × Fin n)) (w : Fin n × Fin n → Nat) :
    cost E w (fun _ => 0) = 0 := by simp [cost]

private lemma cost_add (E : Finset (Fin n × Fin n)) (w s1 s2 : Fin n × Fin n → Nat) :
    cost E w (fun e => s1 e + s2 e) = cost E w s1 + cost E w s2 := by
  simp [cost, mul_add, Finset.sum_add_distrib]

private lemma cost_sub (E : Finset (Fin n × Fin n)) (w s c : Fin n × Fin n → Nat)
    (hle : ∀ e, c e ≤ s e) :
    cost E w (fun e => s e - c e) + cost E w c = cost E w s := by
  unfold cost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← mul_add, Nat.sub_add_cancel (hle e)]

private lemma cost_sum {ι : Type*} (E : Finset (Fin n × Fin n)) (w : Fin n × Fin n → Nat)
    (S : Finset ι) (f : ι → Fin n × Fin n → Nat) :
    cost E w (fun e => ∑ x ∈ S, f x e) = ∑ x ∈ S, cost E w (f x) := by
  unfold cost
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma cost_smul (E : Finset (Fin n × Fin n)) (w : Fin n × Fin n → Nat)
    (k : Nat) (s : Fin n × Fin n → Nat) :
    cost E w (fun e => k * s e) = k * cost E w s := by
  unfold cost
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => by ring

private lemma cost_mono (E : Finset (Fin n × Fin n)) (w s1 s2 : Fin n × Fin n → Nat)
    (hle : ∀ e ∈ E, s1 e ≤ s2 e) :
    cost E w s1 ≤ cost E w s2 :=
  Finset.sum_le_sum fun e he => Nat.mul_le_mul_left _ (hle e he)

private lemma walk_legal_bound {q : Nat} {x : Fin n → Fin n → Nat}
    (hcor : ∀ u v z, T.Adj u v → T.Adj u z → v ≠ z → q ≤ x u v + x u z)
    {u v : Fin n} (p : T.Walk u v) (hp : p.IsPath) :
    ∀ {a : Fin n} (ha : T.Adj u a) (p' : T.Walk a v), p = .cons ha p' →
      ∃ b : Fin n, T.Adj v b ∧
        x u a + x v b + (p.length - 1) * q ≤
          ((walkEdges p).map (fun e => x e.1 e.2 + x e.2 e.1)).sum := by
  induction p with
  | nil => intro _ _ _ h; cases h
  | @cons u0 v0 _ h0 q0 ih =>
    intro a ha p' heq
    cases heq
    cases q0 with
    | nil =>
      refine ⟨u0, h0.symm, ?_⟩
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil,
        Nat.sub_self, zero_mul, add_zero, walkEdges, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      unfold canon
      split_ifs <;> (dsimp only; omega)
    | cons h1 q1 =>
      rename_i w0
      obtain ⟨b, hvb, hih⟩ := ih hp.of_cons h1 q1 rfl
      refine ⟨b, hvb, ?_⟩
      have hne : u0 ≠ w0 := by
        have hnd := hp.support_nodup
        simp at hnd
        intro heq; subst heq; exact hnd.1.2 (SimpleGraph.Walk.start_mem_support _)
      have hc : q ≤ x v0 u0 + x v0 w0 := hcor v0 u0 w0 h0.symm h1 hne
      have he0 : x (canon u0 v0).1 (canon u0 v0).2 + x (canon u0 v0).2 (canon u0 v0).1 =
          x u0 v0 + x v0 u0 := by
        unfold canon; split_ifs <;> simp [Nat.add_comm]
      simp only [SimpleGraph.Walk.length_cons, Nat.add_sub_cancel, walkEdges, List.map_cons, List.sum_cons] at hih ⊢
      rw [he0]
      have hmul : (q1.length + 1) * q = q1.length * q + q := by ring
      omega

private lemma theorem_A_ge
    (L : Finset (Fin n)) (hL : L = Finset.univ.filter (fun u => (Finset.univ.filter (fun v => T.Adj u v)).card = 1))
    (E : Finset (Fin n × Fin n)) (hE : E = Finset.univ.filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2))
    (w : Fin n × Fin n → Nat) (q : Nat) (h : Fin n → Nat) (x : Fin n → Fin n → Nat)
    (h1 : ∀ u v, T.Adj u v → x u v ≤ q ∧ q ≤ x u v + x v u)
    (h2 : ∀ u v z, T.Adj u v → T.Adj u z → v ≠ z → q ≤ x u v + x u z)
    (h3 : ∀ i ∈ L, ∀ j, T.Adj i j → x i j = h i) :
    ∃ s : Fin n × Fin n → Nat,
      (∀ i ∈ L, ∀ j ∈ L, i ≠ j → h i + h j ≤ q + dist hT s i j) ∧
      ∑ e ∈ E, w e * (x e.1 e.2 + x e.2 e.1) = q * (∑ e ∈ E, w e) + cost E w s := by
  let s : Fin n × Fin n → Nat := fun e => (x e.1 e.2 + x e.2 e.1) - q
  refine ⟨s, ?_, ?_⟩
  · intro i hi j hj hij
    cases hp : tpath hT i j with
    | nil => exact absurd rfl hij
    | cons ha q0 =>
      rename_i a
      obtain ⟨b, hjb, hbd⟩ := walk_legal_bound h2 (tpath hT i j) (tpath_isPath hT i j) ha q0 hp
      rw [h3 i hi a ha, h3 j hj b hjb] at hbd
      have hsum : ((walkEdges (tpath hT i j)).map (fun e => x e.1 e.2 + x e.2 e.1)).sum =
          (tpath hT i j).length * q + dist hT s i j := by
        rw [list_sum_map_eq_finset_sum (walkEdges_nodup (tpath_isPath hT i j))]
        change ∑ e ∈ pathEdges hT i j, (x e.1 e.2 + x e.2 e.1) = _
        have heq : ∑ e ∈ pathEdges hT i j, (x e.1 e.2 + x e.2 e.1) =
            ∑ e ∈ pathEdges hT i j, (q + s e) := by
          refine Finset.sum_congr rfl fun e he => ?_
          have heE := mem_E_of_mem_pathEdges hT he
          have hadj : T.Adj e.1 e.2 := (Finset.mem_filter.mp heE).2.2
          have hge : q ≤ x e.1 e.2 + x e.2 e.1 := (h1 e.1 e.2 hadj).2
          dsimp only [s]; omega
        rw [heq, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
          pathEdges_card_eq_length hT i j]
        rfl
      rw [hsum] at hbd
      have hlen : 1 ≤ (tpath hT i j).length := by rw [hp]; simp
      have hmul : (tpath hT i j).length * q = ((tpath hT i j).length - 1) * q + q := by
        have := Nat.sub_add_cancel hlen
        calc (tpath hT i j).length * q = ((tpath hT i j).length - 1 + 1) * q := by rw [this]
          _ = ((tpath hT i j).length - 1) * q + q := by ring
      omega
  · unfold cost
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [hE] at he
    have hadj : T.Adj e.1 e.2 := (Finset.mem_filter.mp he).2.2
    have hge : q ≤ x e.1 e.2 + x e.2 e.1 := (h1 e.1 e.2 hadj).2
    have hadd : x e.1 e.2 + x e.2 e.1 = q + s e := by dsimp only [s]; omega
    rw [hadd, mul_add]
    ring

private lemma theorem_A_le
    (L : Finset (Fin n)) (hL : L = Finset.univ.filter (fun u => (Finset.univ.filter (fun v => T.Adj u v)).card = 1))
    (hL3 : 3 ≤ L.card)
    (E : Finset (Fin n × Fin n)) (hE : E = Finset.univ.filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2))
    (w : Fin n × Fin n → Nat) (q : Nat) (h : Fin n → Nat) (hh : ∀ i ∈ L, h i ≤ q)
    (s : Fin n × Fin n → Nat)
    (hs : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → h i + h j ≤ q + dist hT s i j) :
    ∃ x : Fin n → Fin n → Nat,
      (∀ u v, T.Adj u v → x u v ≤ q ∧ q ≤ x u v + x v u) ∧
      (∀ u v z, T.Adj u v → T.Adj u z → v ≠ z → q ≤ x u v + x u z) ∧
      (∀ i ∈ L, ∀ j, T.Adj i j → x i j = h i) ∧
      ∑ e ∈ E, w e * (x e.1 e.2 + x e.2 e.1) ≤ q * (∑ e ∈ E, w e) + cost E w s := by
  classical
  have hL3' : 3 ≤ (Finset.univ.filter (fun u => (Finset.univ.filter (fun v => T.Adj u v)).card = 1)).card := by
    rwa [← hL]
  obtain ⟨r, hr_nl⟩ := exists_nonleaf hT hL3'
  have hrL : r ∉ L := by
    rw [hL]; simpa using hr_nl
  let sideL : Fin n → Fin n → Finset (Fin n) := fun u v =>
    L.filter (fun i => canon u v ∉ pathEdges hT u i)
  let M : Fin n → Fin n → Nat := fun u v =>
    (sideL u v).sup (fun i => h i - dist hT s i u)
  have hM_le_q : ∀ u v, M u v ≤ q := by
    intro u v
    apply Finset.sup_le
    intro i hi
    have hiL : i ∈ L := (Finset.mem_filter.mp hi).1
    have := hh i hiL
    omega
  let x : Fin n → Fin n → Nat := fun u v =>
    if canon u v ∈ pathEdges hT u r then M u v
    else min q (q + s (canon u v) - M v u)
  have hx_edge : ∀ u v, T.Adj u v →
      x u v ≤ q ∧ q ≤ x u v + x v u ∧ x u v + x v u ≤ q + s (canon u v) := by
    intro u v huv
    have hside := mem_pathEdges_adj_side hT (x := r) huv
    by_cases hp : canon u v ∈ pathEdges hT u r
    · have hpv : canon v u ∉ pathEdges hT v r := by
        rw [canon_symm]; exact fun h => hside.mp h hp
      have hx1 : x u v = M u v := by simp [x, hp]
      have hx2 : x v u = min q (q + s (canon u v) - M u v) := by
        dsimp only [x]; rw [if_neg hpv, canon_symm]
      have hMq := hM_le_q u v
      rw [hx1, hx2]; omega
    · have hpv : canon v u ∈ pathEdges hT v r := by
        rw [canon_symm]; exact hside.mpr hp
      have hx1 : x u v = min q (q + s (canon u v) - M v u) := by simp [x, hp]
      have hx2 : x v u = M v u := by simp [x, hpv]
      have hMq := hM_le_q v u
      rw [hx1, hx2]; omega
  refine ⟨x, fun u v huv => ⟨(hx_edge u v huv).1, (hx_edge u v huv).2.1⟩, ?_, ?_, ?_⟩
  ·
    intro u v z huv huz hvz
    by_cases hpv : canon u v ∈ pathEdges hT u r
    ·
      have hpz : canon u z ∉ pathEdges hT u r := fun h =>
        hvz (unique_first_edge_from hT u r v z huv huz hpv h)
      have hxu : x u v = M u v := by simp [x, hpv]
      have hxz : x u z = min q (q + s (canon u z) - M z u) := by simp [x, hpz]
      have hM_step : M z u ≤ M u v + s (canon u z) := by
        apply Finset.sup_le
        intro i hi
        have hiL : i ∈ L := (Finset.mem_filter.mp hi).1
        have hiz : canon z u ∉ pathEdges hT z i := (Finset.mem_filter.mp hi).2
        rw [canon_symm] at hiz
        have hstep : pathEdges hT u i = insert (canon u z) (pathEdges hT z i) := by
          rw [canon_symm]; exact pathEdges_step_away hT huz.symm (by rwa [canon_symm])
        have huv_ni : canon u v ∉ pathEdges hT u i := by
          intro hmem
          have h1 : canon u z ∈ pathEdges hT u i := by rw [hstep]; simp
          exact hvz (unique_first_edge_from hT u i v z huv huz hmem h1)
        have hi_uv : i ∈ sideL u v := Finset.mem_filter.mpr ⟨hiL, huv_ni⟩
        have hdist_u : dist hT s i u = s (canon u z) + dist hT s i z := by
          rw [dist_symm hT s i u, dist_symm hT s i z]
          unfold dist
          rw [hstep, Finset.sum_insert hiz]
        have hle_sup : h i - dist hT s i u ≤ M u v :=
          Finset.le_sup (f := fun j => h j - dist hT s j u) hi_uv
        omega
      rw [hxu, hxz]; omega
    · by_cases hpz : canon u z ∈ pathEdges hT u r
      ·
        have hxv : x u v = min q (q + s (canon u v) - M v u) := by simp [x, hpv]
        have hxz : x u z = M u z := by simp [x, hpz]
        have hM_step : M v u ≤ M u z + s (canon u v) := by
          apply Finset.sup_le
          intro i hi
          have hiL : i ∈ L := (Finset.mem_filter.mp hi).1
          have hiv : canon v u ∉ pathEdges hT v i := (Finset.mem_filter.mp hi).2
          rw [canon_symm] at hiv
          have hstep : pathEdges hT u i = insert (canon u v) (pathEdges hT v i) := by
            rw [canon_symm]; exact pathEdges_step_away hT huv.symm (by rwa [canon_symm])
          have huz_ni : canon u z ∉ pathEdges hT u i := by
            intro hmem
            have h1 : canon u v ∈ pathEdges hT u i := by rw [hstep]; simp
            exact hvz (unique_first_edge_from hT u i v z huv huz h1 hmem)
          have hi_uz : i ∈ sideL u z := Finset.mem_filter.mpr ⟨hiL, huz_ni⟩
          have hdist_u : dist hT s i u = s (canon u v) + dist hT s i v := by
            rw [dist_symm hT s i u, dist_symm hT s i v]
            unfold dist
            rw [hstep, Finset.sum_insert hiv]
          have hle_sup : h i - dist hT s i u ≤ M u z :=
            Finset.le_sup (f := fun j => h j - dist hT s j u) hi_uz
          omega
        rw [hxv, hxz]; omega
      ·
        have hxv : x u v = min q (q + s (canon u v) - M v u) := by simp [x, hpv]
        have hxz : x u z = min q (q + s (canon u z) - M z u) := by simp [x, hpz]
        have hM_pair : M v u + M z u ≤ q + s (canon u v) + s (canon u z) := by
          by_cases h1 : (sideL v u).Nonempty
          · by_cases h2 : (sideL z u).Nonempty
            · have hm1 : ∃ i ∈ sideL v u, M v u = h i - dist hT s i v := by
                obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup (sideL v u) h1
                  (fun i => h i - dist hT s i v)
                exact ⟨i, hi, hmax⟩
              have hm2 : ∃ j ∈ sideL z u, M z u = h j - dist hT s j z := by
                obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup (sideL z u) h2
                  (fun j => h j - dist hT s j z)
                exact ⟨j, hj, hmax⟩
              obtain ⟨i, hi, hMi⟩ := hm1
              obtain ⟨j, hj, hMj⟩ := hm2
              have hiL : i ∈ L := (Finset.mem_filter.mp hi).1
              have hjL : j ∈ L := (Finset.mem_filter.mp hj).1
              have hiv : canon u v ∉ pathEdges hT v i := by
                rw [canon_symm]; exact (Finset.mem_filter.mp hi).2
              have hjz : canon u z ∉ pathEdges hT z j := by
                rw [canon_symm]; exact (Finset.mem_filter.mp hj).2
              obtain ⟨_, _, _, hux, huy, hdisj, hxy⟩ :=
                pathEdges_two_neighbors hT huv huz hvz hiv hjz
              have hij : i ≠ j := by
                intro heq; subst heq
                have hmv : canon u v ∈ pathEdges hT u i := by rw [hux]; simp
                have hmz : canon u z ∈ pathEdges hT u i := by rw [huy]; simp
                exact hvz (unique_first_edge_from hT u i v z huv huz hmv hmz)
              have hdist_ij : dist hT s i j =
                  s (canon u v) + dist hT s i v + (s (canon u z) + dist hT s j z) := by
                unfold dist
                rw [hxy, Finset.sum_union hdisj, hux, huy,
                  Finset.sum_insert hiv, Finset.sum_insert hjz,
                  pathEdges_symm hT v i, pathEdges_symm hT z j]
              have hval := hs i hiL j hjL hij
              have hhi := hh i hiL
              have hhj := hh j hjL
              rw [hMi, hMj]; omega
            · have hem : sideL z u = ∅ := Finset.not_nonempty_iff_eq_empty.mp h2
              have hMz : M z u = 0 := by simp [M, hem]
              have hMq := hM_le_q v u
              omega
          · have hem : sideL v u = ∅ := Finset.not_nonempty_iff_eq_empty.mp h1
            have hMv : M v u = 0 := by simp [M, hem]
            have hMq := hM_le_q z u
            omega
        rw [hxv, hxz]; omega
  ·
    intro i hi j hij
    have hdeg : (Finset.univ.filter (fun v => T.Adj i v)).card = 1 := by
      rw [hL] at hi; exact (Finset.mem_filter.mp hi).2
    have hir : r ≠ i := fun heq => hrL (heq ▸ hi)
    have hpar : canon i j ∈ pathEdges hT i r := leaf_first_edge hT hdeg hij hir
    have hside_eq : sideL i j = {i} := by
      ext k
      simp only [sideL, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hk⟩
        by_contra hne
        exact hk (leaf_first_edge hT hdeg hij hne)
      · rintro rfl
        exact ⟨hi, by simp [pathEdges_self]⟩
    simp [x, hpar, M, hside_eq, dist_self]
  ·
    unfold cost
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    rw [hE] at he
    have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2.1
    have hadj : T.Adj e.1 e.2 := (Finset.mem_filter.mp he).2.2
    have hbd := (hx_edge e.1 e.2 hadj).2.2
    rw [canon_eq_self hlt] at hbd
    calc w e * (x e.1 e.2 + x e.2 e.1) ≤ w e * (q + s e) := Nat.mul_le_mul_left _ hbd
      _ = q * w e + w e * s e := by ring

private lemma theorem_A
    (L : Finset (Fin n)) (hL : L = Finset.univ.filter (fun u => (Finset.univ.filter (fun v => T.Adj u v)).card = 1))
    (hL3 : 3 ≤ L.card)
    (E : Finset (Fin n × Fin n)) (hE : E = Finset.univ.filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2))
    (w : Fin n × Fin n → Nat) (q : Nat) (h : Fin n → Nat) (hh : ∀ i ∈ L, h i ≤ q) :
    sInf {P : Nat | ∃ x : Fin n → Fin n → Nat,
      ((∀ u v, T.Adj u v → x u v ≤ q ∧ q ≤ x u v + x v u) ∧
       (∀ u v z, T.Adj u v → T.Adj u z → v ≠ z → q ≤ x u v + x u z) ∧
       (∀ i ∈ L, ∀ j, T.Adj i j → x i j = h i)) ∧
      (∑ e ∈ E, w e * (x e.1 e.2 + x e.2 e.1)) = P} =
    q * (∑ e ∈ E, w e) +
    sInf {C : Nat | ∃ s : Fin n × Fin n → Nat,
      (∀ i ∈ L, ∀ j ∈ L, i ≠ j → h i + h j ≤ q + dist hT s i j) ∧ cost E w s = C} := by
  set S_P := {P : Nat | ∃ x : Fin n → Fin n → Nat,
    ((∀ u v, T.Adj u v → x u v ≤ q ∧ q ≤ x u v + x v u) ∧
     (∀ u v z, T.Adj u v → T.Adj u z → v ≠ z → q ≤ x u v + x u z) ∧
     (∀ i ∈ L, ∀ j, T.Adj i j → x i j = h i)) ∧
    (∑ e ∈ E, w e * (x e.1 e.2 + x e.2 e.1)) = P}
  set S_C := {C : Nat | ∃ s : Fin n × Fin n → Nat,
    (∀ i ∈ L, ∀ j ∈ L, i ≠ j → h i + h j ≤ q + dist hT s i j) ∧ cost E w s = C}
  have hSC_ne : S_C.Nonempty := by
    refine ⟨cost E w (fun _ => q), fun _ => q, ?_, rfl⟩
    intro i hi j hj hij
    obtain ⟨e, he⟩ := pathEdges_nonempty hT hij
    have hge : q ≤ dist hT (fun _ => q) i j := by
      unfold dist
      calc q = (fun _ => q) e := rfl
        _ ≤ ∑ f ∈ pathEdges hT i j, q := Finset.single_le_sum (f := fun _ => q) (fun _ _ => Nat.zero_le _) he
    have := hh i hi
    have := hh j hj
    omega
  have hSP_ne : S_P.Nonempty := by
    obtain ⟨_, s, hs, _⟩ := hSC_ne
    obtain ⟨x, hx1, hx2, hx3, _⟩ := theorem_A_le hT L hL hL3 E hE w q h hh s hs
    exact ⟨_, x, ⟨hx1, hx2, hx3⟩, rfl⟩
  apply le_antisymm
  · obtain ⟨s, hs, hsc⟩ := Nat.sInf_mem hSC_ne
    obtain ⟨x, hx1, hx2, hx3, hfee⟩ := theorem_A_le hT L hL hL3 E hE w q h hh s hs
    have hmem : (∑ e ∈ E, w e * (x e.1 e.2 + x e.2 e.1)) ∈ S_P :=
      ⟨x, ⟨hx1, hx2, hx3⟩, rfl⟩
    calc sInf S_P ≤ ∑ e ∈ E, w e * (x e.1 e.2 + x e.2 e.1) := Nat.sInf_le hmem
      _ ≤ q * (∑ e ∈ E, w e) + cost E w s := hfee
      _ = q * (∑ e ∈ E, w e) + sInf S_C := by rw [hsc]
  · apply le_csInf hSP_ne
    rintro P ⟨x, ⟨hx1, hx2, hx3⟩, rfl⟩
    obtain ⟨s, hs, hfee⟩ := theorem_A_ge hT L hL E hE w q h x hx1 hx2 hx3
    rw [hfee]
    exact Nat.add_le_add_left (Nat.sInf_le (s := S_C) ⟨s, hs, rfl⟩) _

private noncomputable def optVal (L : Finset (Fin n)) (E : Finset (Fin n × Fin n))
    (w : Fin n × Fin n → Nat) (q : Nat) (h : Fin n → Nat) : Nat :=
  sInf {C : Nat | ∃ s : Fin n × Fin n → Nat,
    (∀ i ∈ L, ∀ j ∈ L, i ≠ j → h i + h j ≤ q + dist hT s i j) ∧ cost E w s = C}

private lemma optVal_nonempty (L : Finset (Fin n)) (E : Finset (Fin n × Fin n))
    (w : Fin n × Fin n → Nat) (q : Nat) (h : Fin n → Nat) (hh : ∀ i ∈ L, h i ≤ q) :
    {C : Nat | ∃ s : Fin n × Fin n → Nat,
      (∀ i ∈ L, ∀ j ∈ L, i ≠ j → h i + h j ≤ q + dist hT s i j) ∧ cost E w s = C}.Nonempty := by
  refine ⟨cost E w (fun _ => q), fun _ => q, ?_, rfl⟩
  intro i hi j hj hij
  obtain ⟨e, he⟩ := pathEdges_nonempty hT hij
  have hge : q ≤ dist hT (fun _ => q) i j := by
    unfold dist
    exact Finset.single_le_sum (f := fun _ => q) (fun _ _ => Nat.zero_le _) he
  have := hh i hi; have := hh j hj; omega

private noncomputable def probeOpt (L : Finset (Fin n)) (E : Finset (Fin n × Fin n))
    (w : Fin n × Fin n → Nat) (i : Fin n) (S : Finset (Fin n)) : Nat :=
  optVal hT L E w 2 (fun j => if j = i then 2 else if j ∈ S then 1 else 0)

private lemma probeOpt_valid_iff {L : Finset (Fin n)} {i : Fin n} (hi : i ∈ L)
    (S : Finset (Fin n)) (s : Fin n × Fin n → Nat) :
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b →
      (if a = i then 2 else if a ∈ S then 1 else 0) +
      (if b = i then 2 else if b ∈ S then 1 else 0) ≤ 2 + dist hT s a b) ↔
    (∀ j ∈ L, j ∈ S → j ≠ i → 1 ≤ dist hT s i j) := by
  constructor
  · intro h j hjL hjS hji
    have := h i hi j hjL hji.symm
    simp [hji, hjS] at this
    omega
  · intro h a haL b hbL hab
    by_cases hai : a = i
    · subst hai
      have hbi : b ≠ a := hab.symm
      by_cases hbS : b ∈ S
      · have := h b hbL hbS hbi
        simp [hbi, hbS]; omega
      · simp [hbi, hbS]
    · by_cases hbi : b = i
      · subst hbi
        by_cases haS : a ∈ S
        · have := h a haL haS hai
          rw [dist_symm hT s a b]
          simp [hai, haS]; omega
        · simp [hai, haS]
      · simp only [hai, hbi, ↓reduceIte]
        split_ifs <;> omega

private lemma probeOpt_pair_le {L : Finset (Fin n)} {E : Finset (Fin n × Fin n)}
    (hE : E = Finset.univ.filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2))
    (w : Fin n × Fin n → Nat) {i j : Fin n} (hi : i ∈ L) (hj : j ∈ L) (hij : i ≠ j)
    {e : Fin n × Fin n} (he : e ∈ pathEdges hT i j) :
    probeOpt hT L E w i {j} ≤ w e := by
  let s : Fin n × Fin n → Nat := fun f => if f = e then 1 else 0
  have hs : ∀ a ∈ L, ∀ b ∈ L, a ≠ b →
      (if a = i then 2 else if a ∈ ({j} : Finset (Fin n)) then 1 else 0) +
      (if b = i then 2 else if b ∈ ({j} : Finset (Fin n)) then 1 else 0) ≤ 2 + dist hT s a b := by
    rw [probeOpt_valid_iff hT hi]
    intro k _ hkS _
    rw [Finset.mem_singleton] at hkS; subst k
    unfold dist
    calc 1 = s e := by simp [s]
      _ ≤ ∑ f ∈ pathEdges hT i j, s f := Finset.single_le_sum (fun _ _ => Nat.zero_le _) he
  have hcost : cost E w s = w e := by
    have heE : e ∈ E := hE ▸ mem_E_of_mem_pathEdges hT he
    unfold cost
    rw [Finset.sum_eq_single e]
    · simp [s]
    · intro f _ hne; simp [s, hne]
    · intro hne; exact absurd heE hne
  exact hcost ▸ Nat.sInf_le ⟨s, hs, rfl⟩

private lemma exists_edge_eq_probeOpt_pair {L : Finset (Fin n)} {E : Finset (Fin n × Fin n)}
    (hE : E = Finset.univ.filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2))
    (w : Fin n × Fin n → Nat) {i j : Fin n} (hi : i ∈ L) (hj : j ∈ L) (hij : i ≠ j) :
    ∃ e ∈ pathEdges hT i j, w e = probeOpt hT L E w i {j} := by
  have hne : {C : Nat | ∃ s : Fin n × Fin n → Nat,
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b →
        (if a = i then 2 else if a ∈ ({j} : Finset (Fin n)) then 1 else 0) +
        (if b = i then 2 else if b ∈ ({j} : Finset (Fin n)) then 1 else 0) ≤ 2 + dist hT s a b) ∧
      cost E w s = C}.Nonempty :=
    optVal_nonempty hT L E w 2 _ (fun a _ => by split_ifs <;> omega)
  obtain ⟨s, hs, hsc⟩ := Nat.sInf_mem hne
  rw [probeOpt_valid_iff hT hi] at hs
  have hd : 1 ≤ dist hT s i j := hs j hj (Finset.mem_singleton_self j) hij.symm
  have hex : ∃ e ∈ pathEdges hT i j, 1 ≤ s e := by
    by_contra hall
    push_neg at hall
    have h0 : dist hT s i j = 0 := by
      unfold dist
      exact Finset.sum_eq_zero fun e he => Nat.lt_one_iff.mp (hall e he)
    omega
  obtain ⟨e, he, hse⟩ := hex
  have heE : e ∈ E := hE ▸ mem_E_of_mem_pathEdges hT he
  have hle1 : w e ≤ cost E w s := by
    unfold cost
    calc w e = w e * 1 := (mul_one _).symm
      _ ≤ w e * s e := Nat.mul_le_mul_left _ hse
      _ ≤ ∑ f ∈ E, w f * s f := Finset.single_le_sum (f := fun f => w f * s f) (fun _ _ => Nat.zero_le _) heE
  have hle2 : probeOpt hT L E w i {j} ≤ w e := probeOpt_pair_le hT hE w hi hj hij he
  have hle1' : w e ≤ probeOpt hT L E w i {j} := by unfold probeOpt optVal; rw [← hsc]; exact hle1
  exact ⟨e, he, le_antisymm hle1' hle2⟩

private lemma probeOpt_pair_symm {L : Finset (Fin n)} {E : Finset (Fin n × Fin n)}
    (hE : E = Finset.univ.filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2))
    (w : Fin n × Fin n → Nat) {i j : Fin n} (hi : i ∈ L) (hj : j ∈ L) (hij : i ≠ j) :
    probeOpt hT L E w i {j} = probeOpt hT L E w j {i} := by
  obtain ⟨e1, he1, hw1⟩ := exists_edge_eq_probeOpt_pair hT hE w hi hj hij
  obtain ⟨e2, he2, hw2⟩ := exists_edge_eq_probeOpt_pair hT hE w hj hi hij.symm
  have h1 : probeOpt hT L E w j {i} ≤ w e1 :=
    probeOpt_pair_le hT hE w hj hi hij.symm (by rwa [pathEdges_symm])
  have h2 : probeOpt hT L E w i {j} ≤ w e2 :=
    probeOpt_pair_le hT hE w hi hj hij (by rwa [pathEdges_symm])
  omega

private noncomputable def oddF (L : Finset (Fin n)) (E : Finset (Fin n × Fin n))
    (w : Fin n × Fin n → Nat) (M : Finset (Fin n)) : Nat :=
  ∑ i ∈ M, (M.filter (fun j => j < i)).sup (fun j => probeOpt hT L E w i {j})

private lemma exists_min_subtree_edge {E : Finset (Fin n × Fin n)}
    (hE : E = Finset.univ.filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2))
    (w : Fin n × Fin n → Nat) {M : Finset (Fin n)} (hM2 : 2 ≤ M.card) :
    ∃ e ∈ E,
      (∃ a ∈ M, ∃ b ∈ M, e ∈ pathEdges hT a b) ∧
      (∀ a ∈ M, ∀ b ∈ M, ∀ f ∈ pathEdges hT a b, w e ≤ w f) := by
  classical
  let subE := E.filter (fun e => ∃ a ∈ M, ∃ b ∈ M, e ∈ pathEdges hT a b)
  have hne : subE.Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < M.card)
    obtain ⟨e, he⟩ := pathEdges_nonempty hT hab
    exact ⟨e, Finset.mem_filter.mpr ⟨hE ▸ mem_E_of_mem_pathEdges hT he, a, ha, b, hb, he⟩⟩
  obtain ⟨e, he, hmin⟩ := Finset.exists_min_image subE w hne
  have heE : e ∈ E := (Finset.mem_filter.mp he).1
  have hex : ∃ a ∈ M, ∃ b ∈ M, e ∈ pathEdges hT a b := (Finset.mem_filter.mp he).2
  refine ⟨e, heE, hex, fun a ha b hb f hf => ?_⟩
  exact hmin f (Finset.mem_filter.mpr ⟨hE ▸ mem_E_of_mem_pathEdges hT hf, a, ha, b, hb, hf⟩)

private lemma oddF_split_min {L : Finset (Fin n)} {E : Finset (Fin n × Fin n)}
    (hE : E = Finset.univ.filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2))
    (w : Fin n × Fin n → Nat) {M : Finset (Fin n)} (hML : M ⊆ L)
    {e : Fin n × Fin n} (heE : e ∈ E)
    (hmin : ∀ a ∈ M, ∀ b ∈ M, ∀ f ∈ pathEdges hT a b, w e ≤ w f)
    {A B : Finset (Fin n)}
    (hA : A = M.filter (fun x => e ∉ pathEdges hT e.1 x))
    (hB : B = M.filter (fun x => e ∈ pathEdges hT e.1 x))
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    oddF hT L E w M = oddF hT L E w A + oddF hT L E w B + w e := by
  classical
  have heE' : e ∈ Finset.univ.filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2) := hE ▸ heE
  have hadj : T.Adj e.1 e.2 := (Finset.mem_filter.mp heE').2.2
  have hlt : e.1 < e.2 := (Finset.mem_filter.mp heE').2.1
  have hcan : canon e.1 e.2 = e := canon_eq_self hlt
  have hAB_disj : Disjoint A B := by
    rw [hA, hB, Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hAB_un : M = A ∪ B := by
    ext x
    rw [hA, hB, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    tauto
  have hcross : ∀ a ∈ A, ∀ b ∈ B, probeOpt hT L E w a {b} = w e := by
    intro a ha b hb
    have ha1 : a ∈ M.filter (fun x => e ∉ pathEdges hT e.1 x) := hA ▸ ha
    have hb1 : b ∈ M.filter (fun x => e ∈ pathEdges hT e.1 x) := hB ▸ hb
    have haM : a ∈ M := (Finset.mem_filter.mp ha1).1
    have hbM : b ∈ M := (Finset.mem_filter.mp hb1).1
    have ha' : e ∉ pathEdges hT e.1 a := (Finset.mem_filter.mp ha1).2
    have hb' : e ∈ pathEdges hT e.1 b := (Finset.mem_filter.mp hb1).2
    have hab : a ≠ b := fun heq => ha' (heq ▸ hb')
    have he_ab : e ∈ pathEdges hT a b := by
      rw [← hcan, mem_pathEdges_adj_xor hT hadj, hcan]; tauto
    have hle : probeOpt hT L E w a {b} ≤ w e :=
      probeOpt_pair_le hT hE w (hML haM) (hML hbM) hab he_ab
    obtain ⟨f, hf, hwf⟩ := exists_edge_eq_probeOpt_pair hT hE w (hML haM) (hML hbM) hab
    have hge : w e ≤ w f := hmin a haM b hbM f hf
    omega
  have hsame : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → w e ≤ probeOpt hT L E w x {y} := by
    intro x hx y hy hxy
    obtain ⟨f, hf, hwf⟩ := exists_edge_eq_probeOpt_pair hT hE w (hML hx) (hML hy) hxy
    exact hwf ▸ hmin x hx y hy f hf
  obtain ⟨mA, hmA, hmA_min⟩ := Finset.exists_min_image A id hAne
  obtain ⟨mB, hmB, hmB_min⟩ := Finset.exists_min_image B id hBne
  have hmA_ne_mB : mA ≠ mB := fun heq =>
    Finset.disjoint_left.mp hAB_disj hmA (heq ▸ hmB)
  have hterm_A_gt : ∀ i ∈ A, i ≠ mA →
      (M.filter (fun j => j < i)).sup (fun j => probeOpt hT L E w i {j}) =
      (A.filter (fun j => j < i)).sup (fun j => probeOpt hT L E w i {j}) := by
    intro i hi hne
    have hltA : mA < i := lt_of_le_of_ne (hmA_min i hi) hne.symm
    have hiM : i ∈ M := by rw [hAB_un]; exact Finset.mem_union_left _ hi
    have hmAM : mA ∈ M := by rw [hAB_un]; exact Finset.mem_union_left _ hmA
    apply le_antisymm
    · apply Finset.sup_le
      intro j hj
      have hjM : j ∈ M := (Finset.mem_filter.mp hj).1
      have hji : j < i := (Finset.mem_filter.mp hj).2
      rw [hAB_un, Finset.mem_union] at hjM
      rcases hjM with hjA | hjB
      · exact Finset.le_sup (f := fun j => probeOpt hT L E w i {j}) (Finset.mem_filter.mpr ⟨hjA, hji⟩)
      · calc probeOpt hT L E w i {j} = w e := hcross i hi j hjB
          _ ≤ probeOpt hT L E w i {mA} := hsame i hiM mA hmAM hne
          _ ≤ (A.filter (fun j => j < i)).sup (fun j => probeOpt hT L E w i {j}) :=
            Finset.le_sup (f := fun j => probeOpt hT L E w i {j}) (Finset.mem_filter.mpr ⟨hmA, hltA⟩)
    · exact Finset.sup_mono (Finset.filter_subset_filter _ (by rw [hAB_un]; exact Finset.subset_union_left))
  have hterm_B_gt : ∀ i ∈ B, i ≠ mB →
      (M.filter (fun j => j < i)).sup (fun j => probeOpt hT L E w i {j}) =
      (B.filter (fun j => j < i)).sup (fun j => probeOpt hT L E w i {j}) := by
    intro i hi hne
    have hltB : mB < i := lt_of_le_of_ne (hmB_min i hi) hne.symm
    have hiM : i ∈ M := by rw [hAB_un]; exact Finset.mem_union_right _ hi
    have hmBM : mB ∈ M := by rw [hAB_un]; exact Finset.mem_union_right _ hmB
    apply le_antisymm
    · apply Finset.sup_le
      intro j hj
      have hjM : j ∈ M := (Finset.mem_filter.mp hj).1
      have hji : j < i := (Finset.mem_filter.mp hj).2
      rw [hAB_un, Finset.mem_union] at hjM
      rcases hjM with hjA | hjB
      · have hji_ne : j ≠ i := ne_of_lt hji
        have hjM' : j ∈ M := by rw [hAB_un]; exact Finset.mem_union_left _ hjA
        calc probeOpt hT L E w i {j} = probeOpt hT L E w j {i} :=
              probeOpt_pair_symm hT hE w (hML hiM) (hML hjM') hji_ne.symm
          _ = w e := hcross j hjA i hi
          _ ≤ probeOpt hT L E w i {mB} := hsame i hiM mB hmBM hne
          _ ≤ (B.filter (fun j => j < i)).sup (fun j => probeOpt hT L E w i {j}) :=
            Finset.le_sup (f := fun j => probeOpt hT L E w i {j}) (Finset.mem_filter.mpr ⟨hmB, hltB⟩)
      · exact Finset.le_sup (f := fun j => probeOpt hT L E w i {j}) (Finset.mem_filter.mpr ⟨hjB, hji⟩)
    · exact Finset.sup_mono (Finset.filter_subset_filter _ (by rw [hAB_un]; exact Finset.subset_union_right))
  have hmA_inA : (A.filter (fun j => j < mA)).sup (fun j => probeOpt hT L E w mA {j}) = 0 := by
    have hem : A.filter (fun j => j < mA) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hj; exact not_lt.mpr (hmA_min j hj)
    simp [hem]
  have hmB_inB : (B.filter (fun j => j < mB)).sup (fun j => probeOpt hT L E w mB {j}) = 0 := by
    have hem : B.filter (fun j => j < mB) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hj; exact not_lt.mpr (hmB_min j hj)
    simp [hem]
  unfold oddF
  rw [hAB_un, Finset.sum_union hAB_disj]
  rw [← Finset.add_sum_erase A _ hmA, ← Finset.add_sum_erase B _ hmB]
  rw [← Finset.add_sum_erase A (fun i => (A.filter (fun j => j < i)).sup _) hmA,
      ← Finset.add_sum_erase B (fun i => (B.filter (fun j => j < i)).sup _) hmB]
  have hsumA : ∑ i ∈ A.erase mA, ((A ∪ B).filter (fun j => j < i)).sup (fun j => probeOpt hT L E w i {j}) =
      ∑ i ∈ A.erase mA, (A.filter (fun j => j < i)).sup (fun j => probeOpt hT L E w i {j}) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← hAB_un]
    exact hterm_A_gt i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  have hsumB : ∑ i ∈ B.erase mB, ((A ∪ B).filter (fun j => j < i)).sup (fun j => probeOpt hT L E w i {j}) =
      ∑ i ∈ B.erase mB, (B.filter (fun j => j < i)).sup (fun j => probeOpt hT L E w i {j}) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← hAB_un]
    exact hterm_B_gt i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  rw [hsumA, hsumB, hmA_inA, hmB_inB]
  rcases lt_or_gt_of_ne hmA_ne_mB with hltAB | hltBA
  ·
    have hmA_M : ((A ∪ B).filter (fun j => j < mA)).sup (fun j => probeOpt hT L E w mA {j}) = 0 := by
      have hem : (A ∪ B).filter (fun j => j < mA) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.notMem_empty, iff_false, not_and]
        rintro (hj | hj)
        · exact not_lt.mpr (hmA_min j hj)
        · exact not_lt.mpr (le_trans (le_of_lt hltAB) (hmB_min j hj))
      simp [hem]
    have hmB_M : ((A ∪ B).filter (fun j => j < mB)).sup (fun j => probeOpt hT L E w mB {j}) = w e := by
      apply le_antisymm
      · apply Finset.sup_le
        intro j hj
        have hjmB : j < mB := (Finset.mem_filter.mp hj).2
        have hjAB : j ∈ A ∪ B := (Finset.mem_filter.mp hj).1
        rcases Finset.mem_union.mp hjAB with hjA | hjB
        · have hjM : j ∈ M := by rw [hAB_un]; exact Finset.mem_union_left _ hjA
          have hmBM : mB ∈ M := by rw [hAB_un]; exact Finset.mem_union_right _ hmB
          rw [probeOpt_pair_symm hT hE w (hML hmBM) (hML hjM) (ne_of_lt hjmB).symm,
              hcross j hjA mB hmB]
        · exact absurd hjmB (not_lt.mpr (hmB_min j hjB))
      · have hmAM : mA ∈ M := by rw [hAB_un]; exact Finset.mem_union_left _ hmA
        have hmBM : mB ∈ M := by rw [hAB_un]; exact Finset.mem_union_right _ hmB
        calc w e = probeOpt hT L E w mA {mB} := (hcross mA hmA mB hmB).symm
          _ = probeOpt hT L E w mB {mA} :=
            probeOpt_pair_symm hT hE w (hML hmAM) (hML hmBM) hmA_ne_mB
          _ ≤ ((A ∪ B).filter (fun j => j < mB)).sup (fun j => probeOpt hT L E w mB {j}) :=
            Finset.le_sup (f := fun j => probeOpt hT L E w mB {j})
              (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hmA, hltAB⟩)
    rw [hmA_M, hmB_M]; omega
  ·
    have hmB_M : ((A ∪ B).filter (fun j => j < mB)).sup (fun j => probeOpt hT L E w mB {j}) = 0 := by
      have hem : (A ∪ B).filter (fun j => j < mB) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.notMem_empty, iff_false, not_and]
        rintro (hj | hj)
        · exact not_lt.mpr (le_trans (le_of_lt hltBA) (hmA_min j hj))
        · exact not_lt.mpr (hmB_min j hj)
      simp [hem]
    have hmA_M : ((A ∪ B).filter (fun j => j < mA)).sup (fun j => probeOpt hT L E w mA {j}) = w e := by
      apply le_antisymm
      · apply Finset.sup_le
        intro j hj
        have hjmA : j < mA := (Finset.mem_filter.mp hj).2
        have hjAB : j ∈ A ∪ B := (Finset.mem_filter.mp hj).1
        rcases Finset.mem_union.mp hjAB with hjA | hjB
        · exact absurd hjmA (not_lt.mpr (hmA_min j hjA))
        · rw [hcross mA hmA j hjB]
      · calc w e = probeOpt hT L E w mA {mB} := (hcross mA hmA mB hmB).symm
          _ ≤ ((A ∪ B).filter (fun j => j < mA)).sup (fun j => probeOpt hT L E w mA {j}) :=
            Finset.le_sup (f := fun j => probeOpt hT L E w mA {j})
              (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hmB, hltBA⟩)
    rw [hmA_M, hmB_M]; omega

private lemma no_double_far_side {u1 v1 u2 v2 : Fin n}
    (h1 : T.Adj u1 v1) (h2 : T.Adj u2 v2) (hne : canon u1 v1 ≠ canon u2 v2)
    (h12 : canon u1 v1 ∉ pathEdges hT u1 u2)
    (h21 : canon u2 v2 ∉ pathEdges hT u2 u1)
    (x : Fin n) :
    ¬ (canon u1 v1 ∉ pathEdges hT v1 x ∧ canon u2 v2 ∉ pathEdges hT v2 x) := by
  rintro ⟨hx1, hx2⟩
  have he1_v1u2 : pathEdges hT v1 u2 = insert (canon u1 v1) (pathEdges hT u1 u2) :=
    pathEdges_step_away hT h1 h12
  have he2_v1u2 : canon u2 v2 ∉ pathEdges hT v1 u2 := by
    rw [he1_v1u2, Finset.mem_insert]
    rintro (heq | hm)
    · exact hne heq.symm
    · rw [pathEdges_symm] at hm; exact h21 hm
  have he12_v1v2 : pathEdges hT v1 v2 = insert (canon u2 v2) (pathEdges hT v1 u2) := by
    rw [pathEdges_symm hT v1 v2, pathEdges_symm hT v1 u2]
    exact pathEdges_step_away hT h2 (by rwa [pathEdges_symm])
  have he1_in : canon u1 v1 ∈ pathEdges hT v1 v2 := by
    rw [he12_v1v2, he1_v1u2]; simp
  have he2_in : canon u2 v2 ∈ pathEdges hT v1 v2 := by
    rw [he12_v1v2]; simp
  obtain ⟨w, _, _, _, hxw1, _, hxw2, _, h12_u, h12_d⟩ := exists_lca hT x v1 v2
  have he1_nw1 : canon u1 v1 ∉ pathEdges hT w v1 := fun hm =>
    hx1 (by rw [pathEdges_symm, hxw1]; exact Finset.mem_union_right _ hm)
  have he2_nw2 : canon u2 v2 ∉ pathEdges hT w v2 := fun hm =>
    hx2 (by rw [pathEdges_symm, hxw2]; exact Finset.mem_union_right _ hm)
  have he1_w2 : canon u1 v1 ∈ pathEdges hT w v2 := by
    rw [h12_u, Finset.mem_union] at he1_in
    exact he1_in.resolve_left he1_nw1
  have he2_w1 : canon u2 v2 ∈ pathEdges hT w v1 := by
    rw [h12_u, Finset.mem_union] at he2_in
    exact he2_in.resolve_right he2_nw2
  have hv1_sup : v1 ∈ (tpath hT w v2).support := by
    rw [pathEdges, List.mem_toFinset] at he1_w2
    obtain ⟨hs1, hs2⟩ := mem_support_of_mem_walkEdges he1_w2
    unfold canon at hs1 hs2
    split_ifs at hs1 hs2
    · exact hs2
    · exact hs1
  obtain ⟨hsp, _⟩ := pathEdges_split_of_mem_support hT hv1_sup
  have he2_w2 : canon u2 v2 ∈ pathEdges hT w v2 := by
    rw [hsp]; exact Finset.mem_union_left _ he2_w1
  exact Finset.disjoint_left.mp h12_d he2_w1 he2_w2

private lemma edge_sides_nested {e1 e2 : Fin n × Fin n}
    (h1 : e1.1 < e1.2 ∧ T.Adj e1.1 e1.2) (h2 : e2.1 < e2.2 ∧ T.Adj e2.1 e2.2)
    (hne : e1 ≠ e2) :
    (∀ x, e1 ∉ pathEdges hT e1.1 x → e2 ∉ pathEdges hT e2.1 x) ∨
    (∀ x, e1 ∉ pathEdges hT e1.1 x → e2 ∈ pathEdges hT e2.1 x) ∨
    (∀ x, e1 ∈ pathEdges hT e1.1 x → e2 ∉ pathEdges hT e2.1 x) ∨
    (∀ x, e1 ∈ pathEdges hT e1.1 x → e2 ∈ pathEdges hT e2.1 x) := by
  have hc1 : canon e1.1 e1.2 = e1 := canon_eq_self h1.1
  have hc2 : canon e2.1 e2.2 = e2 := canon_eq_self h2.1
  have he2_same : (e1 ∈ pathEdges hT e1.1 e2.1) ↔ (e1 ∈ pathEdges hT e1.1 e2.2) := by
    have hxor := mem_pathEdges_adj_xor hT (x := e2.1) (y := e2.2) h1.2
    rw [hc1] at hxor
    have hni : e1 ∉ pathEdges hT e2.1 e2.2 := by
      rw [pathEdges_adj hT h2.2, hc2, Finset.mem_singleton]; exact hne
    tauto
  have he1_same : (e2 ∈ pathEdges hT e2.1 e1.1) ↔ (e2 ∈ pathEdges hT e2.1 e1.2) := by
    have hxor := mem_pathEdges_adj_xor hT (x := e1.1) (y := e1.2) h2.2
    rw [hc2] at hxor
    have hni : e2 ∉ pathEdges hT e1.1 e1.2 := by
      rw [pathEdges_adj hT h1.2, hc1, Finset.mem_singleton]; exact hne.symm
    tauto
  by_cases ha : e1 ∈ pathEdges hT e1.1 e2.1
  · by_cases hb : e2 ∈ pathEdges hT e2.1 e1.1
    ·
      have h12 : canon e1.2 e1.1 ∉ pathEdges hT e1.2 e2.2 := by
        rw [canon_symm, mem_pathEdges_adj_side hT h1.2, hc1]
        exact not_not.mpr (he2_same.mp ha)
      have h21 : canon e2.2 e2.1 ∉ pathEdges hT e2.2 e1.2 := by
        rw [canon_symm, mem_pathEdges_adj_side hT h2.2, hc2]
        exact not_not.mpr (he1_same.mp hb)
      right; left; intro x hx
      by_contra hnx
      exact no_double_far_side hT h1.2.symm h2.2.symm
        (by rw [canon_symm e1.2 e1.1, canon_symm e2.2 e2.1, hc1, hc2]; exact hne) h12 h21 x
        ⟨by rwa [canon_symm, hc1], by rwa [canon_symm, hc2]⟩
    ·
      have h12 : canon e1.2 e1.1 ∉ pathEdges hT e1.2 e2.1 := by
        rw [canon_symm, mem_pathEdges_adj_side hT h1.2, hc1]
        exact not_not.mpr ha
      have h21 : canon e2.1 e2.2 ∉ pathEdges hT e2.1 e1.2 := by
        rw [hc2]; exact fun h => hb (he1_same.mpr h)
      left; intro x hx
      by_contra hnx
      have hx2 : canon e2.1 e2.2 ∉ pathEdges hT e2.2 x := by
        rw [mem_pathEdges_adj_side hT h2.2, hc2]; exact not_not.mpr hnx
      exact no_double_far_side hT h1.2.symm h2.2
        (by rw [canon_symm e1.2 e1.1, hc1, hc2]; exact hne) h12 h21 x
        ⟨by rwa [canon_symm, hc1], hx2⟩
  · by_cases hb : e2 ∈ pathEdges hT e2.1 e1.1
    ·
      have h12 : canon e1.1 e1.2 ∉ pathEdges hT e1.1 e2.2 := by
        rw [hc1]; exact fun h => ha (he2_same.mpr h)
      have h21 : canon e2.2 e2.1 ∉ pathEdges hT e2.2 e1.1 := by
        rw [canon_symm, mem_pathEdges_adj_side hT h2.2, hc2]
        exact not_not.mpr hb
      right; right; right; intro x hx
      by_contra hnx
      have hx1 : canon e1.1 e1.2 ∉ pathEdges hT e1.2 x := by
        rw [mem_pathEdges_adj_side hT h1.2, hc1]; exact not_not.mpr hx
      exact no_double_far_side hT h1.2 h2.2.symm
        (by rw [canon_symm e2.2 e2.1, hc1, hc2]; exact hne) h12 h21 x
        ⟨hx1, by rwa [canon_symm, hc2]⟩
    ·
      have h12 : canon e1.1 e1.2 ∉ pathEdges hT e1.1 e2.1 := by rwa [hc1]
      have h21 : canon e2.1 e2.2 ∉ pathEdges hT e2.1 e1.1 := by rwa [hc2]
      right; right; left; intro x hx
      by_contra hnx
      have hx1 : canon e1.1 e1.2 ∉ pathEdges hT e1.2 x := by
        rw [mem_pathEdges_adj_side hT h1.2, hc1]; exact not_not.mpr hx
      have hx2 : canon e2.1 e2.2 ∉ pathEdges hT e2.2 x := by
        rw [mem_pathEdges_adj_side hT h2.2, hc2]; exact not_not.mpr hnx
      exact no_double_far_side hT h1.2 h2.2
        (by rw [hc1, hc2]; exact hne) h12 h21 x ⟨hx1, hx2⟩

private lemma oddF_split_le {L : Finset (Fin n)} {E : Finset (Fin n × Fin n)}
    (hE : E = Finset.univ.filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2))
    (w : Fin n × Fin n → Nat) :
    ∀ k : Nat, ∀ M : Finset (Fin n), M.card ≤ k → M ⊆ L →
      ∀ e ∈ E,
        oddF hT L E w M ≤
          oddF hT L E w (M.filter (fun x => e ∉ pathEdges hT e.1 x)) +
          oddF hT L E w (M.filter (fun x => e ∈ pathEdges hT e.1 x)) + w e := by
  classical
  intro k
  induction k with
  | zero =>
    intro M hM _ e _
    have hMe : M = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hM)
    subst hMe; simp [oddF]
  | succ k ih =>
    intro M hM hML e heE
    set M1 := M.filter (fun x => e ∉ pathEdges hT e.1 x)
    set M2 := M.filter (fun x => e ∈ pathEdges hT e.1 x)
    by_cases h1 : M1 = ∅
    · have hM2 : M2 = M := by
        ext x; simp only [M2, Finset.mem_filter, and_iff_left_iff_imp]
        intro hx; by_contra hnx
        have : x ∈ M1 := Finset.mem_filter.mpr ⟨hx, hnx⟩
        rw [h1] at this; exact Finset.notMem_empty _ this
      rw [h1, hM2]; simp [oddF]
    · by_cases h2 : M2 = ∅
      · have hM1 : M1 = M := by
          ext x; simp only [M1, Finset.mem_filter, and_iff_left_iff_imp]
          intro hx; by_contra hnx
          have : x ∈ M2 := Finset.mem_filter.mpr ⟨hx, hnx⟩
          rw [h2] at this; exact Finset.notMem_empty _ this
        rw [h2, hM1]; simp [oddF]
      · have hM1ne : M1.Nonempty := Finset.nonempty_iff_ne_empty.mpr h1
        have hM2ne : M2.Nonempty := Finset.nonempty_iff_ne_empty.mpr h2
        have hMcard2 : 2 ≤ M.card := by
          obtain ⟨a, ha⟩ := hM1ne
          obtain ⟨b, hb⟩ := hM2ne
          have hab : a ≠ b := fun heq =>
            (Finset.mem_filter.mp ha).2 (heq ▸ (Finset.mem_filter.mp hb).2)
          have h1lt : 1 < M.card :=
            Finset.one_lt_card.mpr ⟨a, (Finset.mem_filter.mp ha).1, b, (Finset.mem_filter.mp hb).1, hab⟩
          omega
        obtain ⟨es, hesE, ⟨a0, ha0, b0, hb0, hes_ab⟩, hmin⟩ := exists_min_subtree_edge hT hE w hMcard2
        set A := M.filter (fun x => es ∉ pathEdges hT es.1 x)
        set B := M.filter (fun x => es ∈ pathEdges hT es.1 x)
        have hesE' : es ∈ Finset.univ.filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2) := hE ▸ hesE
        have heE' : e ∈ Finset.univ.filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2) := hE ▸ heE
        have hes_prop : es.1 < es.2 ∧ T.Adj es.1 es.2 := (Finset.mem_filter.mp hesE').2
        have he_prop : e.1 < e.2 ∧ T.Adj e.1 e.2 := (Finset.mem_filter.mp heE').2
        have hAne : A.Nonempty := by
          have hxor := mem_pathEdges_adj_xor hT (x := a0) (y := b0) hes_prop.2
          rw [canon_eq_self hes_prop.1] at hxor
          have hne_sides := hxor.mp hes_ab
          by_cases ha0s : es ∈ pathEdges hT es.1 a0
          · exact ⟨b0, Finset.mem_filter.mpr ⟨hb0, hne_sides.mp ha0s⟩⟩
          · exact ⟨a0, Finset.mem_filter.mpr ⟨ha0, ha0s⟩⟩
        have hBne : B.Nonempty := by
          have hxor := mem_pathEdges_adj_xor hT (x := a0) (y := b0) hes_prop.2
          rw [canon_eq_self hes_prop.1] at hxor
          have hne_sides := hxor.mp hes_ab
          by_cases ha0s : es ∈ pathEdges hT es.1 a0
          · exact ⟨a0, Finset.mem_filter.mpr ⟨ha0, ha0s⟩⟩
          · exact ⟨b0, Finset.mem_filter.mpr ⟨hb0, by tauto⟩⟩
        have hsplitM : oddF hT L E w M = oddF hT L E w A + oddF hT L E w B + w es :=
          oddF_split_min hT hE w hML hesE hmin rfl rfl hAne hBne
        by_cases heq : es = e
        · subst heq; simp only [A, B, M1, M2] at hsplitM ⊢; omega
        · have hA_lt : A.card ≤ k := by
            have hdisj : Disjoint A B := by
              rw [Finset.disjoint_left]; intro x hx1 hx2
              exact (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
            have hun : M = A ∪ B := by
              ext x; simp only [A, B, Finset.mem_union, Finset.mem_filter]; tauto
            have hcard : M.card = A.card + B.card := by rw [hun, Finset.card_union_of_disjoint hdisj]
            have hBpos : 0 < B.card := Finset.card_pos.mpr hBne
            omega
          have hB_lt : B.card ≤ k := by
            have hdisj : Disjoint A B := by
              rw [Finset.disjoint_left]; intro x hx1 hx2
              exact (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
            have hun : M = A ∪ B := by
              ext x; simp only [A, B, Finset.mem_union, Finset.mem_filter]; tauto
            have hcard : M.card = A.card + B.card := by rw [hun, Finset.card_union_of_disjoint hdisj]
            have hApos : 0 < A.card := Finset.card_pos.mpr hAne
            omega
          have hcore :
              ∀ (P Q : Finset (Fin n)) (pE : Fin n → Prop) [DecidablePred pE]
                (pS : Fin n → Prop) [DecidablePred pS],
                (∀ x, pE x ↔ (e ∈ pathEdges hT e.1 x)) ∨ (∀ x, pE x ↔ (e ∉ pathEdges hT e.1 x)) →
                (∀ x, pS x ↔ (es ∈ pathEdges hT es.1 x)) ∨ (∀ x, pS x ↔ (es ∉ pathEdges hT es.1 x)) →
                P = M.filter (fun x => ¬ pS x) →
                Q = M.filter (fun x => pS x) →
                (∀ x, pS x → pE x) →
                P.card ≤ k → Q.Nonempty →
                oddF hT L E w M = oddF hT L E w P + oddF hT L E w Q + w es →
                oddF hT L E w M ≤ oddF hT L E w M1 + oddF hT L E w M2 + w e := by
            intro P Q pE _ pS _ hpE hpS hP hQ hsub hPk hQne hspM
            set R1 := M.filter (fun x => ¬ pE x)
            set R2 := M.filter (fun x => pE x)
            set D := P.filter (fun x => pE x)
            have hRsum : oddF hT L E w R1 + oddF hT L E w R2 = oddF hT L E w M1 + oddF hT L E w M2 := by
              rcases hpE with hEq | hEq
              · have h1' : R1 = M1 := by ext x; simp [R1, M1, hEq]
                have h2' : R2 = M2 := by ext x; simp [R2, M2, hEq]
                rw [h1', h2']
              · have h1' : R1 = M2 := by ext x; simp [R1, M2, hEq]
                have h2' : R2 = M1 := by ext x; simp [R2, M1, hEq]
                rw [h1', h2']; omega
            have hP_f1 : P.filter (fun x => ¬ pE x) = R1 := by
              rw [hP]; ext x; simp only [R1, Finset.mem_filter]
              constructor
              · rintro ⟨⟨hx, _⟩, hne'⟩; exact ⟨hx, hne'⟩
              · rintro ⟨hx, hne'⟩; exact ⟨⟨hx, fun hs => hne' (hsub x hs)⟩, hne'⟩
            have hP_f2 : P.filter (fun x => pE x) = D := rfl
            have hR2_D : D = R2.filter (fun x => ¬ pS x) := by
              dsimp only [D]; rw [hP]; ext x; simp only [R2, Finset.mem_filter]; tauto
            have hR2_Q : Q = R2.filter (fun x => pS x) := by
              rw [hQ]; ext x; simp only [R2, Finset.mem_filter]
              constructor
              · rintro ⟨hx, hs⟩; exact ⟨⟨hx, hsub x hs⟩, hs⟩
              · rintro ⟨⟨hx, _⟩, hs⟩; exact ⟨hx, hs⟩
            by_cases hDne : D.Nonempty
            · have hR2L : R2 ⊆ L := (Finset.filter_subset _ _).trans hML
              have hR2M : R2 ⊆ M := Finset.filter_subset _ _
              have hR2_split : oddF hT L E w R2 = oddF hT L E w D + oddF hT L E w Q + w es := by
                rcases hpS with hEq | hEq
                · have hD' : D = R2.filter (fun x => es ∉ pathEdges hT es.1 x) := by
                    rw [hR2_D]; ext x; simp [hEq]
                  have hQ' : Q = R2.filter (fun x => es ∈ pathEdges hT es.1 x) := by
                    rw [hR2_Q]; ext x; simp [hEq]
                  exact oddF_split_min hT hE w hR2L hesE
                    (fun a ha b hb f hf => hmin a (hR2M ha) b (hR2M hb) f hf)
                    hD' hQ' hDne hQne
                · have hQ' : Q = R2.filter (fun x => es ∉ pathEdges hT es.1 x) := by
                    rw [hR2_Q]; ext x; simp [hEq]
                  have hD' : D = R2.filter (fun x => es ∈ pathEdges hT es.1 x) := by
                    rw [hR2_D]; ext x; simp [hEq]
                  have := oddF_split_min hT hE w hR2L hesE
                    (fun a ha b hb f hf => hmin a (hR2M ha) b (hR2M hb) f hf)
                    hQ' hD' hQne hDne
                  omega
              have hPL : P ⊆ L := (hP ▸ Finset.filter_subset _ _).trans hML
              have hihP := ih P hPk hPL e heE
              have hPsum :
                  oddF hT L E w (P.filter (fun x => e ∉ pathEdges hT e.1 x)) +
                  oddF hT L E w (P.filter (fun x => e ∈ pathEdges hT e.1 x)) =
                  oddF hT L E w R1 + oddF hT L E w D := by
                rcases hpE with hEq | hEq
                · have h1' : P.filter (fun x => e ∉ pathEdges hT e.1 x) = R1 := by
                    rw [← hP_f1]; ext x; simp [hEq]
                  have h2' : P.filter (fun x => e ∈ pathEdges hT e.1 x) = D := by
                    rw [← hP_f2]; ext x; simp [hEq]
                  rw [h1', h2']
                · have h1' : P.filter (fun x => e ∉ pathEdges hT e.1 x) = D := by
                    rw [← hP_f2]; ext x; simp [hEq]
                  have h2' : P.filter (fun x => e ∈ pathEdges hT e.1 x) = R1 := by
                    rw [← hP_f1]; ext x; simp [hEq]
                  rw [h1', h2']; omega
              omega
            · have hDe : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hDne
              have hPR1 : P = R1 := by
                rw [← hP_f1]
                ext x; simp only [Finset.mem_filter, iff_self_and]
                intro hx hpe
                have : x ∈ D := Finset.mem_filter.mpr ⟨hx, hpe⟩
                rw [hDe] at this; exact Finset.notMem_empty _ this
              have hQR2 : Q = R2 := by
                rw [hR2_Q]
                ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
                intro hx; by_contra hns
                have : x ∈ D := by rw [hR2_D]; exact Finset.mem_filter.mpr ⟨hx, hns⟩
                rw [hDe] at this; exact Finset.notMem_empty _ this
              obtain ⟨x1, hx1⟩ := hM1ne
              obtain ⟨x2, hx2⟩ := hM2ne
              have he_in : e ∈ pathEdges hT x1 x2 := by
                rw [← canon_eq_self he_prop.1, mem_pathEdges_adj_xor hT he_prop.2, canon_eq_self he_prop.1]
                have h1' := (Finset.mem_filter.mp hx1).2
                have h2' := (Finset.mem_filter.mp hx2).2
                tauto
              have hwle : w es ≤ w e :=
                hmin x1 (Finset.mem_filter.mp hx1).1 x2 (Finset.mem_filter.mp hx2).1 e he_in
              rw [hPR1, hQR2] at hspM
              omega
          rcases edge_sides_nested hT hes_prop he_prop heq with hn1 | hn2 | hn3 | hn4
          ·
            exact hcore B A (fun x => e ∉ pathEdges hT e.1 x) (fun x => es ∉ pathEdges hT es.1 x)
              (Or.inr fun _ => Iff.rfl) (Or.inr fun _ => Iff.rfl)
              (by ext x; simp [B]) (by ext x; simp [A]) hn1 hB_lt hAne (by omega)
          ·
            exact hcore B A (fun x => e ∈ pathEdges hT e.1 x) (fun x => es ∉ pathEdges hT es.1 x)
              (Or.inl fun _ => Iff.rfl) (Or.inr fun _ => Iff.rfl)
              (by ext x; simp [B]) (by ext x; simp [A]) hn2 hB_lt hAne (by omega)
          ·
            exact hcore A B (fun x => e ∉ pathEdges hT e.1 x) (fun x => es ∈ pathEdges hT es.1 x)
              (Or.inr fun _ => Iff.rfl) (Or.inl fun _ => Iff.rfl)
              rfl rfl hn3 hA_lt hBne hsplitM
          ·
            exact hcore A B (fun x => e ∈ pathEdges hT e.1 x) (fun x => es ∈ pathEdges hT es.1 x)
              (Or.inl fun _ => Iff.rfl) (Or.inl fun _ => Iff.rfl)
              rfl rfl hn4 hA_lt hBne hsplitM

private lemma exists_multiway_eq_oddF {L : Finset (Fin n)} {E : Finset (Fin n × Fin n)}
    (hE : E = Finset.univ.filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2))
    (w : Fin n × Fin n → Nat) :
    ∀ k : Nat, ∀ M : Finset (Fin n), M.card ≤ k → M ⊆ L →
      ∃ s : Fin n × Fin n → Nat,
        (∀ a ∈ M, ∀ b ∈ M, a ≠ b → 1 ≤ dist hT s a b) ∧
        cost E w s = oddF hT L E w M := by
  classical
  intro k
  induction k with
  | zero =>
    intro M hM _
    have hMe : M = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hM)
    subst hMe
    exact ⟨fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), by simp [cost, oddF]⟩
  | succ k ih =>
    intro M hM hML
    by_cases hM2 : 2 ≤ M.card
    · obtain ⟨es, hesE, ⟨a0, ha0, b0, hb0, hes_ab⟩, hmin⟩ := exists_min_subtree_edge hT hE w hM2
      set A := M.filter (fun x => es ∉ pathEdges hT es.1 x)
      set B := M.filter (fun x => es ∈ pathEdges hT es.1 x)
      have hesE' : es ∈ Finset.univ.filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2) := hE ▸ hesE
      have hes_prop : es.1 < es.2 ∧ T.Adj es.1 es.2 := (Finset.mem_filter.mp hesE').2
      have hAne : A.Nonempty := by
        have hxor := mem_pathEdges_adj_xor hT (x := a0) (y := b0) hes_prop.2
        rw [canon_eq_self hes_prop.1] at hxor
        have hne_sides := hxor.mp hes_ab
        by_cases ha0s : es ∈ pathEdges hT es.1 a0
        · exact ⟨b0, Finset.mem_filter.mpr ⟨hb0, hne_sides.mp ha0s⟩⟩
        · exact ⟨a0, Finset.mem_filter.mpr ⟨ha0, ha0s⟩⟩
      have hBne : B.Nonempty := by
        have hxor := mem_pathEdges_adj_xor hT (x := a0) (y := b0) hes_prop.2
        rw [canon_eq_self hes_prop.1] at hxor
        have hne_sides := hxor.mp hes_ab
        by_cases ha0s : es ∈ pathEdges hT es.1 a0
        · exact ⟨a0, Finset.mem_filter.mpr ⟨ha0, ha0s⟩⟩
        · exact ⟨b0, Finset.mem_filter.mpr ⟨hb0, by tauto⟩⟩
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
      have hun : M = A ∪ B := by
        ext x; simp only [A, B, Finset.mem_union, Finset.mem_filter]; tauto
      have hcard : M.card = A.card + B.card := by rw [hun, Finset.card_union_of_disjoint hdisj]
      have hA_le : A.card ≤ k := by have := Finset.card_pos.mpr hBne; omega
      have hB_le : B.card ≤ k := by have := Finset.card_pos.mpr hAne; omega
      obtain ⟨sA, hsA, hcA⟩ := ih A hA_le ((Finset.filter_subset _ _).trans hML)
      obtain ⟨sB, hsB, hcB⟩ := ih B hB_le ((Finset.filter_subset _ _).trans hML)
      let s : Fin n × Fin n → Nat := fun e => sA e + sB e + (if e = es then 1 else 0)
      refine ⟨s, ?_, ?_⟩
      · intro a ha b hb hab
        rw [hun, Finset.mem_union] at ha hb
        have hds : dist hT s a b = dist hT sA a b + dist hT sB a b +
            dist hT (fun e => if e = es then 1 else 0) a b := by
          simp only [s, dist_add]
        rw [hds]
        rcases ha with haA | haB <;> rcases hb with hbA | hbB
        · have := hsA a haA b hbA hab; omega
        · have hes_in : es ∈ pathEdges hT a b := by
            rw [← canon_eq_self hes_prop.1, mem_pathEdges_adj_xor hT hes_prop.2,
                canon_eq_self hes_prop.1]
            have h1 := (Finset.mem_filter.mp haA).2
            have h2 := (Finset.mem_filter.mp hbB).2
            tauto
          have hd1 : 1 ≤ dist hT (fun e => if e = es then 1 else 0) a b := by
            unfold dist
            calc 1 = (if es = es then 1 else 0) := by simp
              _ ≤ ∑ e ∈ pathEdges hT a b, (if e = es then 1 else 0) :=
                Finset.single_le_sum (f := fun e => if e = es then 1 else 0) (fun _ _ => Nat.zero_le _) hes_in
          omega
        · have hes_in : es ∈ pathEdges hT a b := by
            rw [← canon_eq_self hes_prop.1, mem_pathEdges_adj_xor hT hes_prop.2,
                canon_eq_self hes_prop.1]
            have h1 := (Finset.mem_filter.mp haB).2
            have h2 := (Finset.mem_filter.mp hbA).2
            tauto
          have hd1 : 1 ≤ dist hT (fun e => if e = es then 1 else 0) a b := by
            unfold dist
            calc 1 = (if es = es then 1 else 0) := by simp
              _ ≤ ∑ e ∈ pathEdges hT a b, (if e = es then 1 else 0) :=
                Finset.single_le_sum (f := fun e => if e = es then 1 else 0) (fun _ _ => Nat.zero_le _) hes_in
          omega
        · have := hsB a haB b hbB hab; omega
      · have hce : cost E w (fun e => if e = es then 1 else 0) = w es := by
          unfold cost
          rw [Finset.sum_eq_single es]
          · simp
          · intro f _ hne; simp [hne]
          · intro hne; exact absurd hesE hne
        have hct : cost E w s = cost E w sA + cost E w sB + w es := by
          simp only [s, cost_add, hce]
        rw [hct, hcA, hcB, oddF_split_min hT hE w hML hesE hmin rfl rfl hAne hBne]
    ·
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro a ha b hb hab
        have h1lt : 1 < M.card := Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab⟩
        omega
      · rw [cost_zero]
        symm
        unfold oddF
        refine Finset.sum_eq_zero fun i hi => ?_
        have hem : M.filter (fun j => j < i) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hj hji
          have h1lt : 1 < M.card := Finset.one_lt_card.mpr ⟨j, hj, i, hi, ne_of_lt hji⟩
          omega
        simp [hem]

private lemma oddF_le_multiway_cost {L : Finset (Fin n)} {E : Finset (Fin n × Fin n)}
    (hE : E = Finset.univ.filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2))
    (w : Fin n × Fin n → Nat) :
    ∀ k : Nat, ∀ M : Finset (Fin n), M.card ≤ k → M ⊆ L →
      ∀ s : Fin n × Fin n → Nat,
        (∀ a ∈ M, ∀ b ∈ M, a ≠ b → 1 ≤ dist hT s a b) →
        oddF hT L E w M ≤ cost E w s := by
  classical
  intro k
  induction k with
  | zero =>
    intro M hM _ s _
    have hMe : M = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hM)
    subst hMe; simp [oddF]
  | succ k ih =>
    intro M hM hML s hs
    by_cases hM2 : 2 ≤ M.card
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < M.card)
      have hd : 1 ≤ dist hT s a b := hs a ha b hb hab
      have hex : ∃ e ∈ pathEdges hT a b, 1 ≤ s e := by
        by_contra hall
        push_neg at hall
        have h0 : dist hT s a b = 0 := by
          unfold dist; exact Finset.sum_eq_zero fun e he => Nat.lt_one_iff.mp (hall e he)
        omega
      obtain ⟨e, he_ab, hse⟩ := hex
      have heE : e ∈ E := hE ▸ mem_E_of_mem_pathEdges hT he_ab
      have heE' : e ∈ Finset.univ.filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2) := hE ▸ heE
      have he_prop : e.1 < e.2 ∧ T.Adj e.1 e.2 := (Finset.mem_filter.mp heE').2
      set M1 := M.filter (fun x => e ∉ pathEdges hT e.1 x)
      set M2 := M.filter (fun x => e ∈ pathEdges hT e.1 x)
      have hM1ne : M1.Nonempty := by
        have hxor := mem_pathEdges_adj_xor hT (x := a) (y := b) he_prop.2
        rw [canon_eq_self he_prop.1] at hxor
        have hne_s := hxor.mp he_ab
        by_cases has : e ∈ pathEdges hT e.1 a
        · exact ⟨b, Finset.mem_filter.mpr ⟨hb, hne_s.mp has⟩⟩
        · exact ⟨a, Finset.mem_filter.mpr ⟨ha, has⟩⟩
      have hM2ne : M2.Nonempty := by
        have hxor := mem_pathEdges_adj_xor hT (x := a) (y := b) he_prop.2
        rw [canon_eq_self he_prop.1] at hxor
        have hne_s := hxor.mp he_ab
        by_cases has : e ∈ pathEdges hT e.1 a
        · exact ⟨a, Finset.mem_filter.mpr ⟨ha, has⟩⟩
        · exact ⟨b, Finset.mem_filter.mpr ⟨hb, by tauto⟩⟩
      have hdisj : Disjoint M1 M2 := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
      have hun : M = M1 ∪ M2 := by
        ext x; simp only [M1, M2, Finset.mem_union, Finset.mem_filter]; tauto
      have hcard : M.card = M1.card + M2.card := by rw [hun, Finset.card_union_of_disjoint hdisj]
      have hM1_le : M1.card ≤ k := by have := Finset.card_pos.mpr hM2ne; omega
      have hM2_le : M2.card ≤ k := by have := Finset.card_pos.mpr hM1ne; omega
      let s1 : Fin n × Fin n → Nat := fun f =>
        if f ≠ e ∧ e ∉ pathEdges hT e.1 f.1 then s f else 0
      let s2 : Fin n × Fin n → Nat := fun f =>
        if f ≠ e ∧ e ∈ pathEdges hT e.1 f.1 then s f else 0
      have hside_edge : ∀ x y : Fin n, ∀ f ∈ pathEdges hT x y,
          (e ∉ pathEdges hT e.1 x → e ∉ pathEdges hT e.1 y → f ≠ e ∧ e ∉ pathEdges hT e.1 f.1) ∧
          (e ∈ pathEdges hT e.1 x → e ∈ pathEdges hT e.1 y → f ≠ e ∧ e ∈ pathEdges hT e.1 f.1) := by
        intro x y f hf
        have hne_e : (e ∉ pathEdges hT e.1 x ∧ e ∉ pathEdges hT e.1 y ∨
                      e ∈ pathEdges hT e.1 x ∧ e ∈ pathEdges hT e.1 y) → f ≠ e := by
          intro hsame heq; subst heq
          have hxor := mem_pathEdges_adj_xor hT (x := x) (y := y) he_prop.2
          rw [canon_eq_self he_prop.1] at hxor
          have := hxor.mp hf
          tauto
        have hf1_sup : f.1 ∈ (tpath hT x y).support := by
          rw [pathEdges, List.mem_toFinset] at hf
          exact (mem_support_of_mem_walkEdges hf).1
        obtain ⟨hsp, _⟩ := pathEdges_split_of_mem_support hT hf1_sup
        constructor
        · intro hx hy
          refine ⟨hne_e (Or.inl ⟨hx, hy⟩), ?_⟩
          intro hm
          have he_xf : e ∈ pathEdges hT x f.1 := by
            rw [← canon_eq_self he_prop.1, mem_pathEdges_adj_xor hT he_prop.2, canon_eq_self he_prop.1]
            tauto
          have he_xy : e ∈ pathEdges hT x y := by rw [hsp]; exact Finset.mem_union_left _ he_xf
          have hxor := mem_pathEdges_adj_xor hT (x := x) (y := y) he_prop.2
          rw [canon_eq_self he_prop.1] at hxor
          exact hx ((hxor.mp he_xy).mpr hy)
        · intro hx hy
          refine ⟨hne_e (Or.inr ⟨hx, hy⟩), ?_⟩
          by_contra hm
          have he_xf : e ∈ pathEdges hT x f.1 := by
            rw [← canon_eq_self he_prop.1, mem_pathEdges_adj_xor hT he_prop.2, canon_eq_self he_prop.1]
            tauto
          have he_xy : e ∈ pathEdges hT x y := by rw [hsp]; exact Finset.mem_union_left _ he_xf
          have hxor := mem_pathEdges_adj_xor hT (x := x) (y := y) he_prop.2
          rw [canon_eq_self he_prop.1] at hxor
          exact (hxor.mp he_xy).mp hx hy
      have hs1 : ∀ x ∈ M1, ∀ y ∈ M1, x ≠ y → 1 ≤ dist hT s1 x y := by
        intro x hx y hy hxy
        have h1 : dist hT s1 x y = dist hT s x y := by
          unfold dist
          refine Finset.sum_congr rfl fun f hf => ?_
          have hp := (hside_edge x y f hf).1 (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
          simp [s1, hp]
        rw [h1]
        exact hs x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
      have hs2 : ∀ x ∈ M2, ∀ y ∈ M2, x ≠ y → 1 ≤ dist hT s2 x y := by
        intro x hx y hy hxy
        have h1 : dist hT s2 x y = dist hT s x y := by
          unfold dist
          refine Finset.sum_congr rfl fun f hf => ?_
          have hp := (hside_edge x y f hf).2 (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
          simp [s2, hp]
        rw [h1]
        exact hs x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
      have hcost_le : cost E w s1 + cost E w s2 + w e ≤ cost E w s := by
        have hce : cost E w (fun f => if f = e then 1 else 0) = w e := by
          unfold cost
          rw [Finset.sum_eq_single e]
          · simp
          · intro f _ hne; simp [hne]
          · intro hne; exact absurd heE hne
        rw [← hce, ← cost_add, ← cost_add]
        apply cost_mono
        intro f _
        by_cases hfe : f = e
        · subst hfe; simp [s1, s2]; exact hse
        · by_cases hside : e ∈ pathEdges hT e.1 f.1
          · simp [s1, s2, hfe, hside]
          · simp [s1, s2, hfe, hside]
      have hih1 := ih M1 hM1_le ((Finset.filter_subset _ _).trans hML) s1 hs1
      have hih2 := ih M2 hM2_le ((Finset.filter_subset _ _).trans hML) s2 hs2
      have hsp := oddF_split_le hT hE w M.card M le_rfl hML e heE
      dsimp only [M1, M2] at hih1 hih2
      omega
    · have h0 : oddF hT L E w M = 0 := by
        unfold oddF
        refine Finset.sum_eq_zero fun i hi => ?_
        have hem : M.filter (fun j => j < i) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hj hji
          have h1lt : 1 < M.card := Finset.one_lt_card.mpr ⟨j, hj, i, hi, ne_of_lt hji⟩
          omega
        simp [hem]
      rw [h0]; exact Nat.zero_le _

private lemma sum_interval_indicator (m lo hi : Nat) :
    (∑ t ∈ Finset.range m, if lo ≤ t ∧ t < hi then 1 else 0) = min m hi - lo := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs <;> omega

private lemma layer_count_identity (q a b : Nat) (ha : a ≤ q) (hb : b ≤ q) :
    (∑ t ∈ Finset.range (q / 2),
      ((if q - t ≤ a ∧ t < b then 1 else 0) + (if q - t ≤ b ∧ t < a then 1 else 0))) +
    (if q % 2 = 1 ∧ q / 2 < a ∧ q / 2 < b then 1 else 0) = a + b - q := by
  rw [Finset.sum_add_distrib]
  have h1 : (∑ t ∈ Finset.range (q / 2), if q - t ≤ a ∧ t < b then 1 else 0) =
      min (q / 2) b - (q - a) := by
    rw [← sum_interval_indicator]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htm : t < q / 2 := Finset.mem_range.mp ht
    split_ifs <;> omega
  have h2 : (∑ t ∈ Finset.range (q / 2), if q - t ≤ b ∧ t < a then 1 else 0) =
      min (q / 2) a - (q - b) := by
    rw [← sum_interval_indicator]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htm : t < q / 2 := Finset.mem_range.mp ht
    split_ifs <;> omega
  rw [h1, h2]
  split_ifs <;> omega

private lemma theorem_B_upper
    (L : Finset (Fin n)) (E : Finset (Fin n × Fin n))
    (hE : E = Finset.univ.filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2))
    (w : Fin n × Fin n → Nat) (q : Nat) (h : Fin n → Nat) (hh : ∀ i ∈ L, h i ≤ q) :
    optVal hT L E w q h ≤
      (∑ t ∈ Finset.range (q / 2),
        ∑ i ∈ L.filter (fun i => q - t ≤ h i),
          probeOpt hT L E w i ((L.filter (fun i => t < h i)).erase i)) +
      (q % 2) * oddF hT L E w (L.filter (fun i => q / 2 < h i)) := by
  classical
  let pos := fun t => L.filter (fun i => t < h i)
  let high := fun t => L.filter (fun i => q - t ≤ h i)
  let mid := pos (q / 2)
  have hprobe_ex : ∀ t : Nat, ∀ i ∈ L,
      ∃ s : Fin n × Fin n → Nat,
        (∀ j ∈ (pos t).erase i, 1 ≤ dist hT s i j) ∧
        cost E w s = probeOpt hT L E w i ((pos t).erase i) := by
    intro t i hi
    have hne := optVal_nonempty hT L E w 2
      (fun j => if j = i then 2 else if j ∈ (pos t).erase i then 1 else 0)
      (fun a _ => by split_ifs <;> omega)
    obtain ⟨s, hs, hsc⟩ := Nat.sInf_mem hne
    rw [probeOpt_valid_iff hT hi] at hs
    refine ⟨s, fun j hj => ?_, hsc⟩
    have hjL : j ∈ L := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1
    exact hs j hjL hj (Finset.ne_of_mem_erase hj)
  choose sP hsP_val hsP_cost using hprobe_ex
  obtain ⟨sM, hsM_val, hsM_cost⟩ := exists_multiway_eq_oddF hT hE w mid.card mid le_rfl (Finset.filter_subset _ _)
  let sTot : Fin n × Fin n → Nat := fun e =>
    (∑ t ∈ Finset.range (q / 2), ∑ i ∈ high t,
      if hi : i ∈ L then sP t i hi e else 0) + (q % 2) * sM e
  have hsTot_cost : cost E w sTot =
      (∑ t ∈ Finset.range (q / 2), ∑ i ∈ high t, probeOpt hT L E w i ((pos t).erase i)) +
      (q % 2) * oddF hT L E w mid := by
    simp only [sTot, cost_add, cost_sum, cost_smul, hsM_cost]
    congr 1
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i hi => ?_
    have hiL : i ∈ L := (Finset.mem_filter.mp hi).1
    simp [hiL, hsP_cost t i hiL]
  have hsTot_val : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → h a + h b ≤ q + dist hT sTot a b := by
    intro a ha b hb hab
    have hd : dist hT sTot a b =
        (∑ t ∈ Finset.range (q / 2), ∑ i ∈ high t,
          dist hT (fun e => if hi : i ∈ L then sP t i hi e else 0) a b) +
        (q % 2) * dist hT sM a b := by
      simp only [sTot, dist_add, dist_sum, dist_smul]
    have hlayer : ∀ t ∈ Finset.range (q / 2),
        (if q - t ≤ h a ∧ t < h b then 1 else 0) + (if q - t ≤ h b ∧ t < h a then 1 else 0) ≤
        ∑ i ∈ high t, dist hT (fun e => if hi : i ∈ L then sP t i hi e else 0) a b := by
      intro t _
      let f : Fin n → Nat := fun i => dist hT (fun e => if hi : i ∈ L then sP t i hi e else 0) a b
      have hfa : (if q - t ≤ h a ∧ t < h b then 1 else 0) ≤ if a ∈ high t then f a else 0 := by
        split_ifs with h1 h2 h2
        · have hb' : b ∈ (pos t).erase a :=
            Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_filter.mpr ⟨hb, h1.2⟩⟩
          simpa [f, ha] using hsP_val t a ha b hb'
        · exact absurd (Finset.mem_filter.mpr ⟨ha, h1.1⟩) h2
        · exact Nat.zero_le _
        · exact le_rfl
      have hfb : (if q - t ≤ h b ∧ t < h a then 1 else 0) ≤ if b ∈ high t then f b else 0 := by
        split_ifs with h1 h2 h2
        · have ha' : a ∈ (pos t).erase b :=
            Finset.mem_erase.mpr ⟨hab, Finset.mem_filter.mpr ⟨ha, h1.2⟩⟩
          have := hsP_val t b hb a ha'
          rw [dist_symm] at this
          simpa [f, hb] using this
        · exact absurd (Finset.mem_filter.mpr ⟨hb, h1.1⟩) h2
        · exact Nat.zero_le _
        · exact le_rfl
      have htwo : (if a ∈ high t then f a else 0) + (if b ∈ high t then f b else 0) ≤
          ∑ i ∈ high t, f i := by
        by_cases haH : a ∈ high t
        · by_cases hbH : b ∈ high t
          · rw [if_pos haH, if_pos hbH]
            have hsub : ({a, b} : Finset (Fin n)) ⊆ high t := by
              intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
            calc f a + f b = ∑ i ∈ ({a, b} : Finset (Fin n)), f i := by
                  rw [Finset.sum_pair hab]
              _ ≤ ∑ i ∈ high t, f i := Finset.sum_le_sum_of_subset hsub
          · rw [if_pos haH, if_neg hbH, add_zero]
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) haH
        · by_cases hbH : b ∈ high t
          · rw [if_neg haH, if_pos hbH, zero_add]
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hbH
          · rw [if_neg haH, if_neg hbH]; exact Nat.zero_le _
      dsimp only [f] at hfa hfb htwo
      omega
    have hmid_bd : (if q % 2 = 1 ∧ q / 2 < h a ∧ q / 2 < h b then 1 else 0) ≤
        (q % 2) * dist hT sM a b := by
      split_ifs with hm
      · have haM : a ∈ mid := Finset.mem_filter.mpr ⟨ha, hm.2.1⟩
        have hbM : b ∈ mid := Finset.mem_filter.mpr ⟨hb, hm.2.2⟩
        have := hsM_val a haM b hbM hab
        rw [hm.1, one_mul]; exact this
      · exact Nat.zero_le _
    have hsum_le :
        (∑ t ∈ Finset.range (q / 2),
          ((if q - t ≤ h a ∧ t < h b then 1 else 0) + (if q - t ≤ h b ∧ t < h a then 1 else 0))) +
        (if q % 2 = 1 ∧ q / 2 < h a ∧ q / 2 < h b then 1 else 0) ≤ dist hT sTot a b := by
      rw [hd]
      exact Nat.add_le_add (Finset.sum_le_sum hlayer) hmid_bd
    have hid := layer_count_identity q (h a) (h b) (hh a ha) (hh b hb)
    omega
  exact hsTot_cost ▸ Nat.sInf_le ⟨sTot, hsTot_val, rfl⟩

private noncomputable def near (i : Fin n) (e : Fin n × Fin n) : Fin n :=
  if e ∈ pathEdges hT i e.1 then e.2 else e.1

private lemma pathEdges_near_subset {i x : Fin n} {e : Fin n × Fin n}
    (heE : e.1 < e.2 ∧ T.Adj e.1 e.2) (he : e ∈ pathEdges hT i x) :
    pathEdges hT i (near hT i e) ⊆ pathEdges hT i x ∧ e ∉ pathEdges hT i (near hT i e) := by
  have hcan : canon e.1 e.2 = e := canon_eq_self heE.1
  have hside := mem_pathEdges_adj_side hT (x := i) heE.2
  rw [pathEdges_symm hT e.2 i, pathEdges_symm hT e.1 i, hcan] at hside
  have hnot_near : e ∉ pathEdges hT i (near hT i e) := by
    unfold near
    split_ifs with h1
    · exact fun h2 => hside.mp h2 h1
    · exact h1
  refine ⟨?_, hnot_near⟩
  have hmem_sup : near hT i e ∈ (tpath hT i x).support := by
    rw [pathEdges, List.mem_toFinset] at he
    obtain ⟨h1, h2⟩ := mem_support_of_mem_walkEdges he
    unfold near; split_ifs <;> assumption
  obtain ⟨hsp, _⟩ := pathEdges_split_of_mem_support hT hmem_sup
  rw [hsp]; exact Finset.subset_union_left

private lemma walk_first_pos_edge (s : Fin n × Fin n → Nat)
    {i j : Fin n} (p : T.Walk i j) (hp : p.IsPath)
    (hpos : 1 ≤ ((walkEdges p).map s).sum) :
    ∃ e ∈ walkEdges p,
      1 ≤ s e ∧
      e.1 < e.2 ∧ T.Adj e.1 e.2 ∧
      dist hT s i (near hT i e) = 0 := by
  induction p with
  | nil => simp [walkEdges] at hpos
  | @cons a b j h0 q ih =>
    simp only [walkEdges, List.map_cons, List.sum_cons] at hpos
    by_cases hs0 : 1 ≤ s (canon a b)
    · refine ⟨canon a b, by simp [walkEdges], hs0,
        canon_fst_lt_snd (T.ne_of_adj h0), ?_, ?_⟩
      · unfold canon; split_ifs
        · exact h0
        · exact h0.symm
      · have hnear : near hT a (canon a b) = a := by
          unfold near canon
          split_ifs with hlt hm hm
          · simp [pathEdges_self] at hm
          · rfl
          · rfl
          · simp [pathEdges_adj hT h0, canon, hlt] at hm
        rw [hnear, dist_self]
    · have h0eq : s (canon a b) = 0 := by omega
      have hqpos : 1 ≤ ((walkEdges q).map s).sum := by omega
      obtain ⟨e, heq, hse, hlt, hadj, hdist_b⟩ := ih hp.of_cons hqpos
      have hp_eq : SimpleGraph.Walk.cons h0 q = tpath hT a j := tpath_unique hT hp
      have hq_eq : q = tpath hT b j := tpath_unique hT hp.of_cons
      have hba_ni : canon a b ∉ pathEdges hT b j := by
        have hnd := walkEdges_nodup hp
        rw [walkEdges, List.nodup_cons] at hnd
        rw [pathEdges, ← hq_eq, List.mem_toFinset]
        exact hnd.1
      have hne_e : e ≠ canon a b := by
        intro heq'; subst heq'
        exact hba_ni (by rw [pathEdges, ← hq_eq, List.mem_toFinset]; exact heq)
      have he_in_bj : e ∈ pathEdges hT b j := by
        rw [pathEdges, ← hq_eq, List.mem_toFinset]; exact heq
      have hnear_same : near hT a e = near hT b e := by
        have h1 : pathEdges hT a e.1 = symmDiff {canon a b} (pathEdges hT b e.1) := by
          rw [pathEdges_symmDiff hT b a e.1, pathEdges_adj hT h0.symm, canon_symm]
        have hmem_iff : e ∈ pathEdges hT a e.1 ↔ e ∈ pathEdges hT b e.1 := by
          rw [h1, Finset.mem_symmDiff, Finset.mem_singleton]
          tauto
        unfold near; simp [hmem_iff]
      have hnear_b_sup : near hT b e ∈ (tpath hT b j).support := by
        rw [pathEdges, List.mem_toFinset] at he_in_bj
        obtain ⟨hs1, hs2⟩ := mem_support_of_mem_walkEdges he_in_bj
        unfold near; split_ifs <;> assumption
      have hba_ni_near : canon a b ∉ pathEdges hT b (near hT b e) := by
        intro hm
        obtain ⟨hsp, _⟩ := pathEdges_split_of_mem_support hT hnear_b_sup
        exact hba_ni (by rw [hsp]; exact Finset.mem_union_left _ hm)
      have hpath_a_near : pathEdges hT a (near hT b e) =
          insert (canon a b) (pathEdges hT b (near hT b e)) := by
        rw [canon_symm]; exact pathEdges_step_away hT h0.symm (by rwa [canon_symm])
      refine ⟨e, List.mem_cons_of_mem _ heq, hse, hlt, hadj, ?_⟩
      rw [hnear_same]
      unfold dist
      rw [hpath_a_near, Finset.sum_insert hba_ni_near, h0eq, zero_add]
      exact hdist_b

private lemma walk_edge_order {i x : Fin n} (p : T.Walk i x) (hp : p.IsPath)
    {e1 e2 : Fin n × Fin n} (h1 : e1 ∈ walkEdges p) (h2 : e2 ∈ walkEdges p) (hne : e1 ≠ e2) :
    e1 ∈ pathEdges hT i (near hT i e2) ∨ e2 ∈ pathEdges hT i (near hT i e1) := by
  induction p with
  | nil => simp [walkEdges] at h1
  | @cons a b x h0 q ih =>
    have hp_eq : SimpleGraph.Walk.cons h0 q = tpath hT a x := tpath_unique hT hp
    have hq_eq : q = tpath hT b x := tpath_unique hT hp.of_cons
    have hba_ni : canon a b ∉ pathEdges hT b x := by
      have hnd := walkEdges_nodup hp
      rw [walkEdges, List.nodup_cons] at hnd
      rw [pathEdges, ← hq_eq, List.mem_toFinset]
      exact hnd.1
    have hstep_sub : ∀ e ∈ walkEdges q,
        near hT a e = near hT b e ∧
        pathEdges hT a (near hT b e) = insert (canon a b) (pathEdges hT b (near hT b e)) := by
      intro e heq
      have he_bj : e ∈ pathEdges hT b x := by
        rw [pathEdges, ← hq_eq, List.mem_toFinset]; exact heq
      have hne_ab : e ≠ canon a b := fun heq' => hba_ni (heq' ▸ he_bj)
      have h1' : pathEdges hT a e.1 = symmDiff {canon a b} (pathEdges hT b e.1) := by
        rw [pathEdges_symmDiff hT b a e.1, pathEdges_adj hT h0.symm, canon_symm]
      have hiff : e ∈ pathEdges hT a e.1 ↔ e ∈ pathEdges hT b e.1 := by
        rw [h1', Finset.mem_symmDiff, Finset.mem_singleton]; tauto
      have hns : near hT a e = near hT b e := by unfold near; simp [hiff]
      have hsup : near hT b e ∈ (tpath hT b x).support := by
        rw [pathEdges, List.mem_toFinset] at he_bj
        obtain ⟨hs1, hs2⟩ := mem_support_of_mem_walkEdges he_bj
        unfold near; split_ifs <;> assumption
      have hni : canon a b ∉ pathEdges hT b (near hT b e) := by
        intro hm
        obtain ⟨hsp, _⟩ := pathEdges_split_of_mem_support hT hsup
        exact hba_ni (by rw [hsp]; exact Finset.mem_union_left _ hm)
      exact ⟨hns, by rw [canon_symm]; exact pathEdges_step_away hT h0.symm (by rwa [canon_symm])⟩
    simp only [walkEdges, List.mem_cons] at h1 h2
    rcases h1 with rfl | h1q <;> rcases h2 with rfl | h2q
    · exact absurd rfl hne
    · obtain ⟨hns, hpa⟩ := hstep_sub e2 h2q
      left; rw [hns, hpa]; simp
    · obtain ⟨hns, hpa⟩ := hstep_sub e1 h1q
      right; rw [hns, hpa]; simp
    · obtain ⟨hns1, hpa1⟩ := hstep_sub e1 h1q
      obtain ⟨hns2, hpa2⟩ := hstep_sub e2 h2q
      rcases ih hp.of_cons h1q h2q with hl | hr
      · left; rw [hns2, hpa2]; exact Finset.mem_insert_of_mem hl
      · right; rw [hns1, hpa1]; exact Finset.mem_insert_of_mem hr

private lemma peel_one_leaf
    {L : Finset (Fin n)} {E : Finset (Fin n × Fin n)}
    (hE : E = Finset.univ.filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2))
    (w : Fin n × Fin n → Nat) {q : Nat} (hq2 : 2 ≤ q)
    (h : Fin n → Nat) (hh : ∀ j ∈ L, h j ≤ q)
    {i : Fin n} (hiL : i ∈ L) (hhi : h i = q)
    (s : Fin n × Fin n → Nat)
    (hs : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → h a + h b ≤ q + dist hT s a b) :
    ∃ s' : Fin n × Fin n → Nat,
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b →
        (if a = i then q - 1 else h a) + (if b = i then q - 1 else h b) ≤ q + dist hT s' a b) ∧
      cost E w s' + probeOpt hT L E w i ((L.filter (fun j => 0 < h j)).erase i) ≤ cost E w s := by
  classical
  set S := (L.filter (fun j => 0 < h j)).erase i
  let c : Fin n × Fin n → Nat := fun e =>
    if e ∈ E ∧ 1 ≤ s e ∧ dist hT s i (near hT i e) = 0 ∧ (∃ j ∈ S, e ∈ pathEdges hT i j)
    then 1 else 0
  have hc_le_s : ∀ e, c e ≤ s e := by
    intro e; unfold c; split_ifs with hc
    · exact hc.2.1
    · exact Nat.zero_le _
  have hc_sep : ∀ j ∈ S, 1 ≤ dist hT c i j := by
    intro j hj
    have hjL : j ∈ L := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1
    have hjpos : 0 < h j := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hds : 1 ≤ dist hT s i j := by
      have := hs i hiL j hjL hji.symm
      omega
    have hsum_pos : 1 ≤ ((walkEdges (tpath hT i j)).map s).sum := by
      rw [list_sum_map_eq_finset_sum (walkEdges_nodup (tpath_isPath hT i j))]
      exact hds
    obtain ⟨e, hew, hse, hlt, hadj, hd0⟩ :=
      walk_first_pos_edge hT s (tpath hT i j) (tpath_isPath hT i j) hsum_pos
    have he_p : e ∈ pathEdges hT i j := by rw [pathEdges, List.mem_toFinset]; exact hew
    have heE : e ∈ E := by rw [hE]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj⟩
    have hce : c e = 1 := by
      simp only [c, heE, hse, hd0, true_and]
      rw [if_pos ⟨j, hj, he_p⟩]
    unfold dist
    calc 1 = c e := hce.symm
      _ ≤ ∑ f ∈ pathEdges hT i j, c f := Finset.single_le_sum (fun _ _ => Nat.zero_le _) he_p
  have hc_cost_ge : probeOpt hT L E w i S ≤ cost E w c := by
    apply Nat.sInf_le
    refine ⟨c, ?_, rfl⟩
    rw [probeOpt_valid_iff hT hiL]
    intro j _ hjS _
    exact hc_sep j hjS
  have hc_antichain : ∀ x : Fin n, dist hT c i x ≤ 1 := by
    intro x
    unfold dist
    have hcard : ((pathEdges hT i x).filter (fun e => c e = 1)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro e1 he1 e2 he2
      by_contra hne
      have he1p : e1 ∈ pathEdges hT i x := (Finset.mem_filter.mp he1).1
      have he2p : e2 ∈ pathEdges hT i x := (Finset.mem_filter.mp he2).1
      have hc1 : c e1 = 1 := (Finset.mem_filter.mp he1).2
      have hc2 : c e2 = 1 := (Finset.mem_filter.mp he2).2
      have hc1_p : 1 ≤ s e1 ∧ dist hT s i (near hT i e1) = 0 := by
        unfold c at hc1; split_ifs at hc1 with hcond
        exact ⟨hcond.2.1, hcond.2.2.1⟩
      have hc2_p : 1 ≤ s e2 ∧ dist hT s i (near hT i e2) = 0 := by
        unfold c at hc2; split_ifs at hc2 with hcond
        exact ⟨hcond.2.1, hcond.2.2.1⟩
      rw [pathEdges, List.mem_toFinset] at he1p he2p
      rcases walk_edge_order hT (tpath hT i x) (tpath_isPath hT i x) he1p he2p hne with h12 | h21
      · have hle : s e1 ≤ dist hT s i (near hT i e2) :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) h12
        omega
      · have hle : s e2 ≤ dist hT s i (near hT i e1) :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) h21
        omega
    have hsum_eq : ∑ e ∈ pathEdges hT i x, c e =
        ((pathEdges hT i x).filter (fun e => c e = 1)).card := by
      rw [← Finset.sum_filter_add_sum_filter_not (pathEdges hT i x) (fun e => c e = 1)]
      have h0 : ∑ e ∈ (pathEdges hT i x).filter (fun e => ¬ c e = 1), c e = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        have hne1 : c e ≠ 1 := (Finset.mem_filter.mp he).2
        unfold c at hne1 ⊢; split_ifs at hne1 ⊢ <;> omega
      rw [h0, add_zero]
      have h1 : ∑ e ∈ (pathEdges hT i x).filter (fun e => c e = 1), c e =
          ∑ _e ∈ (pathEdges hT i x).filter (fun e => c e = 1), 1 :=
        Finset.sum_congr rfl fun e he => (Finset.mem_filter.mp he).2
      rw [h1, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsum_eq]; exact hcard
  let s' : Fin n × Fin n → Nat := fun e => s e - c e
  refine ⟨s', ?_, ?_⟩
  · intro a ha b hb hab
    rw [dist_sub hT s c hc_le_s]
    by_cases hai : a = i
    · subst hai
      have hbi : b ≠ a := hab.symm
      have h1 := hs a ha b hb hab
      have h2 := hc_antichain b
      simp only [↓reduceIte, hbi]
      omega
    · by_cases hbi : b = i
      · subst hbi
        have h1 := hs a ha b hb hab
        have h2 := hc_antichain a
        rw [dist_symm hT c a b]
        simp only [hai, ↓reduceIte]
        omega
      · simp only [hai, hbi, ↓reduceIte]
        by_cases hc0 : dist hT c a b = 0
        · rw [hc0, Nat.sub_zero]; exact hs a ha b hb hab
        · obtain ⟨u, hu_ia, hu_ib, _, hia_u, hia_d, hib_u, hib_d, hab_u, hab_d⟩ :=
            exists_lca hT i a b
          have hex : ∃ e ∈ pathEdges hT a b, c e = 1 := by
            by_contra hall
            push_neg at hall
            have h0 : dist hT c a b = 0 := by
              unfold dist
              refine Finset.sum_eq_zero fun e he => ?_
              have hne1 := hall e he
              unfold c at hne1 ⊢; split_ifs at hne1 ⊢ <;> omega
            exact hc0 h0
          obtain ⟨e, he_ab, hce1⟩ := hex
          have he_props : e ∈ E ∧ dist hT s i (near hT i e) = 0 := by
            unfold c at hce1; split_ifs at hce1 with hcond
            exact ⟨hcond.1, hcond.2.2.1⟩
          have heE' : e ∈ Finset.univ.filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2) := hE ▸ he_props.1
          have he_prop : e.1 < e.2 ∧ T.Adj e.1 e.2 := (Finset.mem_filter.mp heE').2
          have hsub_iu : pathEdges hT i u ⊆ pathEdges hT i (near hT i e) := by
            have hlem : ∀ x : Fin n, u ∈ (tpath hT i x).support →
                pathEdges hT i x = pathEdges hT i u ∪ pathEdges hT u x →
                Disjoint (pathEdges hT i u) (pathEdges hT u x) →
                e ∈ pathEdges hT u x →
                pathEdges hT i u ⊆ pathEdges hT i (near hT i e) := by
              intro x hu_ix hix_u hix_d he_ux
              intro f hf_iu
              have he_ix : e ∈ pathEdges hT i x := by
                rw [hix_u]; exact Finset.mem_union_right _ he_ux
              have hf_ix : f ∈ pathEdges hT i x := by
                rw [hix_u]; exact Finset.mem_union_left _ hf_iu
              have hfe : f ≠ e := fun heq =>
                Finset.disjoint_left.mp hix_d hf_iu (heq ▸ he_ux)
              have hfp : f ∈ walkEdges (tpath hT i x) := by
                rw [pathEdges, List.mem_toFinset] at hf_ix; exact hf_ix
              have hep : e ∈ walkEdges (tpath hT i x) := by
                rw [pathEdges, List.mem_toFinset] at he_ix; exact he_ix
              rcases walk_edge_order hT (tpath hT i x) (tpath_isPath hT i x) hfp hep hfe with h1 | h2
              · exact h1
              ·
                have hfE : f.1 < f.2 ∧ T.Adj f.1 f.2 :=
                  (Finset.mem_filter.mp (mem_E_of_mem_pathEdges hT hf_iu)).2
                have hsubf := (pathEdges_near_subset hT hfE hf_iu).1
                exact absurd (hsubf h2) (fun hm => Finset.disjoint_left.mp hix_d hm he_ux)
            rw [hab_u, Finset.mem_union] at he_ab
            rcases he_ab with he_ua | he_ub
            · exact hlem a hu_ia hia_u hia_d he_ua
            · exact hlem b hu_ib hib_u hib_d he_ub
          have hdist_iu0 : dist hT s i u = 0 := by
            have hle : dist hT s i u ≤ dist hT s i (near hT i e) :=
              Finset.sum_le_sum_of_subset hsub_iu
            omega
          have hds_ia_add : dist hT s i a = dist hT s i u + dist hT s u a := by
            unfold dist; rw [hia_u, Finset.sum_union hia_d]
          have hds_ib_add : dist hT s i b = dist hT s i u + dist hT s u b := by
            unfold dist; rw [hib_u, Finset.sum_union hib_d]
          have hds_ab_add : dist hT s a b = dist hT s u a + dist hT s u b := by
            unfold dist; rw [hab_u, Finset.sum_union hab_d]
          have hds_ia : dist hT s i a = dist hT s u a := by omega
          have hds_ib : dist hT s i b = dist hT s u b := by omega
          have hds_ab : dist hT s a b = dist hT s i a + dist hT s i b := by omega
          have hdc_ua : dist hT c u a ≤ 1 := by
            have h1 : dist hT c u a ≤ dist hT c i a :=
              Finset.sum_le_sum_of_subset (by rw [hia_u]; exact Finset.subset_union_right)
            have := hc_antichain a; omega
          have hdc_ub : dist hT c u b ≤ 1 := by
            have h1 : dist hT c u b ≤ dist hT c i b :=
              Finset.sum_le_sum_of_subset (by rw [hib_u]; exact Finset.subset_union_right)
            have := hc_antichain b; omega
          have hdc_ab : dist hT c a b ≤ 2 := by
            unfold dist; rw [hab_u, Finset.sum_union hab_d]; change dist hT c u a + dist hT c u b ≤ 2; omega
          have hsa := hs i hiL a ha (fun heq => hai heq.symm)
          have hsb := hs i hiL b hb (fun heq => hbi heq.symm)
          omega
  · have hcs := cost_sub E w s c hc_le_s
    dsimp only [s']
    omega

private lemma peel_high_layer
    {L : Finset (Fin n)} {E : Finset (Fin n × Fin n)}
    (hE : E = Finset.univ.filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2))
    (w : Fin n × Fin n → Nat) {q : Nat} (hq2 : 2 ≤ q)
    (P : Finset (Fin n)) (hPL : P ⊆ L) :
    ∀ (H : Finset (Fin n)), H ⊆ P →
      ∀ (h : Fin n → Nat),
        (∀ j ∈ L, h j ≤ q) →
        (∀ j ∈ H, h j = q) →
        (∀ j ∈ L, 0 < h j ↔ j ∈ P) →
        ∀ s : Fin n × Fin n → Nat,
          (∀ a ∈ L, ∀ b ∈ L, a ≠ b → h a + h b ≤ q + dist hT s a b) →
          ∃ s' : Fin n × Fin n → Nat,
            (∀ a ∈ L, ∀ b ∈ L, a ≠ b →
              (if a ∈ H then q - 1 else h a) + (if b ∈ H then q - 1 else h b) ≤ q + dist hT s' a b) ∧
            cost E w s' + (∑ i ∈ H, probeOpt hT L E w i (P.erase i)) ≤ cost E w s := by
  classical
  intro H
  induction H using Finset.induction_on with
  | empty =>
    intro _ h _ _ _ s hs
    exact ⟨s, by simpa using hs, by simp⟩
  | @insert i H' hiH' ih =>
    intro hHP h hh hHq hPeq s hs
    have hiP : i ∈ P := hHP (Finset.mem_insert_self i H')
    have hiL : i ∈ L := hPL hiP
    have hhi : h i = q := hHq i (Finset.mem_insert_self i H')
    have hP_eq_fil : L.filter (fun j => 0 < h j) = P := by
      ext j; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hjL, hjpos⟩; exact (hPeq j hjL).mp hjpos
      · intro hjP; exact ⟨hPL hjP, (hPeq j (hPL hjP)).mpr hjP⟩
    obtain ⟨s1, hs1, hc1⟩ := peel_one_leaf hT hE w hq2 h hh hiL hhi s hs
    rw [hP_eq_fil] at hc1
    let h1 : Fin n → Nat := fun j => if j = i then q - 1 else h j
    have hh1 : ∀ j ∈ L, h1 j ≤ q := by
      intro j hj; dsimp only [h1]; split_ifs
      · omega
      · exact hh j hj
    have hH'q : ∀ j ∈ H', h1 j = q := by
      intro j hj
      have hji : j ≠ i := fun heq => hiH' (heq ▸ hj)
      simp only [h1, hji, ↓reduceIte]
      exact hHq j (Finset.mem_insert_of_mem hj)
    have hPeq1 : ∀ j ∈ L, 0 < h1 j ↔ j ∈ P := by
      intro j hjL
      dsimp only [h1]
      split_ifs with hji
      · subst hji; exact ⟨fun _ => hiP, fun _ => by omega⟩
      · exact hPeq j hjL
    obtain ⟨s2, hs2, hc2⟩ := ih ((Finset.subset_insert i H').trans hHP) h1 hh1 hH'q hPeq1 s1 hs1
    refine ⟨s2, ?_, ?_⟩
    · intro a ha b hb hab
      have hval := hs2 a ha b hb hab
      have ha_eq : (if a ∈ insert i H' then q - 1 else h a) = (if a ∈ H' then q - 1 else h1 a) := by
        dsimp only [h1]; by_cases h1' : a = i <;> by_cases h2' : a ∈ H' <;> simp [h1', h2']
      have hb_eq : (if b ∈ insert i H' then q - 1 else h b) = (if b ∈ H' then q - 1 else h1 b) := by
        dsimp only [h1]; by_cases h1' : b = i <;> by_cases h2' : b ∈ H' <;> simp [h1', h2']
      rw [ha_eq, hb_eq]; exact hval
    · rw [Finset.sum_insert hiH']
      omega

private lemma theorem_C_lower
    (L : Finset (Fin n)) (E : Finset (Fin n × Fin n))
    (hE : E = Finset.univ.filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2))
    (w : Fin n × Fin n → Nat) :
    ∀ (k : Nat) (q : Nat), q ≤ k →
      ∀ (h : Fin n → Nat), (∀ i ∈ L, h i ≤ q) →
        ∀ s : Fin n × Fin n → Nat,
          (∀ a ∈ L, ∀ b ∈ L, a ≠ b → h a + h b ≤ q + dist hT s a b) →
          (∑ t ∈ Finset.range (q / 2),
            ∑ i ∈ L.filter (fun i => q - t ≤ h i),
              probeOpt hT L E w i ((L.filter (fun i => t < h i)).erase i)) +
          (q % 2) * oddF hT L E w (L.filter (fun i => q / 2 < h i)) ≤
          cost E w s := by
  classical
  intro k
  induction k with
  | zero =>
    intro q hq _ _ _ _
    have hq0 : q = 0 := Nat.eq_zero_of_le_zero hq
    subst hq0; simp
  | succ k ih =>
    intro q hqk h hh s hs
    by_cases hq2 : 2 ≤ q
    ·
      set P0 := L.filter (fun j => 0 < h j)
      set H0 := L.filter (fun j => q ≤ h j)
      have hH0P0 : H0 ⊆ P0 := by
        intro j hj
        have hjL := (Finset.mem_filter.mp hj).1
        have hjq := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨hjL, by omega⟩
      have hH0q : ∀ j ∈ H0, h j = q := by
        intro j hj
        have hjL := (Finset.mem_filter.mp hj).1
        have hjq := (Finset.mem_filter.mp hj).2
        have := hh j hjL; omega
      obtain ⟨s1, hs1, hc1⟩ := peel_high_layer hT hE w hq2 P0 (Finset.filter_subset _ _) H0 hH0P0
        h hh hH0q (fun j hjL => by simp [P0, hjL]) s hs
      let h1 : Fin n → Nat := fun j => if j ∈ H0 then q - 1 else h j
      let h2 : Fin n → Nat := fun j => h1 j - 1
      have hh1_le : ∀ j ∈ L, h1 j ≤ q - 1 := by
        intro j hjL
        dsimp only [h1]
        split_ifs with hjH
        · exact le_rfl
        · have hjlt : ¬ q ≤ h j := fun hge => hjH (Finset.mem_filter.mpr ⟨hjL, hge⟩)
          omega
      have hh2_le : ∀ j ∈ L, h2 j ≤ q - 2 := by
        intro j hjL; have := hh1_le j hjL; dsimp only [h2]; omega
      have hs1_for_h2 : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → h2 a + h2 b ≤ (q - 2) + dist hT s1 a b := by
        intro a ha b hb hab
        have hval := hs1 a ha b hb hab
        have ha1 := hh1_le a ha
        have hb1 := hh1_le b hb
        dsimp only [h2, h1] at hval ha1 hb1 ⊢
        omega
      have hih := ih (q - 2) (by omega) h2 hh2_le s1 hs1_for_h2
      have hq2_div : q / 2 = (q - 2) / 2 + 1 := by omega
      have hq2_mod : q % 2 = (q - 2) % 2 := by omega
      have hodd_eq : (q % 2) * oddF hT L E w (L.filter (fun i => q / 2 < h i)) =
          ((q - 2) % 2) * oddF hT L E w (L.filter (fun i => (q - 2) / 2 < h2 i)) := by
        by_cases hodd : q % 2 = 1
        · have hmid_eq : L.filter (fun i => (q - 2) / 2 < h2 i) = L.filter (fun i => q / 2 < h i) := by
            ext i; simp only [Finset.mem_filter, and_congr_right_iff]
            intro hiL
            have hhi := hh i hiL
            dsimp only [h2, h1]
            split_ifs with hiH
            · have := hH0q i hiH; omega
            · omega
          rw [hq2_mod, hmid_eq]
        · have h0 : q % 2 = 0 := by omega
          have h0' : (q - 2) % 2 = 0 := by omega
          rw [h0, h0']; simp
      have hrange_split :
          (∑ t ∈ Finset.range (q / 2),
            ∑ i ∈ L.filter (fun i => q - t ≤ h i),
              probeOpt hT L E w i ((L.filter (fun i => t < h i)).erase i)) =
          (∑ i ∈ H0, probeOpt hT L E w i (P0.erase i)) +
          (∑ t ∈ Finset.range ((q - 2) / 2),
            ∑ i ∈ L.filter (fun i => (q - 2) - t ≤ h2 i),
              probeOpt hT L E w i ((L.filter (fun i => t < h2 i)).erase i)) := by
        rw [hq2_div, Finset.sum_range_succ', add_comm]
        refine congrArg₂ (· + ·) ?_ ?_
        · simp [H0, P0]
        · refine Finset.sum_congr rfl fun t ht => ?_
          have ht_lt : t < (q - 2) / 2 := Finset.mem_range.mp ht
          have hH_eq : L.filter (fun i => q - (t + 1) ≤ h i) =
              L.filter (fun i => (q - 2) - t ≤ h2 i) := by
            ext i; simp only [Finset.mem_filter, and_congr_right_iff]
            intro hiL
            have hhi := hh i hiL
            dsimp only [h2, h1]
            split_ifs with hiH
            · have := hH0q i hiH; omega
            · omega
          have hP_eq : L.filter (fun i => t + 1 < h i) =
              L.filter (fun i => t < h2 i) := by
            ext i; simp only [Finset.mem_filter, and_congr_right_iff]
            intro hiL
            have hhi := hh i hiL
            dsimp only [h2, h1]
            split_ifs with hiH
            · have := hH0q i hiH; omega
            · omega
          rw [hH_eq, hP_eq]
      rw [hrange_split, hodd_eq]
      calc (∑ i ∈ H0, probeOpt hT L E w i (P0.erase i)) +
            (∑ t ∈ Finset.range ((q - 2) / 2),
              ∑ i ∈ L.filter (fun i => (q - 2) - t ≤ h2 i),
                probeOpt hT L E w i ((L.filter (fun i => t < h2 i)).erase i)) +
            (q - 2) % 2 * oddF hT L E w (L.filter (fun i => (q - 2) / 2 < h2 i))
          = ((∑ t ∈ Finset.range ((q - 2) / 2),
              ∑ i ∈ L.filter (fun i => (q - 2) - t ≤ h2 i),
                probeOpt hT L E w i ((L.filter (fun i => t < h2 i)).erase i)) +
            (q - 2) % 2 * oddF hT L E w (L.filter (fun i => (q - 2) / 2 < h2 i))) +
            (∑ i ∈ H0, probeOpt hT L E w i (P0.erase i)) := by ring
        _ ≤ cost E w s1 + (∑ i ∈ H0, probeOpt hT L E w i (P0.erase i)) := Nat.add_le_add_right hih _
        _ ≤ cost E w s := hc1
    ·
      have hq01 : q = 0 ∨ q = 1 := by omega
      rcases hq01 with rfl | rfl
      · simp
      · simp only [Nat.reduceDiv, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.one_mod, one_mul]
        apply oddF_le_multiway_cost hT hE w _ _ le_rfl (Finset.filter_subset _ _) s
        intro a ha b hb hab
        have haL := (Finset.mem_filter.mp ha).1
        have ha1 := (Finset.mem_filter.mp ha).2
        have hbL := (Finset.mem_filter.mp hb).1
        have hb1 := (Finset.mem_filter.mp hb).2
        have := hs a haL b hbL hab
        omega

include hT in
private theorem main_theorem
    (L : Finset (Fin n)) (hL : L = Finset.univ.filter (fun u => (Finset.univ.filter (fun v => T.Adj u v)).card = 1))
    (hL3 : 3 ≤ L.card)
    (E : Finset (Fin n × Fin n)) (hE : E = Finset.univ.filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2))
    (w : Fin n × Fin n → Nat) (q : Nat) (h : Fin n → Nat) (hh : ∀ i ∈ L, h i ≤ q) :
    let W := ∑ e ∈ E, w e
    let legal := fun (q : Nat) (h : Fin n → Nat) (x : Fin n → Fin n → Nat) =>
      (∀ u v, T.Adj u v → x u v ≤ q ∧ q ≤ x u v + x v u) ∧
      (∀ u v z, T.Adj u v → T.Adj u z → v ≠ z → q ≤ x u v + x u z) ∧
      ∀ i ∈ L, ∀ j, T.Adj i j → x i j = h i
    let fee := fun (x : Fin n → Fin n → Nat) => ∑ e ∈ E, w e * (x e.1 e.2 + x e.2 e.1)
    let price := fun q h => sInf {P : Nat | ∃ x, legal q h x ∧ fee x = P}
    let base := price 1 (fun _ => 0)
    let probe := fun (i : Fin n) (S : Finset (Fin n)) =>
      price 2 (fun j => if j = i then 2 else if j ∈ S then 1 else 0) - 2*base
    let pos := fun (t : Nat) => L.filter (fun i => t < h i)
    let high := fun (t : Nat) => L.filter (fun i => q-t ≤ h i)
    let mid := pos (q/2)
    let oddCost := ∑ i ∈ mid, (mid.filter (fun j => j < i)).sup (fun j => probe i {j})
    let pairs := ∑ t ∈ Finset.range (q/2),
      ∑ i ∈ high t, probe i ((pos t).erase i)
    base = W ∧ price q h = q*base + pairs + (q % 2) * oddCost := by
  dsimp only
  have hbase :
      sInf {P : Nat | ∃ x : Fin n → Fin n → Nat,
        ((∀ u v, T.Adj u v → x u v ≤ 1 ∧ 1 ≤ x u v + x v u) ∧
         (∀ u v z, T.Adj u v → T.Adj u z → v ≠ z → 1 ≤ x u v + x u z) ∧
         (∀ i ∈ L, ∀ j, T.Adj i j → x i j = 0)) ∧
        (∑ e ∈ E, w e * (x e.1 e.2 + x e.2 e.1)) = P} = ∑ e ∈ E, w e := by
    have hA := theorem_A hT L hL hL3 E hE w 1 (fun _ => 0) (fun _ _ => Nat.zero_le 1)
    have hopt0 : sInf {C : Nat | ∃ s : Fin n × Fin n → Nat,
        (∀ i ∈ L, ∀ j ∈ L, i ≠ j → 0 + 0 ≤ 1 + dist hT s i j) ∧
        cost E w s = C} = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply Nat.sInf_le
      exact ⟨fun _ => 0, fun _ _ _ _ _ => Nat.zero_le _, cost_zero E w⟩
    rw [hA, hopt0, one_mul, add_zero]
  have hprobe_eq : ∀ (i : Fin n) (S : Finset (Fin n)),
      sInf {P : Nat | ∃ x : Fin n → Fin n → Nat,
        ((∀ u v, T.Adj u v → x u v ≤ 2 ∧ 2 ≤ x u v + x v u) ∧
         (∀ u v z, T.Adj u v → T.Adj u z → v ≠ z → 2 ≤ x u v + x u z) ∧
         (∀ a ∈ L, ∀ j, T.Adj a j → x a j = if a = i then 2 else if a ∈ S then 1 else 0)) ∧
        (∑ e ∈ E, w e * (x e.1 e.2 + x e.2 e.1)) = P} -
      2 * (∑ e ∈ E, w e) = probeOpt hT L E w i S := by
    intro i S
    have hA := theorem_A hT L hL hL3 E hE w 2
      (fun j => if j = i then 2 else if j ∈ S then 1 else 0)
      (fun _ _ => by split_ifs <;> simp)
    rw [hA]
    exact Nat.add_sub_cancel_left _ _
  have hprice_eq :
      sInf {P : Nat | ∃ x : Fin n → Fin n → Nat,
        ((∀ u v, T.Adj u v → x u v ≤ q ∧ q ≤ x u v + x v u) ∧
         (∀ u v z, T.Adj u v → T.Adj u z → v ≠ z → q ≤ x u v + x u z) ∧
         (∀ i ∈ L, ∀ j, T.Adj i j → x i j = h i)) ∧
        (∑ e ∈ E, w e * (x e.1 e.2 + x e.2 e.1)) = P} =
      q * (∑ e ∈ E, w e) + optVal hT L E w q h :=
    theorem_A hT L hL hL3 E hE w q h hh
  have hopt_eq :
      optVal hT L E w q h =
      (∑ t ∈ Finset.range (q / 2),
        ∑ i ∈ L.filter (fun i => q - t ≤ h i),
          probeOpt hT L E w i ((L.filter (fun i => t < h i)).erase i)) +
      (q % 2) * oddF hT L E w (L.filter (fun i => q / 2 < h i)) := by
    apply le_antisymm
    · exact theorem_B_upper hT L E hE w q h hh
    · apply le_csInf (optVal_nonempty hT L E w q h hh)
      rintro C ⟨s, hs, rfl⟩
      exact theorem_C_lower hT L E hE w q q le_rfl h hh s hs
  refine ⟨hbase, ?_⟩
  rw [hprice_eq, hopt_eq, hbase, ← add_assoc]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
    exact (hprobe_eq i _).symm
  · congr 1
    unfold oddF
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sup_congr rfl fun j _ => ?_
    exact (hprobe_eq i {j}).symm

end TreeCtx

end PEqualNP.Outside.L_lib_2013

theorem PEqualNP.Outside.L_lib_2013 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (T : SimpleGraph (Fin n)) (_tree : T.IsTree),
  let E := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2)
  let degree := fun u : Fin n => (Finset.univ.filter (fun v => T.Adj u v)).card
  let L := Finset.univ.filter (fun u => degree u = 1)
  3 ≤ L.card → ∀ (w : Fin n × Fin n → Nat), (∀ e ∈ E, 0 < w e) →
    let W := ∑ e ∈ E, w e
    let legal := fun (q : Nat) (h : Fin n → Nat) (x : Fin n → Fin n → Nat) =>
      (∀ u v, T.Adj u v → x u v ≤ q ∧ q ≤ x u v + x v u) ∧
      (∀ u v z, T.Adj u v → T.Adj u z → v ≠ z → q ≤ x u v + x u z) ∧
      ∀ i ∈ L, ∀ j, T.Adj i j → x i j = h i
    let fee := fun (x : Fin n → Fin n → Nat) => ∑ e ∈ E, w e * (x e.1 e.2 + x e.2 e.1)
    let price := fun q h => sInf {P : Nat | ∃ x, legal q h x ∧ fee x = P}
    let base := price 1 (fun _ => 0)
    let probe := fun (i : Fin n) (S : Finset (Fin n)) =>
      price 2 (fun j => if j = i then 2 else if j ∈ S then 1 else 0) - 2*base
    ∀ (q : Nat) (h : Fin n → Nat), (∀ i ∈ L, h i ≤ q) →
      let pos := fun (t : Nat) => L.filter (fun i => t < h i)
      let high := fun (t : Nat) => L.filter (fun i => q-t ≤ h i)
      let mid := pos (q/2)
      let oddCost := ∑ i ∈ mid, (mid.filter (fun j => j < i)).sup (fun j => probe i {j})
      let pairs := ∑ t ∈ Finset.range (q/2),
        ∑ i ∈ high t, probe i ((pos t).erase i)
      base = W ∧ price q h = q*base + pairs + (q % 2) * oddCost := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  dsimp only
  intro n T hT hL3 w _ q h hh
  let E0 := @Finset.filter (Fin n × Fin n) (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2)
    (fun e => @instDecidableAnd _ _ (inferInstance) (Classical.propDecidable _)) Finset.univ
  let L0 := @Finset.filter (Fin n)
    (fun u => (@Finset.filter (Fin n) (fun v => T.Adj u v) (fun v => Classical.propDecidable _) Finset.univ).card = 1)
    (fun _ => inferInstance) Finset.univ
  have hE0 : (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2) = E0 := by
    ext e; simp [E0]
  have hL0 : Finset.univ.filter (fun u => (Finset.univ.filter (fun v => T.Adj u v)).card = 1) = L0 := by
    ext u; simp [L0]
  have hmain := @PEqualNP.Outside.L_lib_2013.main_theorem n T (fun u v => Classical.propDecidable (T.Adj u v)) hT
    L0 (by ext u; simp [L0]) (hL0 ▸ hL3) E0 (by ext e; simp [E0]) w q h (hL0 ▸ hh)
  dsimp only at hmain
  rw [hE0, hL0]
  have hprobe_congr : ∀ (i : Fin n) (S : Finset (Fin n)),
      (fun j => if j = i then 2 else if j ∈ S then 1 else 0) =
      (fun j => @ite _ (j = i) inferInstance 2 (@ite _ (j ∈ S) (Classical.propDecidable _) 1 0)) := by
    intro i S; funext j; by_cases h1 : j = i <;> by_cases h2 : j ∈ S <;> simp [h1, h2]
  convert hmain using 2
  · congr 1
    · congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      refine Finset.sum_congr (by ext i; simp) fun i _ => ?_
      have her' : (L0.filter (fun i => t < h i)).erase i =
          @Finset.erase (Fin n) inferInstance (@Finset.filter (Fin n) (fun i => t < h i) (fun _ => inferInstance) L0) i := by
        ext j; simp
      rw [her']
      congr 1; congr 1; ext P
      simp [hprobe_congr]
    · congr 1
      refine Finset.sum_congr (by ext i; simp) fun i _ => ?_
      refine Finset.sup_congr (by ext j; simp) fun j _ => ?_
      congr 1; congr 1; ext P
      simp [hprobe_congr]
