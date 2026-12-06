import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.Zify

namespace PEqualNP.Outside.L_lib_2094_aux

open Classical

private noncomputable def edges {n : Nat} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)

private noncomputable def degree {n : Nat} (G : SimpleGraph (Fin n)) (u : Fin n) : Nat :=
  (Finset.univ.filter (fun v => G.Adj u v)).card

private def valid (k : Nat) {n : Nat} (G : SimpleGraph (Fin n)) (a : Fin k → Fin n) : Prop :=
  3 ≤ n ∧ G.Connected ∧ Function.Injective a ∧ ∀ u, degree G u = 1 ↔ ∃ i, a i = u

private def ok (k : Nat) {size : Nat} (host : SimpleGraph (Fin size)) (portAt : Fin k → Fin size)
    (limit : Fin size × Fin size → Nat) (demand : Nat) (pin : Fin k → Nat) : Prop :=
  ∃ x : Fin size → Fin size → Nat,
    (∀ u v, host.Adj u v → x u v ≤ demand ∧ demand ≤ x u v + x v u ∧
      x u v + x v u ≤ demand + limit (min u v, max u v)) ∧
    (∀ u v z, host.Adj u v → host.Adj u z → v ≠ z → demand ≤ x u v + x u z) ∧
    ∀ i j, host.Adj (portAt i) j → x (portAt i) j = pin i

-- =========================================================================
-- PART 1: Subdivided K_k host graph G on Fin (k * k)
-- =========================================================================

-- Map pair (t, r) : Fin k x Fin k to Fin (k * k) via t * k + r
private def enc (k : Nat) (t r : Fin k) : Fin (k * k) :=
  ⟨t.val * k + r.val, by
    have h1 : t.val + 1 ≤ k := t.isLt
    have h2 : r.val < k := r.isLt
    nlinarith⟩

private def decT {k : Nat} (hk : 0 < k) (u : Fin (k * k)) : Fin k :=
  ⟨u.val / k, (Nat.div_lt_iff_lt_mul hk).2 u.isLt⟩

private def decR {k : Nat} (hk : 0 < k) (u : Fin (k * k)) : Fin k :=
  ⟨u.val % k, Nat.mod_lt _ hk⟩

private lemma decT_enc {k : Nat} (hk : 0 < k) (t r : Fin k) : decT hk (enc k t r) = t := by
  apply Fin.ext; dsimp only [decT, enc]
  rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt r.isLt, Nat.add_zero]

private lemma decR_enc {k : Nat} (hk : 0 < k) (t r : Fin k) : decR hk (enc k t r) = r := by
  apply Fin.ext; dsimp only [decR, enc]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]

private lemma enc_dec {k : Nat} (hk : 0 < k) (u : Fin (k * k)) : enc k (decT hk u) (decR hk u) = u := by
  apply Fin.ext; dsimp only [enc, decT, decR]
  have := Nat.div_add_mod u.val k
  linarith

-- Bijection from {s : Fin k | s ≠ t} to {1, ..., k - 1}
private def idxOf {k : Nat} (t s : Fin k) : Nat :=
  if s.val < t.val then s.val + 1 else s.val

private lemma idxOf_pos {k : Nat} {t s : Fin k} (h : t ≠ s) : 1 ≤ idxOf t s ∧ idxOf t s < k := by
  dsimp only [idxOf]
  have hne : t.val ≠ s.val := fun heq => h (Fin.ext heq)
  split_ifs <;> omega

private lemma idxOf_inj {k : Nat} {t s1 s2 : Fin k} (h1 : t ≠ s1) (h2 : t ≠ s2)
    (heq : idxOf t s1 = idxOf t s2) : s1 = s2 := by
  dsimp only [idxOf] at heq
  have hne1 : t.val ≠ s1.val := fun e => h1 (Fin.ext e)
  have hne2 : t.val ≠ s2.val := fun e => h2 (Fin.ext e)
  apply Fin.ext
  split_ifs at heq <;> omega

-- Inverse of idxOf: for 1 ≤ r < k, returns the unique s ≠ t with idxOf t s = r
private def partnerOf {k : Nat} (t : Fin k) (r : Nat) (hr : 1 ≤ r) (hrk : r < k) : Fin k :=
  if h : r ≤ t.val then ⟨r - 1, by omega⟩ else ⟨r, hrk⟩

private lemma partnerOf_ne {k : Nat} (t : Fin k) (r : Nat) (hr : 1 ≤ r) (hrk : r < k) :
    t ≠ partnerOf t r hr hrk := by
  intro heq
  have hv := congrArg Fin.val heq
  by_cases h : r ≤ t.val
  · simp only [partnerOf, h, ↓reduceDIte] at hv; omega
  · simp only [partnerOf, h, ↓reduceDIte] at hv; omega

private lemma idxOf_partnerOf {k : Nat} (t : Fin k) (r : Nat) (hr : 1 ≤ r) (hrk : r < k) :
    idxOf t (partnerOf t r hr hrk) = r := by
  by_cases h : r ≤ t.val
  · simp only [idxOf, partnerOf, h, ↓reduceDIte]; split_ifs <;> omega
  · simp only [idxOf, partnerOf, h, ↓reduceDIte]; split_ifs <;> omega

private lemma partnerOf_idxOf {k : Nat} {t s : Fin k} (h : t ≠ s) :
    partnerOf t (idxOf t s) (idxOf_pos h).1 (idxOf_pos h).2 = s := by
  apply idxOf_inj (partnerOf_ne t _ _ _) h
  exact idxOf_partnerOf t _ _ _

-- Adjacency on Fin (k * k) for our degree-3 subdivided K_k:
-- Spine edges: (t, r) -- (t, r + 1)
-- Bridge edges: (t, idxOf t s) -- (s, idxOf s t) for t ≠ s
private def hostAdj {k : Nat} (hk : 0 < k) (u v : Fin (k * k)) : Prop :=
  let tu := decT hk u; let ru := decR hk u
  let tv := decT hk v; let rv := decR hk v
  (tu = tv ∧ (ru.val + 1 = rv.val ∨ rv.val + 1 = ru.val)) ∨
  (tu ≠ tv ∧ ru.val = idxOf tu tv ∧ rv.val = idxOf tv tu)

private def hostG {k : Nat} (hk : 0 < k) : SimpleGraph (Fin (k * k)) where
  Adj := hostAdj hk
  symm := ⟨fun _ _ h => by
    rcases h with ⟨ht, hr⟩ | ⟨ht, h1, h2⟩
    · exact Or.inl ⟨ht.symm, hr.symm⟩
    · exact Or.inr ⟨ht.symm, h2, h1⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨_, hr⟩ | ⟨ht, _, _⟩
    · omega
    · exact ht rfl⟩

private def hostA {k : Nat} (hk : 0 < k) : Fin k → Fin (k * k) :=
  fun t => enc k t ⟨0, hk⟩

-- Pair type {p : Fin k x Fin k | p.1 < p.2}
private abbrev Pair (k : Nat) := {p : Fin k × Fin k // p.1 < p.2}

private lemma card_pair (k : Nat) : Fintype.card (Pair k) = Nat.choose k 2 := by
  have heq : Fintype.card (Pair k) = ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2)).card := by
    rw [Fintype.card_subtype]
  rw [heq]
  -- Biject with Finset.powersetCard 2 (Finset.univ : Finset (Fin k))
  let S := (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2)
  let T := (Finset.univ : Finset (Fin k)).powersetCard 2
  have hbij : S.card = T.card := by
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin k))) ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [T, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact Finset.card_pair (ne_of_lt hp)
    · intro p1 hp1 p2 hp2 hset
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      have h1 : p1.1 ∈ ({p2.1, p2.2} : Finset (Fin k)) := by rw [← hset]; simp
      have h2 : p1.2 ∈ ({p2.1, p2.2} : Finset (Fin k)) := by rw [← hset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · exfalso; exact ne_of_lt hp1 (h1a.trans h2a.symm)
      · exact Prod.ext h1a h2b
      · exfalso; exact lt_asymm hp1 (by rw [h1b, h2a]; exact hp2)
      · exfalso; exact ne_of_lt hp1 (h1b.trans h2b.symm)
    · intro s hs
      simp only [T, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine ⟨(a, b), ?_, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hlt
      · refine ⟨(b, a), ?_, Finset.pair_comm b a⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hgt
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

-- Weight function b_w on Fin (k * k) x Fin (k * k) from w : Pair k -> Fin (M - 1)
private def hostB {k : Nat} (hk : 0 < k) (M : Nat) (w : Pair k → Fin (M - 1)) :
    Fin (k * k) × Fin (k * k) → Nat :=
  fun e =>
    let tu := decT hk e.1; let tv := decT hk e.2
    if h : tu < tv then M + 1 + (w ⟨(tu, tv), h⟩).val
    else if h2 : tv < tu then M + 1 + (w ⟨(tv, tu), h2⟩).val
    else 0

private lemma hostB_le {k : Nat} (hk : 0 < k) {M : Nat} (hM : 1 ≤ M) (w : Pair k → Fin (M - 1))
    (e : Fin (k * k) × Fin (k * k)) : hostB hk M w e ≤ 2 * M := by
  dsimp only [hostB]
  split_ifs with h1 h2
  · have := (w ⟨(decT hk e.1, decT hk e.2), h1⟩).isLt; omega
  · have := (w ⟨(decT hk e.2, decT hk e.1), h2⟩).isLt; omega
  · omega

-- Spine and bridge adjacency characterizations on enc k t r:
private lemma hostG_adj_enc {k : Nat} (hk : 0 < k) (t1 r1 t2 r2 : Fin k) :
    (hostG hk).Adj (enc k t1 r1) (enc k t2 r2) ↔
    (t1 = t2 ∧ (r1.val + 1 = r2.val ∨ r2.val + 1 = r1.val)) ∨
    (t1 ≠ t2 ∧ r1.val = idxOf t1 t2 ∧ r2.val = idxOf t2 t1) := by
  change hostAdj hk (enc k t1 r1) (enc k t2 r2) ↔ _
  dsimp only [hostAdj]
  rw [decT_enc, decR_enc, decT_enc, decR_enc]

-- Valid + degree <= 3 for hostG!
private lemma hostG_valid_and_deg {k : Nat} (hk4 : 4 ≤ k) :
    let hk : 0 < k := by omega
    valid k (hostG hk) (hostA hk) ∧ ∀ v, degree (hostG hk) v ≤ 3 := by
  intro hk
  have hdeg_enc : ∀ t r : Fin k,
      (r.val = 0 → degree (hostG hk) (enc k t r) = 1) ∧
      (1 ≤ r.val → r.val + 1 < k → degree (hostG hk) (enc k t r) = 3) ∧
      (r.val + 1 = k → degree (hostG hk) (enc k t r) = 2) := by
    intro t r
    refine ⟨?_, ?_, ?_⟩
    · intro hr0
      have hset : Finset.univ.filter (fun v => (hostG hk).Adj (enc k t r) v) =
          {enc k t ⟨1, by omega⟩} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [← enc_dec hk v, hostG_adj_enc]
        constructor
        · rintro (⟨ht, hr⟩ | ⟨hne, h1, _⟩)
          · rw [← ht]; apply congrArg (enc k t); apply Fin.ext; dsimp; omega
          · exfalso; have := (idxOf_pos hne).1; omega
        · intro heq
          have ht : t = decT hk v := by have := congrArg (decT hk) heq; rw [decT_enc, decT_enc] at this; exact this.symm
          have hr : (⟨1, by omega⟩ : Fin k) = decR hk v := by have := congrArg (decR hk) heq; rw [decR_enc, decR_enc] at this; exact this.symm
          left; refine ⟨ht, Or.inl ?_⟩; rw [← hr]; dsimp; omega
      dsimp only [degree]; rw [hset, Finset.card_singleton]
    · intro hr1 hr2
      let s := partnerOf t r.val hr1 r.isLt
      have hne : t ≠ s := partnerOf_ne t r.val hr1 r.isLt
      let v1 := enc k t ⟨r.val - 1, by omega⟩
      let v2 := enc k t ⟨r.val + 1, hr2⟩
      let v3 := enc k s ⟨idxOf s t, (idxOf_pos hne.symm).2⟩
      have hset : Finset.univ.filter (fun v => (hostG hk).Adj (enc k t r) v) = {v1, v2, v3} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        rw [← enc_dec hk v, hostG_adj_enc]
        constructor
        · rintro (⟨ht, hr⟩ | ⟨htne, h1, h2⟩)
          · rcases hr with hr | hr
            · right; left; rw [← ht]; apply congrArg (enc k t); apply Fin.ext; dsimp; omega
            · left; rw [← ht]; apply congrArg (enc k t); apply Fin.ext; dsimp; omega
          · right; right
            have hs : decT hk v = s := by
              apply idxOf_inj htne hne
              rw [idxOf_partnerOf]; exact h1.symm
            rw [hs]; apply congrArg (enc k s); apply Fin.ext; dsimp; rw [← hs]; exact h2
        · rintro (heq | heq | heq)
          · have ht : decT hk v = t := by have := congrArg (decT hk) heq; rw [decT_enc, decT_enc] at this; exact this
            have hr : decR hk v = ⟨r.val - 1, by omega⟩ := by have := congrArg (decR hk) heq; rw [decR_enc, decR_enc] at this; exact this
            left; refine ⟨ht.symm, Or.inr ?_⟩; rw [hr]; dsimp; omega
          · have ht : decT hk v = t := by have := congrArg (decT hk) heq; rw [decT_enc, decT_enc] at this; exact this
            have hr : decR hk v = ⟨r.val + 1, hr2⟩ := by have := congrArg (decR hk) heq; rw [decR_enc, decR_enc] at this; exact this
            left; refine ⟨ht.symm, Or.inl ?_⟩; rw [hr]
          · have ht : decT hk v = s := by have := congrArg (decT hk) heq; rw [decT_enc, decT_enc] at this; exact this
            have hr : decR hk v = ⟨idxOf s t, (idxOf_pos hne.symm).2⟩ := by have := congrArg (decR hk) heq; rw [decR_enc, decR_enc] at this; exact this
            right; rw [ht, hr]; exact ⟨hne, (idxOf_partnerOf t r.val hr1 r.isLt).symm, rfl⟩
      have h12 : v1 ≠ v2 := by intro h; have := congrArg (fun z => (decR hk z).val) h; dsimp [v1, v2] at this; rw [decR_enc, decR_enc] at this; dsimp at this; omega
      have h13 : v1 ≠ v3 := by intro h; have := congrArg (decT hk) h; dsimp [v1, v3] at this; rw [decT_enc, decT_enc] at this; exact hne this
      have h23 : v2 ≠ v3 := by intro h; have := congrArg (decT hk) h; dsimp [v2, v3] at this; rw [decT_enc, decT_enc] at this; exact hne this
      dsimp only [degree]; rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h23]
      · simp [h12, h13]
    · intro hrk
      have hr1 : 1 ≤ r.val := by omega
      let s := partnerOf t r.val hr1 r.isLt
      have hne : t ≠ s := partnerOf_ne t r.val hr1 r.isLt
      let v1 := enc k t ⟨r.val - 1, by omega⟩
      let v3 := enc k s ⟨idxOf s t, (idxOf_pos hne.symm).2⟩
      have hset : Finset.univ.filter (fun v => (hostG hk).Adj (enc k t r) v) = {v1, v3} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        rw [← enc_dec hk v, hostG_adj_enc]
        constructor
        · rintro (⟨ht, hr⟩ | ⟨htne, h1, h2⟩)
          · rcases hr with hr | hr
            · exfalso; omega
            · left; rw [← ht]; apply congrArg (enc k t); apply Fin.ext; dsimp; omega
          · right
            have hs : decT hk v = s := by
              apply idxOf_inj htne hne
              rw [idxOf_partnerOf]; exact h1.symm
            rw [hs]; apply congrArg (enc k s); apply Fin.ext; dsimp; rw [← hs]; exact h2
        · rintro (heq | heq)
          · have ht : decT hk v = t := by have := congrArg (decT hk) heq; rw [decT_enc, decT_enc] at this; exact this
            have hr : decR hk v = ⟨r.val - 1, by omega⟩ := by have := congrArg (decR hk) heq; rw [decR_enc, decR_enc] at this; exact this
            left; refine ⟨ht.symm, Or.inr ?_⟩; rw [hr]; dsimp; omega
          · have ht : decT hk v = s := by have := congrArg (decT hk) heq; rw [decT_enc, decT_enc] at this; exact this
            have hr : decR hk v = ⟨idxOf s t, (idxOf_pos hne.symm).2⟩ := by have := congrArg (decR hk) heq; rw [decR_enc, decR_enc] at this; exact this
            right; rw [ht, hr]; exact ⟨hne, (idxOf_partnerOf t r.val hr1 r.isLt).symm, rfl⟩
      have h13 : v1 ≠ v3 := by intro h; have := congrArg (decT hk) h; dsimp [v1, v3] at this; rw [decT_enc, decT_enc] at this; exact hne this
      dsimp only [degree]; rw [hset, Finset.card_pair h13]
  -- Reachability along spine from (t, 0) to (t, r)
  have hspine : ∀ (t : Fin k) (r : Nat) (hr : r < k), (hostG hk).Reachable (enc k t ⟨0, hk⟩) (enc k t ⟨r, hr⟩) := by
    intro t r
    induction r with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ r ih =>
      intro hr
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      rw [hostG_adj_enc]; exact Or.inl ⟨rfl, Or.inl rfl⟩
  have hconn : (hostG hk).Connected := by
    haveI : Nonempty (Fin (k * k)) := ⟨⟨0, by nlinarith⟩⟩
    refine ⟨fun u v => ?_⟩
    rw [← enc_dec hk u, ← enc_dec hk v]
    let t1 := decT hk u; let r1 := decR hk u
    let t2 := decT hk v; let r2 := decR hk v
    have hu : (hostG hk).Reachable (enc k t1 r1) (enc k t1 ⟨0, hk⟩) := (hspine t1 r1.val r1.isLt).symm
    have hv : (hostG hk).Reachable (enc k t2 ⟨0, hk⟩) (enc k t2 r2) := hspine t2 r2.val r2.isLt
    by_cases ht : t1 = t2
    · have h0 : enc k t1 ⟨0, hk⟩ = enc k t2 ⟨0, hk⟩ := congrArg (fun t => enc k t ⟨0, hk⟩) ht
      exact hu.trans (h0 ▸ hv)
    · have hne : t1 ≠ t2 := ht
      have h1 := hspine t1 (idxOf t1 t2) (idxOf_pos hne).2
      have h2 := hspine t2 (idxOf t2 t1) (idxOf_pos hne.symm).2
      have hb : (hostG hk).Adj (enc k t1 ⟨idxOf t1 t2, (idxOf_pos hne).2⟩) (enc k t2 ⟨idxOf t2 t1, (idxOf_pos hne.symm).2⟩) := by
        rw [hostG_adj_enc]; exact Or.inr ⟨hne, rfl, rfl⟩
      exact hu.trans (h1.trans (hb.reachable.trans (h2.symm.trans hv)))
  refine ⟨⟨by nlinarith, hconn, ?_, ?_⟩, ?_⟩
  · intro i j hij
    have := congrArg (decT hk) hij
    dsimp only [hostA] at this; rw [decT_enc, decT_enc] at this; exact this
  · intro u
    rw [← enc_dec hk u]
    have hd := hdeg_enc (decT hk u) (decR hk u)
    constructor
    · intro h1
      have hr0 : (decR hk u).val = 0 := by
        by_contra hne
        by_cases hlt : (decR hk u).val + 1 < k
        · have := hd.2.1 (by omega) hlt; omega
        · have := hd.2.2 (by omega); omega
      refine ⟨decT hk u, ?_⟩
      dsimp only [hostA]; apply congrArg (enc k (decT hk u)); apply Fin.ext; dsimp; omega
    · rintro ⟨i, hi⟩
      have hr0 : (decR hk u).val = 0 := by
        have := congrArg (decR hk) hi; dsimp only [hostA] at this; rw [decR_enc, decR_enc] at this; rw [← this]
      exact hd.1 hr0
  · intro v
    rw [← enc_dec hk v]
    have hd := hdeg_enc (decT hk v) (decR hk v)
    by_cases hr0 : (decR hk v).val = 0
    · rw [hd.1 hr0]; omega
    · by_cases hlt : (decR hk v).val + 1 < k
      · rw [hd.2.1 (by omega) hlt]
      · rw [hd.2.2 (by omega)]; omega

-- Exact ok characterization on (hostG, hostA, hostB)!
private lemma hostG_ok_iff {k : Nat} (hk4 : 4 ≤ k) (hk : 0 < k) (M : Nat) (hM : 1 ≤ M)
    (w : Pair k → Fin (M - 1)) {q : Nat} (hq1 : M < q) (hq2 : q ≤ 2 * M)
    {i j : Fin k} (hij : i < j) :
    ok k (hostG hk) (hostA hk) (hostB hk M w) q (fun t : Fin k => if t = i ∨ t = j then q else 0) ↔
    q ≤ M + 1 + (w ⟨(i, j), hij⟩).val := by
  let h : Fin k → Nat := fun t => if t = i ∨ t = j then q else 0
  change ok k (hostG hk) (hostA hk) (hostB hk M w) q h ↔ _
  have hne : i ≠ j := ne_of_lt hij
  constructor
  · -- Forward: walk from (i, 0) along T_i to (i, idxOf i j), bridge to (j, idxOf j i), down T_j to (j, 0)!
    rintro ⟨x, hedge, hvtx, hpin⟩
    have hspine_prop : ∀ (t : Fin k), h t = q → ∀ (r : Nat) (hr : r < k),
        1 ≤ r → x (enc k t ⟨r, hr⟩) (enc k t ⟨r - 1, by omega⟩) = 0 := by
      intro t ht r
      induction r with
      | zero => intro _ h1; omega
      | succ r ih =>
        intro hr _
        have hadj : (hostG hk).Adj (enc k t ⟨r, by omega⟩) (enc k t ⟨r + 1, hr⟩) := by
          rw [hostG_adj_enc]; exact Or.inl ⟨rfl, Or.inl rfl⟩
        have hb0 : hostB hk M w (min (enc k t ⟨r, by omega⟩) (enc k t ⟨r + 1, hr⟩),
                                 max (enc k t ⟨r, by omega⟩) (enc k t ⟨r + 1, hr⟩)) = 0 := by
          dsimp only [hostB]
          have hm1 : decT hk (min (enc k t ⟨r, by omega⟩) (enc k t ⟨r + 1, hr⟩)) = t := by
            rcases le_total (enc k t ⟨r, by omega⟩) (enc k t ⟨r + 1, hr⟩) with hle | hle
            · rw [min_eq_left hle, decT_enc]
            · rw [min_eq_right hle, decT_enc]
          have hm2 : decT hk (max (enc k t ⟨r, by omega⟩) (enc k t ⟨r + 1, hr⟩)) = t := by
            rcases le_total (enc k t ⟨r, by omega⟩) (enc k t ⟨r + 1, hr⟩) with hle | hle
            · rw [max_eq_right hle, decT_enc]
            · rw [max_eq_left hle, decT_enc]
          rw [hm1, hm2]; simp
        have he := hedge _ _ hadj
        rw [hb0] at he
        have hx_up : x (enc k t ⟨r, by omega⟩) (enc k t ⟨r + 1, hr⟩) = q := by
          rcases Nat.eq_zero_or_pos r with rfl | hrpos
          · have hp := hpin t (enc k t ⟨1, hr⟩) hadj
            dsimp only [hostA] at hp
            change x (enc k t ⟨0, hk⟩) (enc k t ⟨1, hr⟩) = q
            rw [hp, ht]
          · have hprev := ih (by omega) hrpos
            have hadj_p : (hostG hk).Adj (enc k t ⟨r, by omega⟩) (enc k t ⟨r - 1, by omega⟩) := by
              rw [hostG_adj_enc]; exact Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩
            have hne_nb : enc k t ⟨r - 1, by omega⟩ ≠ enc k t ⟨r + 1, hr⟩ := by
              intro e; have := congrArg (fun z => (decR hk z).val) e
              rw [decR_enc, decR_enc] at this; dsimp at this; omega
            have hv := hvtx _ _ _ hadj_p hadj hne_nb
            omega
        have : r + 1 - 1 = r := by omega
        simp only [Nat.add_sub_cancel] at he ⊢
        omega
    have hi_q : h i = q := by dsimp [h]; simp
    have hj_q : h j = q := by dsimp [h]; simp
    let ui := enc k i ⟨idxOf i j, (idxOf_pos hne).2⟩
    let uj := enc k j ⟨idxOf j i, (idxOf_pos hne.symm).2⟩
    have hpi : x ui (enc k i ⟨idxOf i j - 1, by have := (idxOf_pos hne).2; omega⟩) = 0 :=
      hspine_prop i hi_q (idxOf i j) (idxOf_pos hne).2 (idxOf_pos hne).1
    have hpj : x uj (enc k j ⟨idxOf j i - 1, by have := (idxOf_pos hne.symm).2; omega⟩) = 0 :=
      hspine_prop j hj_q (idxOf j i) (idxOf_pos hne.symm).2 (idxOf_pos hne.symm).1
    have hadj_br : (hostG hk).Adj ui uj := by
      rw [hostG_adj_enc]; exact Or.inr ⟨hne, rfl, rfl⟩
    have hadj_pi : (hostG hk).Adj ui (enc k i ⟨idxOf i j - 1, by have := (idxOf_pos hne).2; omega⟩) := by
      rw [hostG_adj_enc]; exact Or.inl ⟨rfl, Or.inr (by dsimp; have := (idxOf_pos hne).1; omega)⟩
    have hadj_pj : (hostG hk).Adj uj (enc k j ⟨idxOf j i - 1, by have := (idxOf_pos hne.symm).2; omega⟩) := by
      rw [hostG_adj_enc]; exact Or.inl ⟨rfl, Or.inr (by dsimp; have := (idxOf_pos hne.symm).1; omega)⟩
    have hne_i : enc k i ⟨idxOf i j - 1, by have := (idxOf_pos hne).2; omega⟩ ≠ uj := by
      intro e; have := congrArg (decT hk) e; dsimp [uj] at this; rw [decT_enc, decT_enc] at this; exact hne this
    have hne_j : enc k j ⟨idxOf j i - 1, by have := (idxOf_pos hne.symm).2; omega⟩ ≠ ui := by
      intro e; have := congrArg (decT hk) e; dsimp [ui] at this; rw [decT_enc, decT_enc] at this; exact hne.symm this
    have hxi : q ≤ x ui uj := by have := hvtx _ _ _ hadj_pi hadj_br hne_i; omega
    have hxj : q ≤ x uj ui := by have := hvtx _ _ _ hadj_pj hadj_br.symm hne_j; omega
    have hbr := (hedge ui uj hadj_br).2.2
    have hlt_u : ui < uj := by
      change i.val * k + idxOf i j < j.val * k + idxOf j i
      have h1 : i.val + 1 ≤ j.val := hij
      have h2 : idxOf i j < k := (idxOf_pos hne).2
      nlinarith
    rw [min_eq_left (le_of_lt hlt_u), max_eq_right (le_of_lt hlt_u)] at hbr
    have hbw : hostB hk M w (ui, uj) = M + 1 + (w ⟨(i, j), hij⟩).val := by
      dsimp only [hostB, ui, uj]; rw [decT_enc, decT_enc, dif_pos hij]
    rw [hbw] at hbr
    omega
  · -- Backward: explicit closed-form witness x on Fin (k * k)!
    intro hqw
    let hlo := q / 2
    let hhi := q - q / 2
    let x : Fin (k * k) → Fin (k * k) → Nat := fun u v =>
      let tu := decT hk u; let ru := decR hk u
      let tv := decT hk v; let rv := decR hk v
      if tu = tv then
        if tu = i ∨ tu = j then (if ru.val < rv.val then q else 0)
        else if ru.val = 0 then 0
        else if rv.val = 0 then q
        else if ru.val < rv.val then hlo else hhi
      else
        if tu = i ∨ tu = j then q else hhi
    refine ⟨x, ?_, ?_, ?_⟩
    · -- Edge constraints
      intro u v hadj
      change hostAdj hk u v at hadj
      dsimp only [hostAdj] at hadj
      rcases hadj with ⟨ht, hr⟩ | ⟨htne, _, _⟩
      · -- Spine edge
        dsimp only [x]
        rw [if_pos ht, if_pos ht.symm]
        by_cases hij_t : decT hk u = i ∨ decT hk u = j
        · have hij_v : decT hk v = i ∨ decT hk v = j := by rw [← ht]; exact hij_t
          rw [if_pos hij_t, if_pos hij_v]
          rcases hr with hr | hr
          · rw [if_pos (by omega : (decR hk u).val < (decR hk v).val),
                if_neg (by omega : ¬ (decR hk v).val < (decR hk u).val)]
            omega
          · rw [if_neg (by omega : ¬ (decR hk u).val < (decR hk v).val),
                if_pos (by omega : (decR hk v).val < (decR hk u).val)]
            omega
        · have hij_v : ¬ (decT hk v = i ∨ decT hk v = j) := by rw [← ht]; exact hij_t
          rw [if_neg hij_t, if_neg hij_v]
          rcases hr with hr | hr
          · by_cases hru0 : (decR hk u).val = 0
            · rw [if_pos hru0, if_neg (by omega : (decR hk v).val ≠ 0), if_pos hru0]; omega
            · rw [if_neg hru0, if_neg (by omega : (decR hk v).val ≠ 0),
                  if_pos (by omega : (decR hk u).val < (decR hk v).val),
                  if_neg (by omega : (decR hk v).val ≠ 0), if_neg hru0,
                  if_neg (by omega : ¬ (decR hk v).val < (decR hk u).val)]
              dsimp only [hlo, hhi]; omega
          · by_cases hrv0 : (decR hk v).val = 0
            · rw [if_neg (by omega : (decR hk u).val ≠ 0), if_pos hrv0, if_pos hrv0]; omega
            · rw [if_neg (by omega : (decR hk u).val ≠ 0), if_neg hrv0,
                  if_neg (by omega : ¬ (decR hk u).val < (decR hk v).val),
                  if_neg hrv0, if_neg (by omega : (decR hk u).val ≠ 0),
                  if_pos (by omega : (decR hk v).val < (decR hk u).val)]
              dsimp only [hlo, hhi]; omega
      · -- Bridge edge
        dsimp only [x]
        rw [if_neg htne, if_neg htne.symm]
        have hbw : ∀ (e : Fin (k * k) × Fin (k * k)),
            (decT hk e.1 = decT hk u ∧ decT hk e.2 = decT hk v) ∨
            (decT hk e.1 = decT hk v ∧ decT hk e.2 = decT hk u) →
            ((decT hk u = i ∧ decT hk v = j) ∨ (decT hk u = j ∧ decT hk v = i) →
              hostB hk M w e = M + 1 + (w ⟨(i, j), hij⟩).val) ∧
            M + 1 ≤ hostB hk M w e := by
          intro e he
          constructor
          · intro hpair
            dsimp only [hostB]
            rcases he with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [e1, e2, h1, h2, dif_pos hij]
            · rw [e1, e2, h1, h2, dif_neg (not_lt.mpr (le_of_lt hij)), dif_pos hij]
            · rw [e1, e2, h2, h1, dif_neg (not_lt.mpr (le_of_lt hij)), dif_pos hij]
            · rw [e1, e2, h2, h1, dif_pos hij]
          · dsimp only [hostB]
            have hne_e : decT hk e.1 ≠ decT hk e.2 := by rcases he with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> [exact htne; exact htne.symm]
            rcases lt_or_gt_of_ne hne_e with hlt | hgt
            · rw [dif_pos hlt]; omega
            · rw [dif_neg (not_lt.mpr (le_of_lt hgt)), dif_pos hgt]; omega
        have he_mm : (decT hk (min u v) = decT hk u ∧ decT hk (max u v) = decT hk v) ∨
                     (decT hk (min u v) = decT hk v ∧ decT hk (max u v) = decT hk u) := by
          rcases le_total u v with hle | hle
          · left; rw [min_eq_left hle, max_eq_right hle]; exact ⟨rfl, rfl⟩
          · right; rw [min_eq_right hle, max_eq_left hle]; exact ⟨rfl, rfl⟩
        have ⟨hbw_ij, hbw_ge⟩ := hbw (min u v, max u v) he_mm
        by_cases hu_ij : decT hk u = i ∨ decT hk u = j <;> by_cases hv_ij : decT hk v = i ∨ decT hk v = j
        · rw [if_pos hu_ij, if_pos hv_ij]
          have hpair : (decT hk u = i ∧ decT hk v = j) ∨ (decT hk u = j ∧ decT hk v = i) := by
            rcases hu_ij with h1 | h1 <;> rcases hv_ij with h2 | h2
            · exact absurd (h1.trans h2.symm) htne
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h2⟩
            · exact absurd (h1.trans h2.symm) htne
          rw [hbw_ij hpair]; omega
        · rw [if_pos hu_ij, if_neg hv_ij]; dsimp only [hhi]; omega
        · rw [if_neg hu_ij, if_pos hv_ij]; dsimp only [hhi]; omega
        · rw [if_neg hu_ij, if_neg hv_ij]; dsimp only [hhi]; omega
    · -- Vertex constraints: for any distinct neighbors v ≠ z of u, q ≤ x u v + x u z!
      intro u v z huv huz hvz
      change hostAdj hk u v at huv; change hostAdj hk u z at huz
      dsimp only [hostAdj] at huv huz
      dsimp only [x]
      -- At u, there is AT MOST ONE neighbor with x u _ < hhi (and if tu ∈ {i,j}, at most ONE with x u _ = 0, namely ru - 1!)
      by_cases hu_ij : decT hk u = i ∨ decT hk u = j
      · rcases huv with ⟨htv, hrv⟩ | ⟨htv, _, _⟩ <;> rcases huz with ⟨htz, hrz⟩ | ⟨htz, _, _⟩
        · rw [if_pos htv, if_pos hu_ij, if_pos htz, if_pos hu_ij]
          have hr_ne : (decR hk v).val ≠ (decR hk z).val := by
            intro heq; apply hvz
            rw [← enc_dec hk v, ← enc_dec hk z, ← htv, ← htz]
            apply congrArg (enc k (decT hk u)); exact Fin.ext heq
          split_ifs <;> omega
        · rw [if_pos htv, if_pos hu_ij, if_neg htz, if_pos hu_ij]; omega
        · rw [if_neg htv, if_pos hu_ij, if_pos htz, if_pos hu_ij]; omega
        · rw [if_neg htv, if_neg htz, if_pos hu_ij]; omega
      · -- u not in {i, j}: note deg u >= 2 so (decR hk u).val ≠ 0!
        have hru0 : (decR hk u).val ≠ 0 := by
          intro h0
          rcases huv with ⟨htv, hrv⟩ | ⟨htv, hr1, _⟩
          · rcases huz with ⟨htz, hrz⟩ | ⟨htz, hr2, _⟩
            · apply hvz; rw [← enc_dec hk v, ← enc_dec hk z, ← htv, ← htz]
              apply congrArg (enc k (decT hk u)); apply Fin.ext; omega
            · have := (idxOf_pos htz).1; omega
          · have := (idxOf_pos htv).1; omega
        rcases huv with ⟨htv, hrv⟩ | ⟨htv, _, _⟩ <;> rcases huz with ⟨htz, hrz⟩ | ⟨htz, _, _⟩
        · rw [if_pos htv, if_neg hu_ij, if_neg hru0, if_pos htz, if_neg hu_ij, if_neg hru0]
          have hr_ne : (decR hk v).val ≠ (decR hk z).val := by
            intro heq; apply hvz
            rw [← enc_dec hk v, ← enc_dec hk z, ← htv, ← htz]
            apply congrArg (enc k (decT hk u)); exact Fin.ext heq
          dsimp only [hlo, hhi]
          split_ifs <;> omega
        · rw [if_pos htv, if_neg hu_ij, if_neg hru0, if_neg htz]
          dsimp only [hlo, hhi]; split_ifs <;> omega
        · rw [if_neg htv, if_neg hu_ij, if_pos htz, if_neg hru0]
          dsimp only [hlo, hhi]; split_ifs <;> omega
        · rw [if_neg htv, if_neg htz, if_neg hu_ij]
          dsimp only [hhi]; omega
    · -- Pin constraints at hostA hk t = enc k t 0
      intro t v hadj
      change hostAdj hk (enc k t ⟨0, hk⟩) v at hadj
      dsimp only [hostAdj] at hadj
      rw [decT_enc, decR_enc] at hadj
      rcases hadj with ⟨ht, hr⟩ | ⟨htne, hr1, _⟩
      · dsimp only [x, hostA, h]
        rw [decT_enc, decR_enc, if_pos ht]
        by_cases ht_ij : t = i ∨ t = j
        · rw [if_pos ht_ij, if_pos ht_ij, if_pos (by dsimp at hr ⊢; omega)]
        · rw [if_neg ht_ij, if_neg ht_ij, if_pos rfl]
      · exfalso; have := (idxOf_pos htne).1; dsimp at hr1; omega

-- =========================================================================
-- PART 2: Elementary graph-size lemmas & pigeonhole counting
-- =========================================================================

-- Every valid J has k <= (edges J).card!
private lemma valid_edges_ge_k {k m : Nat} {J : SimpleGraph (Fin m)} {d : Fin k → Fin m}
    (hv : valid k J d) : k ≤ (edges J).card := by
  rcases hv with ⟨hm3, hconn, hinj, hleaf⟩
  have hex : ∀ i : Fin k, ∃ v : Fin m, J.Adj (d i) v := by
    intro i
    have hd1 : degree J (d i) = 1 := (hleaf (d i)).2 ⟨i, rfl⟩
    dsimp only [degree] at hd1
    have hne : (Finset.univ.filter (fun v => J.Adj (d i) v)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨v, hv'⟩ := hne
    exact ⟨v, (Finset.mem_filter.mp hv').2⟩
  let nb : Fin k → Fin m := fun i => Classical.choose (hex i)
  have hnb : ∀ i, J.Adj (d i) (nb i) := fun i => Classical.choose_spec (hex i)
  -- No two leaves can be adjacent (since m >= 3 and J is connected)!
  have hnb_not_leaf : ∀ i j, nb i ≠ d j := by
    intro i j heq
    have hadj : J.Adj (d i) (d j) := by rw [← heq]; exact hnb i
    have hdi1 : degree J (d i) = 1 := (hleaf (d i)).2 ⟨i, rfl⟩
    have hdj1 : degree J (d j) = 1 := (hleaf (d j)).2 ⟨j, rfl⟩
    dsimp only [degree] at hdi1 hdj1
    have huniq_i : ∀ z, J.Adj (d i) z → z = d j := by
      intro z hz
      have h1 : d j ∈ Finset.univ.filter (fun v => J.Adj (d i) v) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
      have h2 : z ∈ Finset.univ.filter (fun v => J.Adj (d i) v) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
      exact Finset.card_le_one.mp (le_of_eq hdi1) z h2 (d j) h1
    have huniq_j : ∀ z, J.Adj (d j) z → z = d i := by
      intro z hz
      have h1 : d i ∈ Finset.univ.filter (fun v => J.Adj (d j) v) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩
      have h2 : z ∈ Finset.univ.filter (fun v => J.Adj (d j) v) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
      exact Finset.card_le_one.mp (le_of_eq hdj1) z h2 (d i) h1
    have hex_w : ∃ w : Fin m, w ≠ d i ∧ w ≠ d j := by
      have hne_s : (Finset.univ \ ({d i, d j} : Finset (Fin m))).Nonempty := by
        refine Finset.card_pos.mp ?_
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        have := Finset.card_le_two (a := d i) (b := d j); omega
      obtain ⟨w, hw⟩ := hne_s
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      exact ⟨w, hw.1, hw.2⟩
    obtain ⟨w, hwi, hwj⟩ := hex_w
    have hreach : J.Reachable (d i) w := hconn (d i) w
    obtain ⟨p⟩ := hreach
    -- Induction on walk p: every vertex reachable from d i is in {d i, d j}!
    have hstay : ∀ {a b : Fin m} (q : J.Walk a b), (a = d i ∨ a = d j) → (b = d i ∨ b = d j) := by
      intro a b q
      induction q with
      | nil => exact id
      | cons hadj' _ ih =>
        intro ha
        apply ih
        rcases ha with rfl | rfl
        · exact Or.inr (huniq_i _ hadj')
        · exact Or.inl (huniq_j _ hadj')
    rcases hstay p (Or.inl rfl) with rfl | rfl
    · exact hwi rfl
    · exact hwj rfl
  let f : Fin k → Fin m × Fin m := fun i => (min (d i) (nb i), max (d i) (nb i))
  have hf_mem : ∀ i, f i ∈ edges J := by
    intro i
    simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and, f]
    have hne : d i ≠ nb i := (hnb i).ne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]; exact ⟨hlt, hnb i⟩
    · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]; exact ⟨hgt, (hnb i).symm⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have h1 : d i = d j ∨ d i = nb j := by
      have hm := congrArg Prod.fst hij
      have hM := congrArg Prod.snd hij
      dsimp only [f] at hm hM
      rcases le_total (d i) (nb i) with h1 | h1 <;> rcases le_total (d j) (nb j) with h2 | h2
      · rw [min_eq_left h1, min_eq_left h2] at hm; exact Or.inl hm
      · rw [min_eq_left h1, min_eq_right h2] at hm; exact Or.inr hm
      · rw [max_eq_left h1, max_eq_right h2] at hM; exact Or.inr hM
      · rw [max_eq_left h1, max_eq_left h2] at hM; exact Or.inl hM
    rcases h1 with h1 | h1
    · exact hinj h1
    · exact absurd h1.symm (hnb_not_leaf j i)
  have hle := Finset.card_le_card_of_injOn f (s := Finset.univ) (t := edges J) (fun i _ => hf_mem i) (fun i _ j _ h => hf_inj h)
  simpa only [Finset.card_univ, Fintype.card_fin] using hle

-- Every connected graph J on Fin m (m >= 1) satisfies m <= (edges J).card + 1!
private lemma connected_card_le_edges_add_one {m : Nat} (hm : 0 < m) (J : SimpleGraph (Fin m))
    (hconn : J.Connected) : m ≤ (edges J).card + 1 := by
  let v0 : Fin m := ⟨0, hm⟩
  have hex_dist : ∀ u : Fin m, ∃ r : Nat, ∃ p : J.Walk v0 u, p.length = r := by
    intro u
    obtain ⟨p⟩ := hconn v0 u
    exact ⟨p.length, p, rfl⟩
  let dist : Fin m → Nat := fun u => Nat.find (hex_dist u)
  have hdist_spec : ∀ u, ∃ p : J.Walk v0 u, p.length = dist u := fun u => Nat.find_spec (hex_dist u)
  have hdist_le : ∀ u (p : J.Walk v0 u), dist u ≤ p.length := fun u p => Nat.find_min' (hex_dist u) ⟨p, rfl⟩
  have hpar_ex : ∀ u : Fin m, u ≠ v0 → ∃ w : Fin m, J.Adj u w ∧ dist w < dist u := by
    intro u hne
    obtain ⟨p, hp⟩ := hdist_spec u
    have hrev_len : p.reverse.length = dist u := by rw [SimpleGraph.Walk.length_reverse]; exact hp
    generalize hpr : p.reverse = pr at hrev_len
    cases pr with
    | nil => exact absurd rfl hne
    | @cons _ w _ hadj p' =>
      refine ⟨w, hadj, ?_⟩
      have hlen : p'.length + 1 = dist u := by
        simp only [SimpleGraph.Walk.length_cons] at hrev_len; omega
      have hdw : dist w ≤ p'.reverse.length := hdist_le w p'.reverse
      rw [SimpleGraph.Walk.length_reverse] at hdw
      omega
  let par : Fin m → Fin m := fun u => if h : u ≠ v0 then Classical.choose (hpar_ex u h) else v0
  let f : Fin m → Fin m × Fin m := fun u => (min u (par u), max u (par u))
  have hf_mem : ∀ u ∈ Finset.univ.erase v0, f u ∈ edges J := by
    intro u hu
    have hne : u ≠ v0 := (Finset.mem_erase.mp hu).1
    have hspec := Classical.choose_spec (hpar_ex u hne)
    have hadj : J.Adj u (par u) := by dsimp only [par]; rw [dif_pos hne]; exact hspec.1
    simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and, f]
    rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
    · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]; exact ⟨hlt, hadj⟩
    · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]; exact ⟨hgt, hadj.symm⟩
  have hf_inj : Set.InjOn f (Finset.univ.erase v0) := by
    intro u1 hu1 u2 hu2 heq
    have hne1 : u1 ≠ v0 := (Finset.mem_erase.mp hu1).1
    have hne2 : u2 ≠ v0 := (Finset.mem_erase.mp hu2).1
    have hd1 : dist (par u1) < dist u1 := by dsimp only [par]; rw [dif_pos hne1]; exact (Classical.choose_spec (hpar_ex u1 hne1)).2
    have hd2 : dist (par u2) < dist u2 := by dsimp only [par]; rw [dif_pos hne2]; exact (Classical.choose_spec (hpar_ex u2 hne2)).2
    have hm_eq := congrArg Prod.fst heq
    have hM_eq := congrArg Prod.snd heq
    dsimp only [f] at hm_eq hM_eq
    rcases le_total u1 (par u1) with h1 | h1 <;> rcases le_total u2 (par u2) with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2] at hm_eq; exact hm_eq
    · rw [min_eq_left h1, min_eq_right h2] at hm_eq; rw [max_eq_right h1, max_eq_left h2] at hM_eq
      rw [hM_eq, hm_eq] at hd1; omega
    · rw [min_eq_right h1, min_eq_left h2] at hm_eq; rw [max_eq_left h1, max_eq_right h2] at hM_eq
      rw [hm_eq, hM_eq] at hd1; omega
    · rw [max_eq_left h1, max_eq_left h2] at hM_eq; exact hM_eq
  have hcard := Finset.card_le_card_of_injOn f hf_mem hf_inj
  rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fin] at hcard
  omega

-- Capping allowance c at 2*M preserves ok for all q <= 2*M!
private lemma ok_cap {k m : Nat} (J : SimpleGraph (Fin m)) (d : Fin k → Fin m)
    (c : Fin m × Fin m → Nat) (M q : Nat) (hq : q ≤ 2 * M) (pin : Fin k → Nat) :
    ok k J d c q pin ↔ ok k J d (fun e => min (c e) (2 * M)) q pin := by
  constructor <;> rintro ⟨x, h1, h2, h3⟩ <;> refine ⟨x, ?_, h2, h3⟩
  · intro u v hadj
    have hu := h1 u v hadj; have hv := h1 v u hadj.symm
    refine ⟨hu.1, hu.2.1, ?_⟩
    have : min (c (min u v, max u v)) (2 * M) = c (min u v, max u v) ∨
           min (c (min u v, max u v)) (2 * M) = 2 * M := min_choice _ _
    dsimp only; rcases this with hm | hm <;> rw [hm] <;> omega
  · intro u v hadj
    have hu := h1 u v hadj
    refine ⟨hu.1, hu.2.1, le_trans hu.2.2 (Nat.add_le_add_left (min_le_left _ _) _)⟩

-- Elementary counting bound for all k >= 5!
private lemma pow2_half_ge {k : Nat} (hk : 10 ≤ k) : Nat.choose k 2 / 2 + 2 ≤ 2 ^ (k / 2) := by
  have hc2 : Nat.choose k 2 = k * (k - 1) / 2 := Nat.choose_two_right k
  rw [hc2]
  have hstep : ∀ m : Nat, 5 ≤ m → m * m + m + 2 ≤ 2 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm5 : m = 4
      · subst hm5; norm_num
      · have hih := ih (by omega)
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        rw [hpow]; nlinarith
  have h1 := hstep (k / 2) (by omega)
  have h2 : k * (k - 1) / 2 / 2 + 2 ≤ (k / 2) * (k / 2) + (k / 2) + 2 := by
    have hk_eq : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
    have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
    generalize k / 2 = m at hk_eq h1 ⊢
    rcases hmod with h0 | h1'
    · have hk2 : k = 2 * m := by omega
      have hlt : k * (k - 1) ≤ 4 * (m * m) := by rw [hk2]; zify [show 1 ≤ 2 * m by omega]; nlinarith
      omega
    · have hk2 : k = 2 * m + 1 := by omega
      have hlt : k * (k - 1) ≤ 4 * (m * m + m) := by rw [hk2]; simp; nlinarith
      omega
  omega

private lemma card_code_lt_weights {k : Nat} (hk5 : 5 ≤ k) :
    let M := 4 * k ^ 4
    let C2 := Nat.choose k 2
    let E := C2 / 2
    let B := E + 2
    B * B ^ k * (B * B * (2 * M + 1)) ^ E < (M - 1) ^ C2 := by
  intro M C2 E B
  have hC2 : C2 = k * (k - 1) / 2 := Nat.choose_two_right k
  have h3B : 3 * B ≤ k * k := by
    have h1 : k * (k - 1) + k = k * k := by
      cases k with | zero => omega | succ n => dsimp; ring
    have h3 : 4 * (k * (k - 1) / 2 / 2) ≤ k * (k - 1) := by omega
    dsimp only [B, E]; rw [hC2]; nlinarith
  have h15 : 15 * (B * B * (2 * M + 1)) ≤ (M - 1) ^ 2 := by
    have hB2 : 9 * (B * B) ≤ k ^ 4 := by
      have : (3 * B) * (3 * B) ≤ (k * k) * (k * k) := Nat.mul_le_mul h3B h3B
      have hpow : (k * k) * (k * k) = k ^ 4 := by ring
      linarith
    have h2M : 2 * M + 1 ≤ 9 * k ^ 4 := by
      dsimp only [M]; have : 1 ≤ k ^ 4 := Nat.one_le_pow 4 k (by omega); omega
    have hprod : 9 * (B * B * (2 * M + 1)) ≤ 9 * k ^ 8 := by
      have hmul := Nat.mul_le_mul hB2 h2M
      have hr : k ^ 4 * (9 * k ^ 4) = 9 * k ^ 8 := by ring
      linarith
    have hle1 : B * B * (2 * M + 1) ≤ k ^ 8 := by omega
    have hM1 : 15 * k ^ 8 ≤ (M - 1) ^ 2 := by
      have hk4 : 625 ≤ k ^ 4 := by
        have h1 : 5 ^ 4 ≤ k ^ 4 := Nat.pow_le_pow_left hk5 4
        norm_num at h1; exact h1
      have : 15 * (k ^ 4) ^ 2 ≤ (4 * k ^ 4 - 1) ^ 2 := by
        zify [show 1 ≤ 4 * k ^ 4 by omega]
        nlinarith
      have hpow : (k ^ 4) ^ 2 = k ^ 8 := by ring
      dsimp only [M]; rw [← hpow]; exact this
    linarith
  have hBk : B ^ (k + 1) < 15 ^ E := by
    by_cases hk10 : k < 10
    · dsimp only [B, E, C2]
      interval_cases k <;> norm_num [Nat.choose]
    · have hge10 : 10 ≤ k := by omega
      have hB2 : B ≤ 2 ^ (k / 2) := pow2_half_ge hge10
      have hexp : (k / 2) * (k + 1) < 3 * E := by
        dsimp only [E]; rw [hC2]
        have hk_eq : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
        have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
        generalize k / 2 = m at hk_eq ⊢
        rcases hmod with h0 | h1'
        · have hk2 : k = 2 * m := by omega
          have hm5 : 5 ≤ m := by omega
          have hmul : k * (k - 1) = 2 * (m * (2 * m - 1)) := by rw [hk2]; ring
          have hdiv : k * (k - 1) / 2 = m * (2 * m - 1) := by rw [hmul, Nat.mul_div_right _ (by omega)]
          rw [hdiv, hk2]
          have hq : 2 * (m * (2 * m - 1) / 2) + 1 ≥ m * (2 * m - 1) := by omega
          have hsub : 2 * m - 1 + 1 = 2 * m := by omega
          zify [show 1 ≤ 2 * m by omega] at hq ⊢
          nlinarith
        · have hk2 : k = 2 * m + 1 := by omega
          have hm5 : 5 ≤ m := by omega
          have hmul : k * (k - 1) = 2 * ((2 * m + 1) * m) := by rw [hk2]; simp [Nat.add_sub_cancel]; ring
          have hdiv : k * (k - 1) / 2 = (2 * m + 1) * m := by rw [hmul, Nat.mul_div_right _ (by omega)]
          rw [hdiv, hk2]
          have hq : 2 * ((2 * m + 1) * m / 2) + 1 ≥ (2 * m + 1) * m := by omega
          nlinarith
      calc B ^ (k + 1)
          ≤ (2 ^ (k / 2)) ^ (k + 1) := Nat.pow_le_pow_left hB2 (k + 1)
        _ = 2 ^ ((k / 2) * (k + 1)) := (Nat.pow_mul 2 (k / 2) (k + 1)).symm
        _ < 2 ^ (3 * E) := Nat.pow_lt_pow_right (by omega) hexp
        _ = (2 ^ 3) ^ E := Nat.pow_mul 2 3 E
        _ = 8 ^ E := by norm_num
        _ ≤ 15 ^ E := Nat.pow_le_pow_left (by omega) E
  have hBB : B * B ^ k = B ^ (k + 1) := by ring
  rw [hBB]
  have hpos_base : 0 < (B * B * (2 * M + 1)) ^ E :=
    Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by dsimp only [B]; omega) (by dsimp only [B]; omega)) (by omega))
  have hM1_pos : 1 ≤ M - 1 := by
    dsimp only [M]; have : 1 ≤ k ^ 4 := Nat.one_le_pow 4 k (by omega); omega
  calc B ^ (k + 1) * (B * B * (2 * M + 1)) ^ E
      < 15 ^ E * (B * B * (2 * M + 1)) ^ E := Nat.mul_lt_mul_of_pos_right hBk hpos_base
    _ = (15 * (B * B * (2 * M + 1))) ^ E := (Nat.mul_pow _ _ _).symm
    _ ≤ ((M - 1) ^ 2) ^ E := Nat.pow_le_pow_left h15 E
    _ = (M - 1) ^ (2 * E) := (Nat.pow_mul _ _ _).symm
    _ ≤ (M - 1) ^ C2 := Nat.pow_le_pow_right hM1_pos (by dsimp only [E]; omega)

-- Main theorem proof inside aux namespace!
private lemma main_2094 (k : Nat) (hk4 : 4 ≤ k) :
    let M := 4 * k ^ 4
    ∃ (n : Nat) (G : SimpleGraph (Fin n)) (a : Fin k → Fin n) (b : Fin n × Fin n → Nat),
      valid k G a ∧ (∀ v, degree G v ≤ 3) ∧ (∀ e ∈ edges G, b e ≤ 2 * M) ∧
        ∀ (m : Nat) (J : SimpleGraph (Fin m)) (d : Fin k → Fin m) (c : Fin m × Fin m → Nat),
          valid k J d →
          (∀ q, M < q → q ≤ 2 * M → ∀ i j : Fin k, i ≠ j →
            let h := fun t : Fin k => if t = i ∨ t = j then q else 0
            ok k G a b q h ↔ ok k J d c q h) →
          Nat.choose k 2 < 2 * (edges J).card := by
  intro M
  have hk : 0 < k := by omega
  have hM : 1 ≤ M := by dsimp only [M]; have : 1 ≤ k ^ 4 := Nat.one_le_pow 4 k hk; omega
  have ⟨hvalG, hdegG⟩ := hostG_valid_and_deg hk4
  -- Case k = 4: every valid J ALREADY has 4 <= (edges J).card -> 6 < 8!
  by_cases hk4_eq : k = 4
  · subst hk4_eq
    refine ⟨4 * 4, hostG hk, hostA hk, hostB hk M (fun _ => ⟨0, by dsimp [M]; omega⟩), hvalG, hdegG,
            fun e _ => hostB_le hk hM _ e, ?_⟩
    intro m J d c hvalJ _
    have hge := valid_edges_ge_k hvalJ
    have hch : Nat.choose 4 2 = 6 := by decide
    omega
  -- Case k >= 5: Pigeonhole!
  have hk5 : 5 ≤ k := by omega
  by_contra hall
  push_neg at hall
  -- For EVERY w : Pair k -> Fin (M - 1), hall gives a small replacement (m, J, d, c)!
  have hbad : ∀ w : Pair k → Fin (M - 1),
      ∃ (m : Nat) (J : SimpleGraph (Fin m)) (d : Fin k → Fin m) (c : Fin m × Fin m → Nat),
        valid k J d ∧
        (∀ q, M < q → q ≤ 2 * M → ∀ i j : Fin k, i ≠ j →
          let h := fun t : Fin k => if t = i ∨ t = j then q else 0
          ok k (hostG hk) (hostA hk) (hostB hk M w) q h ↔ ok k J d c q h) ∧
        2 * (edges J).card ≤ Nat.choose k 2 := by
    intro w
    exact hall (k * k) (hostG hk) (hostA hk) (hostB hk M w) hvalG hdegG (fun e _ => hostB_le hk hM w e)
  -- Encode each replacement into Code k!
  let C2 := Nat.choose k 2
  let E := C2 / 2
  let B := E + 2
  let Code := Fin B × (Fin k → Fin B) × (Fin E → Fin B × Fin B × Fin (2 * M + 1))
  have hcode_card : Fintype.card Code = B * B ^ k * (B * B * (2 * M + 1)) ^ E := by
    dsimp only [Code]
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    ring
  have hw_card : Fintype.card (Pair k → Fin (M - 1)) = (M - 1) ^ C2 := by
    dsimp only [C2]; simp only [Fintype.card_fun, Fintype.card_fin, card_pair]
  -- Extract chosen (m, J, d, c) and build injection into Code!
  let encW : (Pair k → Fin (M - 1)) → Code := fun w =>
    let hm := Classical.choose (hbad w)
    let h1 := Classical.choose_spec (hbad w)
    let J := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let d := Classical.choose h2
    let h3 := Classical.choose_spec h2
    let c := Classical.choose h3
    let h4 := Classical.choose_spec h3
    have hE_le : (edges J).card ≤ E := by
      have hle : 2 * (edges J).card ≤ C2 := h4.2.2
      dsimp only [E] at *; omega
    have hm_le : hm ≤ E + 1 := by
      have hc := connected_card_le_edges_add_one (by have := h4.1.1; omega) J h4.1.2.1
      omega
    let eqv := (edges J).equivFin
    let edgeList : Fin E → Fin B × Fin B × Fin (2 * M + 1) := fun idx =>
      if hlt : idx.val < (edges J).card then
        let e := (eqv.symm ⟨idx.val, hlt⟩).val
        (⟨e.1.val, by omega⟩, ⟨e.2.val, by omega⟩, ⟨min (c e) (2 * M), by omega⟩)
      else (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
    (⟨hm, by omega⟩, fun i => ⟨(d i).val, by omega⟩, edgeList)
  have henc_inj : Function.Injective encW := by
    intro w1 w2 heq
    -- Unpack both sides' chosen witnesses
    set hm1 := Classical.choose (hbad w1)
    set h1a := Classical.choose_spec (hbad w1)
    set J1 := Classical.choose h1a
    set h1b := Classical.choose_spec h1a
    set d1 := Classical.choose h1b
    set h1c := Classical.choose_spec h1b
    set c1 := Classical.choose h1c
    set h1d := Classical.choose_spec h1c
    set hm2 := Classical.choose (hbad w2)
    set h2a := Classical.choose_spec (hbad w2)
    set J2 := Classical.choose h2a
    set h2b := Classical.choose_spec h2a
    set d2 := Classical.choose h2b
    set h2c := Classical.choose_spec h2b
    set c2 := Classical.choose h2c
    set h2d := Classical.choose_spec h2c
    have hm_eq : hm1 = hm2 := by
      have := congrArg (fun z : Code => z.1.val) heq
      exact this
    -- Transport J2, d2, c2 along hm_eq.symm -> prove ok J1 d1 c1' = ok J2 d2 c2'!
    have hsame_ok : ∀ q, M < q → q ≤ 2 * M → ∀ i j : Fin k, i ≠ j →
        let h := fun t : Fin k => if t = i ∨ t = j then q else 0
        ok k J1 d1 c1 q h ↔ ok k J2 d2 c2 q h := by
      -- Since hm1 = hm2, just subst hm_eq!
      -- Wait: hm1, J1, d1, c1 are local `set`s so prove a general lemma on equal codes instead!
      -- Better: cast along hm_eq!
      have hd_val : ∀ i : Fin k, (d1 i).val = (d2 i).val := fun i =>
        congrArg (fun z : Code => (z.2.1 i).val) heq
      have hedge_val : ∀ idx : Fin E, (encW w1).2.2 idx = (encW w2).2.2 idx := fun idx =>
        congrArg (fun z : Code => z.2.2 idx) heq
      -- Helper: a pair (a, b) with a < b is in edges J1 iff it appears in (encW w1).2.2 (with weight min c1 (2*M))!
      have hmem1 : ∀ (u v : Fin hm1), u < v → (J1.Adj u v ↔ ∃ idx : Fin E,
          ((encW w1).2.2 idx).1.val = u.val ∧ ((encW w1).2.2 idx).2.1.val = v.val) := by
        intro u v huv
        have hE1 : (edges J1).card ≤ E := by
          have hle : 2 * (edges J1).card ≤ C2 := h1d.2.2
          dsimp only [E] at *; omega
        constructor
        · intro hadj
          have hmem : (u, v) ∈ edges J1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hadj⟩
          let idx0 := (edges J1).equivFin ⟨(u, v), hmem⟩
          refine ⟨⟨idx0.val, by omega⟩, ?_⟩
          dsimp only [encW]
          rw [dif_pos idx0.isLt]
          have hinv : ((edges J1).equivFin.symm ⟨idx0.val, idx0.isLt⟩).val = (u, v) := by
            have : (⟨idx0.val, idx0.isLt⟩ : Fin (edges J1).card) = idx0 := Fin.eta idx0 idx0.isLt
            rw [this, Equiv.symm_apply_apply]
          exact ⟨congrArg (fun p => p.1.val) hinv, congrArg (fun p => p.2.val) hinv⟩
        · rintro ⟨idx, h1, h2⟩
          dsimp only [encW] at h1 h2
          by_cases hlt : idx.val < (edges J1).card
          · rw [dif_pos hlt] at h1 h2
            let e := ((edges J1).equivFin.symm ⟨idx.val, hlt⟩)
            have he_mem : e.val.1 < e.val.2 ∧ J1.Adj e.val.1 e.val.2 := (Finset.mem_filter.mp e.property).2
            have he1 : e.val.1 = u := Fin.ext h1
            have he2 : e.val.2 = v := Fin.ext h2
            rw [← he1, ← he2]; exact he_mem.2
          · rw [dif_neg hlt] at h1 h2
            dsimp at h1 h2; omega
      have hmem2 : ∀ (u v : Fin hm2), u < v → (J2.Adj u v ↔ ∃ idx : Fin E,
          ((encW w2).2.2 idx).1.val = u.val ∧ ((encW w2).2.2 idx).2.1.val = v.val) := by
        intro u v huv
        have hE2 : (edges J2).card ≤ E := by
          have hle : 2 * (edges J2).card ≤ C2 := h2d.2.2
          dsimp only [E] at *; omega
        constructor
        · intro hadj
          have hmem : (u, v) ∈ edges J2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hadj⟩
          let idx0 := (edges J2).equivFin ⟨(u, v), hmem⟩
          refine ⟨⟨idx0.val, by omega⟩, ?_⟩
          dsimp only [encW]
          rw [dif_pos idx0.isLt]
          have hinv : ((edges J2).equivFin.symm ⟨idx0.val, idx0.isLt⟩).val = (u, v) := by
            have : (⟨idx0.val, idx0.isLt⟩ : Fin (edges J2).card) = idx0 := Fin.eta idx0 idx0.isLt
            rw [this, Equiv.symm_apply_apply]
          exact ⟨congrArg (fun p => p.1.val) hinv, congrArg (fun p => p.2.val) hinv⟩
        · rintro ⟨idx, h1, h2⟩
          dsimp only [encW] at h1 h2
          by_cases hlt : idx.val < (edges J2).card
          · rw [dif_pos hlt] at h1 h2
            let e := ((edges J2).equivFin.symm ⟨idx.val, hlt⟩)
            have he_mem : e.val.1 < e.val.2 ∧ J2.Adj e.val.1 e.val.2 := (Finset.mem_filter.mp e.property).2
            have he1 : e.val.1 = u := Fin.ext h1
            have he2 : e.val.2 = v := Fin.ext h2
            rw [← he1, ← he2]; exact he_mem.2
          · rw [dif_neg hlt] at h1 h2
            dsimp at h1 h2; omega
      have hc_eq : ∀ (u1 v1 : Fin hm1) (u2 v2 : Fin hm2), u1.val = u2.val → v1.val = v2.val →
          u1 < v1 → J1.Adj u1 v1 → min (c1 (u1, v1)) (2 * M) = min (c2 (u2, v2)) (2 * M) := by
        intro u1 v1 u2 v2 hu hv huv hadj1
        have hE1 : (edges J1).card ≤ E := by
          have hle : 2 * (edges J1).card ≤ C2 := h1d.2.2
          dsimp only [E] at *; omega
        have hmem : (u1, v1) ∈ edges J1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hadj1⟩
        let idx0 := (edges J1).equivFin ⟨(u1, v1), hmem⟩
        let idx : Fin E := ⟨idx0.val, by omega⟩
        have hev := hedge_val idx
        have h1_eval : (encW w1).2.2 idx = (⟨u1.val, by have := h1d.1.1; have := connected_card_le_edges_add_one (by omega) J1 h1d.1.2.1; omega⟩,
            ⟨v1.val, by have := h1d.1.1; have := connected_card_le_edges_add_one (by omega) J1 h1d.1.2.1; omega⟩,
            ⟨min (c1 (u1, v1)) (2 * M), by omega⟩) := by
          dsimp only [encW]; rw [dif_pos idx0.isLt]
          have hinv : ((edges J1).equivFin.symm ⟨idx0.val, idx0.isLt⟩).val = (u1, v1) := by
            have : (⟨idx0.val, idx0.isLt⟩ : Fin (edges J1).card) = idx0 := Fin.eta idx0 idx0.isLt
            rw [this, Equiv.symm_apply_apply]
          exact Prod.ext (Fin.ext (congrArg (fun p => p.1.val) hinv))
            (Prod.ext (Fin.ext (congrArg (fun p => p.2.val) hinv))
              (Fin.ext (congrArg (fun p => min (c1 p) (2 * M)) hinv)))
        have hlt2 : idx.val < (edges J2).card := by
          by_contra hge
          have h2_0 : ((encW w2).2.2 idx).1.val = 0 ∧ ((encW w2).2.2 idx).2.1.val = 0 := by
            dsimp only [encW]; rw [dif_neg hge]; exact ⟨rfl, rfl⟩
          rw [← hev, h1_eval] at h2_0; dsimp at h2_0; omega
        have h2_eq := hev.symm.trans h1_eval
        dsimp only [encW] at h2_eq; rw [dif_pos hlt2] at h2_eq
        let e2 := ((edges J2).equivFin.symm ⟨idx.val, hlt2⟩).val
        have he2_1 : e2.1 = u2 := Fin.ext ((congrArg (fun z => z.1.val) h2_eq).trans hu)
        have he2_2 : e2.2 = v2 := Fin.ext ((congrArg (fun z => z.2.1.val) h2_eq).trans hv)
        have he2_w : min (c2 e2) (2 * M) = min (c1 (u1, v1)) (2 * M) := congrArg (fun z => z.2.2.val) h2_eq
        have he2_eq : e2 = (u2, v2) := Prod.ext he2_1 he2_2
        rw [he2_eq] at he2_w; exact he2_w.symm
      -- Now transport ok via finCongr hm_eq!
      intro q _ hq2 i j _
      dsimp only
      rw [ok_cap J1 d1 c1 M q hq2, ok_cap J2 d2 c2 M q hq2]
      let e12 : Fin hm1 ≃ Fin hm2 := finCongr hm_eq
      have hadj_iff : ∀ u v : Fin hm1, J1.Adj u v ↔ J2.Adj (e12 u) (e12 v) := by
        intro u v
        by_cases huv : u = v
        · subst huv; simp [SimpleGraph.loopless]
        · rcases lt_or_gt_of_ne huv with hlt | hgt
          · have hlt2 : e12 u < e12 v := hlt
            rw [hmem1 u v hlt, hmem2 (e12 u) (e12 v) hlt2]
            simp only [e12, finCongr_apply, Fin.val_cast, hedge_val]
          · have hgt2 : e12 v < e12 u := hgt
            rw [J1.adj_comm, J2.adj_comm, hmem1 v u hgt, hmem2 (e12 v) (e12 u) hgt2]
            simp only [e12, finCongr_apply, Fin.val_cast, hedge_val]
      have hd_eq : ∀ t : Fin k, e12 (d1 t) = d2 t := fun t => Fin.ext (hd_val t)
      constructor
      · rintro ⟨x, h1, h2, h3⟩
        refine ⟨fun u v => x (e12.symm u) (e12.symm v), ?_, ?_, ?_⟩
        · intro u v hadj2
          have hadj1 : J1.Adj (e12.symm u) (e12.symm v) := (hadj_iff _ _).2 (by simpa using hadj2)
          have hx := h1 _ _ hadj1
          refine ⟨hx.1, hx.2.1, ?_⟩
          have hne : e12.symm u ≠ e12.symm v := hadj1.ne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hlt2 : u < v := by simpa [e12] using hlt
            rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)] at hx
            rw [min_eq_left (le_of_lt hlt2), max_eq_right (le_of_lt hlt2)]; dsimp only
            rw [← hc_eq (e12.symm u) (e12.symm v) u v (by simp [e12]) (by simp [e12]) hlt hadj1]
            exact hx.2.2
          · have hgt2 : v < u := by simpa [e12] using hgt
            rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)] at hx
            rw [min_eq_right (le_of_lt hgt2), max_eq_left (le_of_lt hgt2)]; dsimp only
            rw [← hc_eq (e12.symm v) (e12.symm u) v u (by simp [e12]) (by simp [e12]) hgt hadj1.symm]
            exact hx.2.2
        · intro u v z huv huz hvz
          exact h2 _ _ _ ((hadj_iff _ _).2 (by simpa using huv)) ((hadj_iff _ _).2 (by simpa using huz))
            (fun e => hvz (e12.symm.injective e))
        · intro t v hadj2; dsimp only
          have ht : e12.symm (d2 t) = d1 t := by rw [← hd_eq t, Equiv.symm_apply_apply]
          rw [ht]
          exact h3 t (e12.symm v) ((hadj_iff _ _).2 (by simpa [hd_eq t] using hadj2))
      · rintro ⟨x, h1, h2, h3⟩
        refine ⟨fun u v => x (e12 u) (e12 v), ?_, ?_, ?_⟩
        · intro u v hadj1
          have hadj2 : J2.Adj (e12 u) (e12 v) := (hadj_iff _ _).1 hadj1
          have hx := h1 _ _ hadj2
          refine ⟨hx.1, hx.2.1, ?_⟩
          have hne : u ≠ v := hadj1.ne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hlt2 : e12 u < e12 v := hlt
            rw [min_eq_left (le_of_lt hlt2), max_eq_right (le_of_lt hlt2)] at hx
            rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]; dsimp only
            rw [hc_eq u v (e12 u) (e12 v) (by simp [e12]) (by simp [e12]) hlt hadj1]
            exact hx.2.2
          · have hgt2 : e12 v < e12 u := hgt
            rw [min_eq_right (le_of_lt hgt2), max_eq_left (le_of_lt hgt2)] at hx
            rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]; dsimp only
            rw [hc_eq v u (e12 v) (e12 u) (by simp [e12]) (by simp [e12]) hgt hadj1.symm]
            exact hx.2.2
        · intro u v z huv huz hvz
          exact h2 _ _ _ ((hadj_iff _ _).1 huv) ((hadj_iff _ _).1 huz) (fun e => hvz (e12.injective e))
        · intro t v hadj1; dsimp only
          rw [hd_eq t]
          exact h3 t (e12 v) (by rw [← hd_eq t]; exact (hadj_iff _ _).1 hadj1)
    -- Deduce w1 = w2!
    funext ⟨⟨i, j⟩, hij⟩
    have hq_iff : ∀ q, M < q → q ≤ 2 * M → (q ≤ M + 1 + (w1 ⟨(i, j), hij⟩).val ↔ q ≤ M + 1 + (w2 ⟨(i, j), hij⟩).val) := by
      intro q hq1 hq2
      rw [← hostG_ok_iff hk4 hk M hM w1 hq1 hq2 hij, ← hostG_ok_iff hk4 hk M hM w2 hq1 hq2 hij]
      exact (h1d.2.1 q hq1 hq2 i j (ne_of_lt hij)).trans
        ((hsame_ok q hq1 hq2 i j (ne_of_lt hij)).trans (h2d.2.1 q hq1 hq2 i j (ne_of_lt hij)).symm)
    have h1_lt := (w1 ⟨(i, j), hij⟩).isLt
    have h2_lt := (w2 ⟨(i, j), hij⟩).isLt
    have hle1 : M + 1 + (w1 ⟨(i, j), hij⟩).val ≤ M + 1 + (w2 ⟨(i, j), hij⟩).val :=
      (hq_iff (M + 1 + (w1 ⟨(i, j), hij⟩).val) (by omega) (by omega)).1 le_rfl
    have hle2 : M + 1 + (w2 ⟨(i, j), hij⟩).val ≤ M + 1 + (w1 ⟨(i, j), hij⟩).val :=
      (hq_iff (M + 1 + (w2 ⟨(i, j), hij⟩).val) (by omega) (by omega)).2 le_rfl
    exact Fin.ext (by omega)
  have hcard_le := Fintype.card_le_of_injective encW henc_inj
  rw [hw_card, hcode_card] at hcard_le
  have hlt := card_code_lt_weights hk5
  dsimp only [B, E, C2, M] at hcard_le hlt
  omega

end PEqualNP.Outside.L_lib_2094_aux

theorem PEqualNP.Outside.L_lib_2094 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (k : Nat), 4 ≤ k →
      let edges := fun {n : Nat} (G : SimpleGraph (Fin n)) =>
        (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)
      let degree := fun {n : Nat} (G : SimpleGraph (Fin n)) (u : Fin n) =>
        (Finset.univ.filter (fun v => G.Adj u v)).card
      let valid := fun {n : Nat} (G : SimpleGraph (Fin n)) (a : Fin k → Fin n) =>
        3 ≤ n ∧ G.Connected ∧ Function.Injective a ∧ ∀ u, degree G u = 1 ↔ ∃ i, a i = u
      let ok := fun {size : Nat} (host : SimpleGraph (Fin size)) (portAt : Fin k → Fin size)
          (limit : Fin size × Fin size → Nat) (demand : Nat) (pin : Fin k → Nat) =>
        ∃ x : Fin size → Fin size → Nat,
          (∀ u v, host.Adj u v → x u v ≤ demand ∧ demand ≤ x u v + x v u ∧
            x u v + x v u ≤ demand + limit (min u v, max u v)) ∧
          (∀ u v z, host.Adj u v → host.Adj u z → v ≠ z → demand ≤ x u v + x u z) ∧
          ∀ i j, host.Adj (portAt i) j → x (portAt i) j = pin i
      let M := 4*k^4
      ∃ (n : Nat) (G : SimpleGraph (Fin n)) (a : Fin k → Fin n) (b : Fin n × Fin n → Nat),
        valid G a ∧ (∀ v, degree G v ≤ 3) ∧ (∀ e ∈ edges G, b e ≤ 2*M) ∧
          ∀ (m : Nat) (J : SimpleGraph (Fin m)) (d : Fin k → Fin m) (c : Fin m × Fin m → Nat),
            valid J d →
            (∀ q, M < q → q ≤ 2*M → ∀ i j : Fin k, i ≠ j →
              let h := fun t : Fin k => if t = i ∨ t = j then q else 0
              ok G a b q h ↔ ok J d c q h) →
            Nat.choose k 2 < 2*(edges J).card := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro k hk4
  dsimp only
  obtain ⟨n, G, a, b, hval, hdeg, hb, hmain⟩ := PEqualNP.Outside.L_lib_2094_aux.main_2094 k hk4
  dsimp only at hb hmain
  have hdeg_eq : ∀ {s : Nat} (H : SimpleGraph (Fin s)) (u : Fin s),
      (Finset.univ.filter (fun v => H.Adj u v)).card = PEqualNP.Outside.L_lib_2094_aux.degree H u := by
    intro s H u
    dsimp only [PEqualNP.Outside.L_lib_2094_aux.degree]
  have hedges_eq : ∀ {s : Nat} (H : SimpleGraph (Fin s)),
      (Finset.univ : Finset (Fin s × Fin s)).filter (fun e => e.1 < e.2 ∧ H.Adj e.1 e.2) =
      PEqualNP.Outside.L_lib_2094_aux.edges H := by
    intro s H
    ext e; simp [PEqualNP.Outside.L_lib_2094_aux.edges]
  refine ⟨n, G, a, b, ?_, ?_, ?_, ?_⟩
  · rcases hval with ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun u => by rw [hdeg_eq]; exact h4 u⟩
  · intro v; rw [hdeg_eq]; exact hdeg v
  · intro e he; rw [hedges_eq] at he; exact hb e he
  · intro m J d c hvalJ hequiv
    have hvalJ' : PEqualNP.Outside.L_lib_2094_aux.valid k J d := by
      rcases hvalJ with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, fun u => by rw [← hdeg_eq]; exact h4 u⟩
    have hres := hmain m J d c hvalJ' (fun q hq1 hq2 i j hij => by
      have h0 := hequiv q hq1 hq2 i j hij
      dsimp only [PEqualNP.Outside.L_lib_2094_aux.ok]
      convert h0)
    rw [hedges_eq]; exact hres
