import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4340

private def pt (m : Nat) : Fin 7 → Bool := fun i => Nat.testBit m i.val

private def idxOf (p : Fin 7 → Bool) : Nat :=
  ∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0

private def targetRel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 7, 9, 11, 13, 15, 18, 33, 37, 41, 45, 48, 50, 52, 54, 73, 75, 77, 79, 82, 86, 90, 94, 109, 112, 114, 116, 118, 120, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))

private def wit : List (Nat × ZMod 2) := [(0, 1), (2, 1), (3, 1)]

private def coeff (p : Fin 7 → Bool) : ZMod 2 :=
  wit.foldl (fun acc kv => if idxOf p = kv.1 then acc + kv.2 else acc) 0

private lemma idxOf_pt (m : Nat) (hm : m < 128) : idxOf (pt m) = m := by
  revert m
  decide +kernel

private lemma pt_inj_idx (p : Fin 7 → Bool) : pt (idxOf p) = p := by
  revert p
  decide +kernel

private lemma sum_eq_list (R : Finset (Fin 7 → Bool))
    (hR : ∀ kv ∈ wit, pt kv.1 ∈ R)
    (hbd : ∀ kv ∈ wit, kv.1 < 128)
    (g : (Fin 7 → Bool) → ZMod 2) :
    (∑ p ∈ R, coeff p * g p) = wit.foldl (fun acc kv => acc + kv.2 * g (pt kv.1)) 0 := by
  have hfold : ∀ (l : List (Nat × ZMod 2)) (init : ZMod 2) (p : Fin 7 → Bool),
      l.foldl (fun acc kv => if idxOf p = kv.1 then acc + kv.2 else acc) init =
      init + (l.map (fun kv => if idxOf p = kv.1 then kv.2 else 0)).sum := by
    intro l
    induction l with
    | nil => intro init p; simp
    | cons a t ih =>
      intro init p
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      split <;> ring
  have hfold2 : ∀ (l : List (Nat × ZMod 2)) (init : ZMod 2),
      l.foldl (fun acc kv => acc + kv.2 * g (pt kv.1)) init =
      init + (l.map (fun kv => kv.2 * g (pt kv.1))).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      ring
  rw [hfold2, zero_add]
  have hlist_mul : ∀ (l : List (ZMod 2)) (y : ZMod 2),
      l.sum * y = (l.map (fun x => x * y)).sum := by
    intro l y
    induction l with
    | nil => simp
    | cons a t ih => simp [add_mul, ih]
  have hcoeff : ∀ p : Fin 7 → Bool,
      coeff p * g p = (wit.map (fun kv => (if idxOf p = kv.1 then kv.2 else 0) * g p)).sum := by
    intro p
    unfold coeff
    rw [hfold, zero_add, hlist_mul, List.map_map]
    rfl
  simp_rw [hcoeff]
  have hswap : ∀ (l : List (Nat × ZMod 2)),
      (∀ kv ∈ l, pt kv.1 ∈ R) → (∀ kv ∈ l, kv.1 < 128) →
      (∑ p ∈ R, (l.map (fun kv => (if idxOf p = kv.1 then kv.2 else 0) * g p)).sum) =
      (l.map (fun kv => kv.2 * g (pt kv.1))).sum := by
    intro l hl hlb
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      rw [ih (fun kv hk => hl kv (List.mem_cons_of_mem _ hk)) (fun kv hk => hlb kv (List.mem_cons_of_mem _ hk))]
      congr 1
      have hmem : pt a.1 ∈ R := hl a (List.mem_cons_self ..)
      have ha_lt : a.1 < 128 := hlb a (List.mem_cons_self ..)
      rw [Finset.sum_eq_single (pt a.1)]
      · simp [idxOf_pt a.1 ha_lt]
      · intro b _ hb
        have hne : idxOf b ≠ a.1 := by
          intro heq
          apply hb
          rw [← heq, pt_inj_idx]
        simp [hne]
      · intro hnot; exact (hnot hmem).elim
  exact hswap wit hR hbd

end PEqualNP.Outside.L_lib_4340

theorem PEqualNP.Outside.L_lib_4340 :
¬ (let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 7, 9, 11, 13, 15, 18, 33, 37, 41, 45, 48, 50, 52, 54, 73, 75, 77, 79, 82, 86, 90, 94, 109, 112, 114, 116, 118, 120, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 2 rel = rel) := by
  intro heq
  dsimp only at heq
  have hmem : PEqualNP.Outside.L_lib_4340.pt 1 ∈ PEqualNP.Outside.L_lib_4340.targetRel := by
    change PEqualNP.Outside.L_lib_4340.pt 1 ∈ Finset.univ.filter (fun p : Fin 7 → Bool => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 7, 9, 11, 13, 15, 18, 33, 37, 41, 45, 48, 50, 52, 54, 73, 75, 77, 79, 82, 86, 90, 94, 109, 112, 114, 116, 118, 120, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))
    rw [← heq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨PEqualNP.Outside.L_lib_4340.coeff, ?_, ?_⟩
    · have h1 := PEqualNP.Outside.L_lib_4340.sum_eq_list PEqualNP.Outside.L_lib_4340.targetRel (by decide +kernel) (by decide) (fun _ => 1)
      simp only [mul_one] at h1
      change (∑ p ∈ PEqualNP.Outside.L_lib_4340.targetRel, PEqualNP.Outside.L_lib_4340.coeff p) = 1
      rw [h1]
      decide +kernel
    · intro i
      have h2 := PEqualNP.Outside.L_lib_4340.sum_eq_list PEqualNP.Outside.L_lib_4340.targetRel (by decide +kernel) (by decide) (fun p => if p i then (1 : ZMod 2) else 0)
      change (∑ p ∈ PEqualNP.Outside.L_lib_4340.targetRel, PEqualNP.Outside.L_lib_4340.coeff p * (if p i then (1 : ZMod 2) else 0)) = (if PEqualNP.Outside.L_lib_4340.pt 1 i then (1 : ZMod 2) else 0)
      rw [h2]
      revert i
      decide +kernel
  have hnot : PEqualNP.Outside.L_lib_4340.pt 1 ∉ PEqualNP.Outside.L_lib_4340.targetRel := by decide +kernel
  exact hnot hmem
