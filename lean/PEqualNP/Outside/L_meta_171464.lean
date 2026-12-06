import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.SplitIfs

namespace PEqualNP.Outside.L_meta_171464_aux

private abbrev G_SIZE : Nat := 33

private def pairIdx (i j : Nat) : Nat := j * (j - 1) / 2 + i

private lemma tri_succ (n : Nat) : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
  cases n with
  | zero => rfl
  | succ m =>
    have h1 : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by
      have : (m + 2) * (m + 1) = m * m + 3 * m + 2 := by
        simp [Nat.add_mul, Nat.mul_add]; omega
      have : (m + 1) * m + 2 * (m + 1) = m * m + 3 * m + 2 := by
        simp [Nat.add_mul, Nat.mul_add]; omega
      omega
    rw [show m + 1 - 1 = m by omega, h1, Nat.add_mul_div_left _ _ (by omega)]

private lemma tri_mono {a b : Nat} (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ m ih =>
    by_cases hab : a ≤ m
    · have h1 := ih hab
      have h2 := tri_succ m
      rw [Nat.add_sub_cancel]; omega
    · have : a = m + 1 := by omega
      subst this; exact Nat.le_refl _

private lemma pairIdx_lt {i j n : Nat} (hij : i < j) (hjn : j < n) :
    pairIdx i j < n * (n - 1) / 2 := by
  unfold pairIdx
  have h1 : j * (j - 1) / 2 + i < (j + 1) * j / 2 := by
    rw [tri_succ]; omega
  have h2 : (j + 1) * j / 2 ≤ n * (n - 1) / 2 := by
    simpa [Nat.add_sub_cancel] using tri_mono (show j + 1 ≤ n by omega)
  omega

private lemma pairIdx_inj {i1 j1 i2 j2 : Nat} (h1 : i1 < j1) (h2 : i2 < j2)
    (heq : pairIdx i1 j1 = pairIdx i2 j2) : i1 = i2 ∧ j1 = j2 := by
  by_cases hj : j1 = j2
  · subst hj
    unfold pairIdx at heq
    exact ⟨by omega, rfl⟩
  · exfalso
    by_cases hlt : j1 < j2
    · have hlt' := pairIdx_lt h1 hlt
      unfold pairIdx at hlt' heq
      omega
    · have hgt : j2 < j1 := by omega
      have hlt' := pairIdx_lt h2 hgt
      unfold pairIdx at hlt' heq
      omega

private lemma pairIdx_surj (n : Nat) : ∀ e, e < n * (n - 1) / 2 →
    ∃ i j, i < j ∧ j < n ∧ pairIdx i j = e := by
  induction n with
  | zero => intro e he; simp at he
  | succ m ih =>
    intro e he
    have htr : (m + 1) * m / 2 = m * (m - 1) / 2 + m := tri_succ m
    rw [Nat.add_sub_cancel, htr] at he
    by_cases hlt : e < m * (m - 1) / 2
    · obtain ⟨i, j, hij, hjm, hpi⟩ := ih e hlt
      exact ⟨i, j, hij, by omega, hpi⟩
    · refine ⟨e - m * (m - 1) / 2, m, by omega, by omega, ?_⟩
      unfold pairIdx; omega

private def digit {t : Nat} (c : Fin (3 ^ t)) (k : Fin t) : Fin 3 :=
  ⟨(c.val / 3 ^ k.val) % 3, Nat.mod_lt _ (by omega)⟩

private def ofDigits : ∀ t : Nat, (Fin t → Fin 3) → Fin (3 ^ t)
  | 0, _ => ⟨0, by decide⟩
  | t + 1, d =>
    let rest := ofDigits t (fun k => d k.succ)
    ⟨(d 0).val + 3 * rest.val, by
      have h1 := (d 0).isLt
      have h2 := rest.isLt
      have h3 : 3 ^ (t + 1) = 3 * 3 ^ t := by
        rw [Nat.pow_succ, Nat.mul_comm]
      omega⟩

private lemma digit_ofDigits : ∀ (t : Nat) (d : Fin t → Fin 3) (k : Fin t),
    digit (ofDigits t d) k = d k
  | 0, _, k => Fin.elim0 k
  | t + 1, d, ⟨0, _⟩ => by
    apply Fin.ext
    change ((d 0).val + 3 * (ofDigits t (fun j => d j.succ)).val) / 1 % 3 = (d 0).val
    have h0 := (d 0).isLt
    omega
  | t + 1, d, ⟨k + 1, hk⟩ => by
    have ih := digit_ofDigits t (fun j => d j.succ) ⟨k, by omega⟩
    apply Fin.ext
    have h0 := (d 0).isLt
    have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    change (((d 0).val + 3 * (ofDigits t (fun j => d j.succ)).val) / 3 ^ (k + 1)) % 3 =
      (d ⟨k + 1, hk⟩).val
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have hdiv : ((d 0).val + 3 * (ofDigits t (fun j => d j.succ)).val) / 3 =
        (ofDigits t (fun j => d j.succ)).val := by omega
    rw [hdiv]
    exact congrArg Fin.val ih

private lemma eq_of_digits_eq : ∀ {t : Nat} {a b : Fin (3 ^ t)},
    (∀ k : Fin t, digit a k = digit b k) → a = b
  | 0, a, b, _ => by
    apply Fin.ext
    have ha := a.isLt; have hb := b.isLt; simp at ha hb; omega
  | t + 1, a, b, h => by
    have h0 : a.val % 3 = b.val % 3 := by
      have := congrArg Fin.val (h ⟨0, by omega⟩)
      simpa [digit] using this
    have hpow : 3 ^ (t + 1) = 3 * 3 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
    let a' : Fin (3 ^ t) := ⟨a.val / 3, by have := a.isLt; omega⟩
    let b' : Fin (3 ^ t) := ⟨b.val / 3, by have := b.isLt; omega⟩
    have hsub : ∀ k : Fin t, digit a' k = digit b' k := by
      intro k
      have hk := congrArg Fin.val (h ⟨k.val + 1, by omega⟩)
      apply Fin.ext
      change (a.val / 3 / 3 ^ k.val) % 3 = (b.val / 3 / 3 ^ k.val) % 3
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
      have hp : 3 * 3 ^ k.val = 3 ^ (k.val + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hp]
      exact hk
    have hdiv : a.val / 3 = b.val / 3 := congrArg Fin.val (eq_of_digits_eq hsub)
    apply Fin.ext; omega

private def mainV (t i k : Nat) : Nat := i * t + k
private def privV (t q e k off : Nat) : Nat := q * t + (e * t + k) * G_SIZE + off

private lemma mainV_lt {t q i k : Nat} (hi : i < q) (hk : k < t) : mainV t i k < q * t := by
  unfold mainV
  have h1 : i * t + t ≤ q * t := by
    have : (i + 1) * t ≤ q * t := Nat.mul_le_mul_right t (by omega)
    simpa [Nat.add_mul] using this
  omega

private lemma privV_ge {t q e k off : Nat} : q * t ≤ privV t q e k off := by
  unfold privV; omega

private lemma privV_lt {t q e k off : Nat} (he : e < q * (q - 1) / 2) (hk : k < t)
    (hoff : off < G_SIZE) : privV t q e k off < q * t + q * (q - 1) / 2 * t * G_SIZE := by
  unfold privV
  have h1 : e * t + k < q * (q - 1) / 2 * t := by
    have : (e + 1) * t ≤ q * (q - 1) / 2 * t := Nat.mul_le_mul_right t (by omega)
    have : e * t + t ≤ q * (q - 1) / 2 * t := by simpa [Nat.add_mul] using this
    omega
  have h2 : (e * t + k + 1) * G_SIZE ≤ q * (q - 1) / 2 * t * G_SIZE :=
    Nat.mul_le_mul_right G_SIZE (by omega)
  have h3 : (e * t + k) * G_SIZE + G_SIZE ≤ q * (q - 1) / 2 * t * G_SIZE := by
    simpa [Nat.add_mul] using h2
  omega

private lemma privV_block {t q e k off : Nat} (hk : k < t) (hoff : off < G_SIZE) :
    (privV t q e k off - q * t) / (t * G_SIZE) = e := by
  unfold privV
  have h1 : q * t + (e * t + k) * G_SIZE + off - q * t = e * (t * G_SIZE) + (k * G_SIZE + off) := by
    have : (e * t + k) * G_SIZE = e * (t * G_SIZE) + k * G_SIZE := by
      rw [Nat.add_mul, Nat.mul_assoc]
    omega
  rw [h1]
  have h2 : k * G_SIZE + off < t * G_SIZE := by
    have : (k + 1) * G_SIZE ≤ t * G_SIZE := Nat.mul_le_mul_right G_SIZE (by omega)
    have : k * G_SIZE + G_SIZE ≤ t * G_SIZE := by simpa [Nat.add_mul] using this
    omega
  have hpos : 0 < t * G_SIZE := Nat.mul_pos (by omega) (by decide)
  rw [Nat.mul_comm e (t * G_SIZE), Nat.mul_add_div hpos, Nat.div_eq_of_lt h2, Nat.add_zero]

private lemma privV_inj {t q e1 k1 off1 e2 k2 off2 : Nat}
    (hk1 : k1 < t) (hoff1 : off1 < G_SIZE) (hk2 : k2 < t) (hoff2 : off2 < G_SIZE)
    (heq : privV t q e1 k1 off1 = privV t q e2 k2 off2) :
    e1 = e2 ∧ k1 = k2 ∧ off1 = off2 := by
  have he : e1 = e2 := by
    have h1 := privV_block (q := q) (e := e1) hk1 hoff1
    have h2 := privV_block (q := q) (e := e2) hk2 hoff2
    rw [heq] at h1; rw [← h1, h2]
  subst he
  unfold privV at heq
  have hsub : (e1 * t + k1) * G_SIZE + off1 = (e1 * t + k2) * G_SIZE + off2 := by omega
  have hdiv : e1 * t + k1 = e1 * t + k2 := by
    have h1 : ((e1 * t + k1) * G_SIZE + off1) / G_SIZE = e1 * t + k1 := by
      rw [Nat.mul_comm _ G_SIZE, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hoff1, Nat.add_zero]
    have h2 : ((e1 * t + k2) * G_SIZE + off2) / G_SIZE = e1 * t + k2 := by
      rw [Nat.mul_comm _ G_SIZE, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hoff2, Nat.add_zero]
    rw [hsub] at h1; rw [← h1, h2]
  have hk : k1 = k2 := by omega
  subst hk
  exact ⟨rfl, rfl, by omega⟩

private def isOREdge (x y z p qv u v : Nat) : Prop :=
  (u = x ∧ v = p) ∨ (u = y ∧ v = qv) ∨ (u = p ∧ v = qv) ∨ (u = p ∧ v = z) ∨ (u = qv ∧ v = z)

private def isForbid2Edge (t0 target w qv u v : Nat) : Prop :=
  (u = w ∧ v = qv) ∨ (u = t0 ∧ v = qv) ∨ (u = target ∧ v = qv)

private def isForbid0Edge (t0 t1 target w uv qv u v : Nat) : Prop :=
  (u = w ∧ v = uv) ∨ (u = t0 ∧ v = uv) ∨ (u = uv ∧ v = qv) ∨ (u = t1 ∧ v = qv) ∨ (u = target ∧ v = qv)

private def isForbid1Edge (t0 t1 t2 target w pv rv qv u v : Nat) : Prop :=
  (u = w ∧ v = pv) ∨ (u = t2 ∧ v = pv) ∨
  (u = pv ∧ v = rv) ∨ (u = t1 ∧ v = rv) ∨
  (u = rv ∧ v = qv) ∨ (u = t0 ∧ v = qv) ∨ (u = target ∧ v = qv)

private def gadgetDir (t q e i j u v : Nat) : Prop :=
  let V := privV t q e
  let T0 := V 0 0
  let T1 := V 0 1
  let T2 := V 0 2
  ((u = T0 ∧ v = T1) ∨ (u = T0 ∧ v = T2) ∨ (u = T1 ∧ v = T2)) ∨
  (u = V (t - 1) 3 ∧ v = T0) ∨
  ∃ k, k < t ∧
    let A := mainV t i k
    let B := mainV t j k
    let Sin := if k = 0 then T0 else V (k - 1) 3
    let Sout := V k 3
    let W0 := V k 4
    let W1 := V k 5
    let W2 := V k 6
    let M1 := V k 7
    let M2 := V k 8
    ((u = Sout ∧ v = T2) ∨ (u = W0 ∧ v = T2) ∨ (u = W1 ∧ v = T2) ∨
     (u = W2 ∧ v = T2) ∨ (u = M1 ∧ v = T2) ∨ (u = M2 ∧ v = T2)) ∨
    isOREdge Sin W0 M1 (V k 9) (V k 10) u v ∨
    isOREdge M1 W1 M2 (V k 11) (V k 12) u v ∨
    isOREdge M2 W2 Sout (V k 13) (V k 14) u v ∨

    isForbid2Edge T0 A W0 (V k 15) u v ∨
    isForbid1Edge T0 T1 T2 A W0 (V k 16) (V k 17) (V k 18) u v ∨
    isForbid0Edge T0 T1 B W0 (V k 19) (V k 20) u v ∨

    isForbid2Edge T0 A W1 (V k 21) u v ∨
    isForbid0Edge T0 T1 A W1 (V k 22) (V k 23) u v ∨
    isForbid1Edge T0 T1 T2 B W1 (V k 24) (V k 25) (V k 26) u v ∨

    isForbid0Edge T0 T1 A W2 (V k 27) (V k 28) u v ∨
    isForbid1Edge T0 T1 T2 A W2 (V k 29) (V k 30) (V k 31) u v ∨
    isForbid2Edge T0 B W2 (V k 32) u v

private def gadgetSym (t q e i j u v : Nat) : Prop :=
  gadgetDir t q e i j u v ∨ gadgetDir t q e i j v u

private def edgeE (t q e u v : Nat) : Prop :=
  ∃ i j, i < j ∧ j < q ∧ pairIdx i j = e ∧ gadgetSym t q e i j u v

private lemma gadgetDir_owner {t q e i j u v : Nat} (ht : 1 ≤ t) (hij : i < j) (hj : j < q)
    (h : gadgetDir t q e i j u v) :
    (q * t ≤ u ∧ (u - q * t) / (t * G_SIZE) = e ∨ u < q * t) ∧
    (q * t ≤ v ∧ (v - q * t) / (t * G_SIZE) = e) ∧
    (q * t ≤ max u v ∧ (max u v - q * t) / (t * G_SIZE) = e) := by
  have hpv : ∀ k off, k < t → off < G_SIZE →
      q * t ≤ privV t q e k off ∧ (privV t q e k off - q * t) / (t * G_SIZE) = e :=
    fun k off hk hoff => ⟨privV_ge, privV_block hk hoff⟩
  have hsub : (q * t ≤ u ∧ (u - q * t) / (t * G_SIZE) = e ∨ u < q * t) ∧
      (q * t ≤ v ∧ (v - q * t) / (t * G_SIZE) = e) := by
    unfold gadgetDir at h
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨k, hk, hbody⟩
    · exact ⟨Or.inl (hpv 0 0 (by omega) (by decide)), hpv 0 1 (by omega) (by decide)⟩
    · exact ⟨Or.inl (hpv 0 0 (by omega) (by decide)), hpv 0 2 (by omega) (by decide)⟩
    · exact ⟨Or.inl (hpv 0 1 (by omega) (by decide)), hpv 0 2 (by omega) (by decide)⟩
    · exact ⟨Or.inl (hpv (t - 1) 3 (by omega) (by decide)), hpv 0 0 (by omega) (by decide)⟩
    · have hSin : q * t ≤ (if k = 0 then privV t q e 0 0 else privV t q e (k - 1) 3) ∧
          ((if k = 0 then privV t q e 0 0 else privV t q e (k - 1) 3) - q * t) / (t * G_SIZE) = e := by
        split_ifs with hk0
        · exact hpv 0 0 (by omega) (by decide)
        · exact hpv (k - 1) 3 (by omega) (by decide)
      have hA : mainV t i k < q * t := mainV_lt (by omega) hk
      have hB : mainV t j k < q * t := mainV_lt hj hk
      rcases hbody with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        hOR0 | hOR1 | hOR2 | hF0a | hF0b | hF0c | hF1a | hF1b | hF1c | hF2a | hF2b | hF2c
      · exact ⟨Or.inl (hpv k 3 hk (by decide)), hpv 0 2 (by omega) (by decide)⟩
      · exact ⟨Or.inl (hpv k 4 hk (by decide)), hpv 0 2 (by omega) (by decide)⟩
      · exact ⟨Or.inl (hpv k 5 hk (by decide)), hpv 0 2 (by omega) (by decide)⟩
      · exact ⟨Or.inl (hpv k 6 hk (by decide)), hpv 0 2 (by omega) (by decide)⟩
      · exact ⟨Or.inl (hpv k 7 hk (by decide)), hpv 0 2 (by omega) (by decide)⟩
      · exact ⟨Or.inl (hpv k 8 hk (by decide)), hpv 0 2 (by omega) (by decide)⟩
      · rcases hOR0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inl hSin, hpv k 9 hk (by decide)⟩
        · exact ⟨Or.inl (hpv k 4 hk (by decide)), hpv k 10 hk (by decide)⟩
        · exact ⟨Or.inl (hpv k 9 hk (by decide)), hpv k 10 hk (by decide)⟩
        · exact ⟨Or.inl (hpv k 9 hk (by decide)), hpv k 7 hk (by decide)⟩
        · exact ⟨Or.inl (hpv k 10 hk (by decide)), hpv k 7 hk (by decide)⟩
      · rcases hOR1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inl (hpv k 7 hk (by decide)), hpv k 11 hk (by decide)⟩
        · exact ⟨Or.inl (hpv k 5 hk (by decide)), hpv k 12 hk (by decide)⟩
        · exact ⟨Or.inl (hpv k 11 hk (by decide)), hpv k 12 hk (by decide)⟩
        · exact ⟨Or.inl (hpv k 11 hk (by decide)), hpv k 8 hk (by decide)⟩
        · exact ⟨Or.inl (hpv k 12 hk (by decide)), hpv k 8 hk (by decide)⟩
      · rcases hOR2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inl (hpv k 8 hk (by decide)), hpv k 13 hk (by decide)⟩
        · exact ⟨Or.inl (hpv k 6 hk (by decide)), hpv k 14 hk (by decide)⟩
        · exact ⟨Or.inl (hpv k 13 hk (by decide)), hpv k 14 hk (by decide)⟩
        · exact ⟨Or.inl (hpv k 13 hk (by decide)), hpv k 3 hk (by decide)⟩
        · exact ⟨Or.inl (hpv k 14 hk (by decide)), hpv k 3 hk (by decide)⟩
      · rcases hF0a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inl (hpv k 4 hk (by decide)), hpv k 15 hk (by decide)⟩
        · exact ⟨Or.inl (hpv 0 0 (by omega) (by decide)), hpv k 15 hk (by decide)⟩
        · exact ⟨Or.inr hA, hpv k 15 hk (by decide)⟩
      · rcases hF0b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inl (hpv k 4 hk (by decide)), hpv k 16 hk (by decide)⟩
        · exact ⟨Or.inl (hpv 0 2 (by omega) (by decide)), hpv k 16 hk (by decide)⟩
        · exact ⟨Or.inl (hpv k 16 hk (by decide)), hpv k 17 hk (by decide)⟩
        · exact ⟨Or.inl (hpv 0 1 (by omega) (by decide)), hpv k 17 hk (by decide)⟩
        · exact ⟨Or.inl (hpv k 17 hk (by decide)), hpv k 18 hk (by decide)⟩
        · exact ⟨Or.inl (hpv 0 0 (by omega) (by decide)), hpv k 18 hk (by decide)⟩
        · exact ⟨Or.inr hA, hpv k 18 hk (by decide)⟩
      · rcases hF0c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inl (hpv k 4 hk (by decide)), hpv k 19 hk (by decide)⟩
        · exact ⟨Or.inl (hpv 0 0 (by omega) (by decide)), hpv k 19 hk (by decide)⟩
        · exact ⟨Or.inl (hpv k 19 hk (by decide)), hpv k 20 hk (by decide)⟩
        · exact ⟨Or.inl (hpv 0 1 (by omega) (by decide)), hpv k 20 hk (by decide)⟩
        · exact ⟨Or.inr hB, hpv k 20 hk (by decide)⟩
      · rcases hF1a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inl (hpv k 5 hk (by decide)), hpv k 21 hk (by decide)⟩
        · exact ⟨Or.inl (hpv 0 0 (by omega) (by decide)), hpv k 21 hk (by decide)⟩
        · exact ⟨Or.inr hA, hpv k 21 hk (by decide)⟩
      · rcases hF1b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inl (hpv k 5 hk (by decide)), hpv k 22 hk (by decide)⟩
        · exact ⟨Or.inl (hpv 0 0 (by omega) (by decide)), hpv k 22 hk (by decide)⟩
        · exact ⟨Or.inl (hpv k 22 hk (by decide)), hpv k 23 hk (by decide)⟩
        · exact ⟨Or.inl (hpv 0 1 (by omega) (by decide)), hpv k 23 hk (by decide)⟩
        · exact ⟨Or.inr hA, hpv k 23 hk (by decide)⟩
      · rcases hF1c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inl (hpv k 5 hk (by decide)), hpv k 24 hk (by decide)⟩
        · exact ⟨Or.inl (hpv 0 2 (by omega) (by decide)), hpv k 24 hk (by decide)⟩
        · exact ⟨Or.inl (hpv k 24 hk (by decide)), hpv k 25 hk (by decide)⟩
        · exact ⟨Or.inl (hpv 0 1 (by omega) (by decide)), hpv k 25 hk (by decide)⟩
        · exact ⟨Or.inl (hpv k 25 hk (by decide)), hpv k 26 hk (by decide)⟩
        · exact ⟨Or.inl (hpv 0 0 (by omega) (by decide)), hpv k 26 hk (by decide)⟩
        · exact ⟨Or.inr hB, hpv k 26 hk (by decide)⟩
      · rcases hF2a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inl (hpv k 6 hk (by decide)), hpv k 27 hk (by decide)⟩
        · exact ⟨Or.inl (hpv 0 0 (by omega) (by decide)), hpv k 27 hk (by decide)⟩
        · exact ⟨Or.inl (hpv k 27 hk (by decide)), hpv k 28 hk (by decide)⟩
        · exact ⟨Or.inl (hpv 0 1 (by omega) (by decide)), hpv k 28 hk (by decide)⟩
        · exact ⟨Or.inr hA, hpv k 28 hk (by decide)⟩
      · rcases hF2b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inl (hpv k 6 hk (by decide)), hpv k 29 hk (by decide)⟩
        · exact ⟨Or.inl (hpv 0 2 (by omega) (by decide)), hpv k 29 hk (by decide)⟩
        · exact ⟨Or.inl (hpv k 29 hk (by decide)), hpv k 30 hk (by decide)⟩
        · exact ⟨Or.inl (hpv 0 1 (by omega) (by decide)), hpv k 30 hk (by decide)⟩
        · exact ⟨Or.inl (hpv k 30 hk (by decide)), hpv k 31 hk (by decide)⟩
        · exact ⟨Or.inl (hpv 0 0 (by omega) (by decide)), hpv k 31 hk (by decide)⟩
        · exact ⟨Or.inr hA, hpv k 31 hk (by decide)⟩
      · rcases hF2c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inl (hpv k 6 hk (by decide)), hpv k 32 hk (by decide)⟩
        · exact ⟨Or.inl (hpv 0 0 (by omega) (by decide)), hpv k 32 hk (by decide)⟩
        · exact ⟨Or.inr hB, hpv k 32 hk (by decide)⟩
  refine ⟨hsub.1, hsub.2, ?_⟩
  rcases hsub with ⟨hu | hu, hv⟩
  · by_cases huv : u ≤ v
    · rw [Nat.max_eq_right huv]; exact hv
    · rw [Nat.max_eq_left (by omega)]; exact hu
  · rw [Nat.max_eq_right (by omega)]; exact hv

private lemma edgeE_owner {t q e u v : Nat} (ht : 1 ≤ t) (huv : u < v) (h : edgeE t q e u v) :
    q * t ≤ v ∧ (v - q * t) / (t * G_SIZE) = e := by
  rcases h with ⟨i, j, hij, hj, _, hdir | hdir⟩
  · have hown := (gadgetDir_owner ht hij hj hdir).2.2
    rw [Nat.max_eq_right (by omega)] at hown; exact hown
  · have hown := (gadgetDir_owner ht hij hj hdir).2.2
    rw [Nat.max_eq_left (by omega)] at hown; exact hown

private lemma edgeE_unique {t q e1 e2 u v : Nat} (ht : 1 ≤ t) (huv : u < v)
    (h1 : edgeE t q e1 u v) (h2 : edgeE t q e2 u v) : e1 = e2 := by
  have o1 := (edgeE_owner ht huv h1).2
  have o2 := (edgeE_owner ht huv h2).2
  omega

private lemma fin3_third {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : Fin 3) (hx1 : x ≠ a) (hx2 : x ≠ b) : x = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> simp_all

private lemma or_sound {c0 c1 c2 x y z p qv : Fin 3}
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2)
    (hx : x = c0) (hy : y = c0) (hz2 : z ≠ c2)
    (hxp : x ≠ p) (hyq : y ≠ qv) (hpq : p ≠ qv) (hpz : p ≠ z) (hqz : qv ≠ z) : z = c0 := by
  subst hx; subst hy
  by_cases hp1 : p = c1
  · have hq2 : qv = c2 := fin3_third h01 h02 h12 qv hyq.symm (hp1 ▸ hpq).symm
    exact fin3_third h12 h01.symm h02.symm z (hp1 ▸ hpz).symm (hq2 ▸ hqz).symm
  · have hp2 : p = c2 := fin3_third h01 h02 h12 p hxp.symm hp1
    have hq1 : qv = c1 := fin3_third h02 h01 h12.symm qv hyq.symm (hp2 ▸ hpq).symm
    exact fin3_third h12 h01.symm h02.symm z (hq1 ▸ hqz).symm (hp2 ▸ hpz).symm

private lemma forbid2_sound {c0 c1 c2 a w qv : Fin 3}
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2)
    (hw : w = c1) (hwq : w ≠ qv) (h0q : c0 ≠ qv) (haq : a ≠ qv) : a ≠ c2 := by
  have hq : qv = c2 := fin3_third h01 h02 h12 qv h0q.symm (hw ▸ hwq).symm
  rw [← hq]; exact haq

private lemma forbid0_sound {c0 c1 c2 a w uv qv : Fin 3}
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2)
    (hw : w = c1) (hwu : w ≠ uv) (h0u : c0 ≠ uv) (huq : uv ≠ qv) (h1q : c1 ≠ qv) (haq : a ≠ qv) :
    a ≠ c0 := by
  have hu : uv = c2 := fin3_third h01 h02 h12 uv h0u.symm (hw ▸ hwu).symm
  have hq : qv = c0 := fin3_third h12 h01.symm h02.symm qv h1q.symm (hu ▸ huq).symm
  rw [← hq]; exact haq

private lemma forbid1_sound {c0 c1 c2 a w pv rv qv : Fin 3}
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2)
    (hw : w = c1) (hwp : w ≠ pv) (h2p : c2 ≠ pv)
    (hpr : pv ≠ rv) (h1r : c1 ≠ rv)
    (hrq : rv ≠ qv) (h0q : c0 ≠ qv) (haq : a ≠ qv) : a ≠ c1 := by
  have hp : pv = c0 := fin3_third h12 h01.symm h02.symm pv (hw ▸ hwp).symm h2p.symm
  have hr : rv = c2 := fin3_third h01 h02 h12 rv (hp ▸ hpr).symm h1r.symm
  have hq : qv = c1 := fin3_third h02 h01 h12.symm qv h0q.symm (hr ▸ hrq).symm
  rw [← hq]; exact haq

private def orZ (x y : Fin 3) : Fin 3 := if x = 1 ∨ y = 1 then 1 else 0
private def orP (x y : Fin 3) : Fin 3 := if x = 1 then 0 else if y = 1 then 2 else 1
private def orQ (x y : Fin 3) : Fin 3 := if x = 1 then 2 else if y = 1 then 0 else 2

private lemma or_complete {x y : Fin 3} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    (orZ x y = 0 ∨ orZ x y = 1) ∧
    x ≠ orP x y ∧ y ≠ orQ x y ∧ orP x y ≠ orQ x y ∧
    orP x y ≠ orZ x y ∧ orQ x y ≠ orZ x y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

private def f2Q (a w : Fin 3) : Fin 3 := if w = 1 then 2 else if a = 1 then 2 else 1

private lemma f2_complete {a w : Fin 3} (hw : w = 0 ∨ w = 1) (h : w = 1 → a ≠ 2) :
    w ≠ f2Q a w ∧ (0 : Fin 3) ≠ f2Q a w ∧ a ≠ f2Q a w := by
  rcases hw with rfl | rfl <;> fin_cases a <;> simp_all [f2Q]

private def f0U (w : Fin 3) : Fin 3 := if w = 1 then 2 else 1
private def f0Q (a w : Fin 3) : Fin 3 := if w = 1 then 0 else if a = 0 then 2 else 0

private lemma f0_complete {a w : Fin 3} (hw : w = 0 ∨ w = 1) (h : w = 1 → a ≠ 0) :
    w ≠ f0U w ∧ (0 : Fin 3) ≠ f0U w ∧ f0U w ≠ f0Q a w ∧ (1 : Fin 3) ≠ f0Q a w ∧ a ≠ f0Q a w := by
  rcases hw with rfl | rfl <;> fin_cases a <;> simp_all [f0U, f0Q]

private def f1P (w : Fin 3) : Fin 3 := if w = 1 then 0 else 1
private def f1R (w : Fin 3) : Fin 3 := if w = 1 then 2 else 0
private def f1Q (a w : Fin 3) : Fin 3 := if w = 1 then 1 else if a = 1 then 2 else 1

private lemma f1_complete {a w : Fin 3} (hw : w = 0 ∨ w = 1) (h : w = 1 → a ≠ 1) :
    w ≠ f1P w ∧ (2 : Fin 3) ≠ f1P w ∧
    f1P w ≠ f1R w ∧ (1 : Fin 3) ≠ f1R w ∧
    f1R w ≠ f1Q a w ∧ (0 : Fin 3) ≠ f1Q a w ∧ a ≠ f1Q a w := by
  rcases hw with rfl | rfl <;> fin_cases a <;> simp_all [f1P, f1R, f1Q]

private lemma list_ofFn_getD {n : Nat} (f : Fin n → Bool) (r : Nat) (hr : r < n) :
    (List.ofFn f).getD r false = f ⟨r, hr⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hr]

private def hasDiff (t : Nat) (a b : Nat → Fin 3) (k : Nat) : Bool :=
  (List.range (k + 1)).any (fun m => decide (a m ≠ b m))

private lemma hasDiff_zero (t : Nat) (a b : Nat → Fin 3) :
    hasDiff t a b 0 = decide (a 0 ≠ b 0) := by
  unfold hasDiff; simp

private lemma hasDiff_succ (t : Nat) (a b : Nat → Fin 3) (k : Nat) :
    hasDiff t a b (k + 1) = (hasDiff t a b k || decide (a (k + 1) ≠ b (k + 1))) := by
  unfold hasDiff
  rw [List.range_succ, List.any_append]
  simp

private lemma hasDiff_eq_true_iff (t : Nat) (a b : Nat → Fin 3) (k : Nat) :
    hasDiff t a b k = true ↔ ∃ m, m ≤ k ∧ a m ≠ b m := by
  unfold hasDiff
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨m, hm, hne⟩; exact ⟨m, by omega, hne⟩
  · rintro ⟨m, hm, hne⟩; exact ⟨m, by omega, hne⟩

private def blockCol (a b : Nat → Fin 3) (k off : Nat) : Fin 3 :=
  let ak := a k
  let bk := b k
  let sin : Fin 3 := if k = 0 then 0 else if hasDiff 0 a b (k - 1) then 1 else 0
  let w0 : Fin 3 := if ak = 0 ∧ bk ≠ 0 then 1 else 0
  let w1 : Fin 3 := if ak = 1 ∧ bk ≠ 1 then 1 else 0
  let w2 : Fin 3 := if ak = 2 ∧ bk ≠ 2 then 1 else 0
  let m1 := orZ sin w0
  let m2 := orZ m1 w1
  let sout := orZ m2 w2
  match off with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => sout
  | 4 => w0
  | 5 => w1
  | 6 => w2
  | 7 => m1
  | 8 => m2
  | 9 => orP sin w0
  | 10 => orQ sin w0
  | 11 => orP m1 w1
  | 12 => orQ m1 w1
  | 13 => orP m2 w2
  | 14 => orQ m2 w2
  | 15 => f2Q ak w0
  | 16 => f1P w0
  | 17 => f1R w0
  | 18 => f1Q ak w0
  | 19 => f0U w0
  | 20 => f0Q bk w0
  | 21 => f2Q ak w1
  | 22 => f0U w1
  | 23 => f0Q ak w1
  | 24 => f1P w1
  | 25 => f1R w1
  | 26 => f1Q bk w1
  | 27 => f0U w2
  | 28 => f0Q ak w2
  | 29 => f1P w2
  | 30 => f1R w2
  | 31 => f1Q ak w2
  | 32 => f2Q bk w2
  | _ => 0

private lemma blockCol_sout (a b : Nat → Fin 3) (k : Nat) :
    blockCol a b k 3 = if hasDiff 0 a b k then 1 else 0 := by
  dsimp only [blockCol]
  have hcur : (a k ≠ b k) ↔ ((a k = 0 ∧ b k ≠ 0) ∨ (a k = 1 ∧ b k ≠ 1) ∨ (a k = 2 ∧ b k ≠ 2)) := by
    generalize a k = x; generalize b k = y
    fin_cases x <;> fin_cases y <;> simp
  cases k with
  | zero =>
    rw [hasDiff_zero]
    dsimp only [orZ]
    by_cases hne : a 0 = b 0
    · have h0 : ¬ (a 0 = 0 ∧ b 0 ≠ 0) := by omega
      have h1 : ¬ (a 0 = 1 ∧ b 0 ≠ 1) := by omega
      have h2 : ¬ (a 0 = 2 ∧ b 0 ≠ 2) := by omega
      simp [hne, h0, h1, h2]
    · have hor := hcur.mp hne
      rcases hor with h0 | h1 | h2
      · simp [h0.1, h0.2, Ne.symm h0.2]
      · simp [h1.1, h1.2, Ne.symm h1.2]
      · simp [h2.1, h2.2, Ne.symm h2.2]
  | succ m =>
    rw [hasDiff_succ]
    simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte]
    dsimp only [orZ]
    cases hd : hasDiff 0 a b m
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      by_cases hne : a (m + 1) = b (m + 1)
      · have h0 : ¬ (a (m + 1) = 0 ∧ b (m + 1) ≠ 0) := by omega
        have h1 : ¬ (a (m + 1) = 1 ∧ b (m + 1) ≠ 1) := by omega
        have h2 : ¬ (a (m + 1) = 2 ∧ b (m + 1) ≠ 2) := by omega
        simp [hne, h0, h1, h2]
      · have hor := hcur.mp hne
        rcases hor with h0 | h1 | h2
        · simp [h0.1, h0.2, Ne.symm h0.2]
        · simp [h1.1, h1.2, Ne.symm h1.2]
        · simp [h2.1, h2.2, Ne.symm h2.2]
    · simp

private lemma main_171464 : ∀ t q : Nat, 1 ≤ t →
    let N := q * t + q * (q - 1) / 2 * t * G_SIZE
    ∃ pr : Fin (N * (N - 1) / 2) → Fin (q * (q - 1) / 2 + 2),
      ∀ x : Fin (q * (q - 1) / 2) → Bool,
        let y : Fin (N * (N - 1) / 2) → Bool := fun r =>
          if h : (pr r : Nat) < q * (q - 1) / 2 then x ⟨(pr r : Nat), h⟩
          else decide ((pr r : Nat) = q * (q - 1) / 2 + 1)
        (¬ (∃ col : Fin q → Fin (3 ^ t), ∀ i j : Fin q, (i : Nat) < (j : Nat) →
            (List.ofFn x).getD ((j : Nat) * ((j : Nat) - 1) / 2 + (i : Nat)) false = true → col i ≠ col j)) ↔
        (¬ (∃ col : Fin N → Fin 3, ∀ i j : Fin N, (i : Nat) < (j : Nat) →
            (List.ofFn y).getD ((j : Nat) * ((j : Nat) - 1) / 2 + (i : Nat)) false = true → col i ≠ col j)) := by
  classical
  intro t q ht
  dsimp only
  let E := q * (q - 1) / 2
  let N := q * t + E * t * G_SIZE

  let pr : Fin (N * (N - 1) / 2) → Fin (E + 2) := fun r =>
    if h : ∃ u v : Nat, u < v ∧ v < N ∧ pairIdx u v = r.val ∧ ∃ e, e < E ∧ edgeE t q e u v then
      let u := Classical.choose h
      let h1 := Classical.choose_spec h
      let v := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let e := Classical.choose h2.2.2.2
      let he := Classical.choose_spec h2.2.2.2
      ⟨e, by omega⟩
    else
      ⟨E, by omega⟩
  refine ⟨pr, fun x => ?_⟩
  let y : Fin (N * (N - 1) / 2) → Bool := fun r =>
    if h : (pr r : Nat) < E then x ⟨(pr r : Nat), h⟩
    else decide ((pr r : Nat) = E + 1)

  have hy_char : ∀ (u v : Fin N) (huv : u.val < v.val),
      (y ⟨pairIdx u.val v.val, pairIdx_lt huv v.isLt⟩ = true ↔
        ∃ e : Fin E, x e = true ∧ edgeE t q e.val u.val v.val) := by
    intro u v huv
    let r : Fin (N * (N - 1) / 2) := ⟨pairIdx u.val v.val, pairIdx_lt huv v.isLt⟩
    change (y r = true ↔ _)
    by_cases hex : ∃ e, e < E ∧ edgeE t q e u.val v.val
    · have hpr_ex : ∃ u' v' : Nat, u' < v' ∧ v' < N ∧ pairIdx u' v' = r.val ∧
          ∃ e, e < E ∧ edgeE t q e u' v' := ⟨u.val, v.val, huv, v.isLt, rfl, hex⟩
      have hpr_eq : ∀ e, e < E → edgeE t q e u.val v.val → (pr r : Nat) = e := by
        intro e he hedge
        dsimp only [pr]
        rw [dif_pos hpr_ex]
        set u' := Classical.choose hpr_ex
        set h1 := Classical.choose_spec hpr_ex
        set v' := Classical.choose h1
        set h2 := Classical.choose_spec h1
        set e' := Classical.choose h2.2.2.2
        set he' := Classical.choose_spec h2.2.2.2
        have hp := pairIdx_inj h2.1 huv h2.2.2.1
        have hedge' : edgeE t q e' u.val v.val := by rw [← hp.1, ← hp.2]; exact he'.2
        exact edgeE_unique ht huv hedge' hedge
      obtain ⟨e0, he0, hedge0⟩ := hex
      have hpr0 : (pr r : Nat) = e0 := hpr_eq e0 he0 hedge0
      have hy0 : y r = x ⟨e0, he0⟩ := by
        dsimp only [y]
        rw [dif_pos (by omega)]
        congr 1; apply Fin.ext; exact hpr0
      rw [hy0]
      constructor
      · intro hx; exact ⟨⟨e0, he0⟩, hx, hedge0⟩
      · rintro ⟨e1, hx1, hedge1⟩
        have : e1.val = e0 := edgeE_unique ht huv hedge1 hedge0
        have : e1 = ⟨e0, he0⟩ := Fin.ext this
        rw [← this]; exact hx1
    · have hnot : ¬ ∃ u' v' : Nat, u' < v' ∧ v' < N ∧ pairIdx u' v' = r.val ∧
          ∃ e, e < E ∧ edgeE t q e u' v' := by
        rintro ⟨u', v', huv', _, hpi', e', he', hedge'⟩
        have hp := pairIdx_inj huv' huv hpi'
        rw [hp.1, hp.2] at hedge'
        exact hex ⟨e', he', hedge'⟩
      have hpr_val : (pr r : Nat) = E := by dsimp only [pr]; rw [dif_neg hnot]
      have hy0 : y r = false := by
        dsimp only [y]
        rw [dif_neg (by omega)]
        simp [hpr_val]
      rw [hy0]
      constructor
      · intro h; cases h
      · rintro ⟨e1, _, hedge1⟩; exact absurd ⟨e1.val, e1.isLt, hedge1⟩ hex

  apply not_congr
  constructor
  ·
    rintro ⟨col, hcol⟩

    have hpair : ∀ e : Nat, e < E → ∃ i j : Nat, i < j ∧ j < q ∧ pairIdx i j = e :=
      pairIdx_surj q
    let colN : Fin N → Fin 3 := fun v =>
      if hlt : v.val < q * t then
        let i := v.val / t
        let k := v.val % t
        digit (col ⟨i, (Nat.div_lt_iff_lt_mul (by omega)).2 hlt⟩)
          ⟨k, Nat.mod_lt _ (by omega)⟩
      else
        let blk := (v.val - q * t) / G_SIZE
        let off := (v.val - q * t) % G_SIZE
        let e := blk / t
        let k := blk % t
        if he : e < E then
          if x ⟨e, he⟩ then
            let i := Classical.choose (hpair e he)
            let h1 := Classical.choose_spec (hpair e he)
            let j := Classical.choose h1
            let h2 := Classical.choose_spec h1
            let aFn : Nat → Fin 3 := fun m =>
              if hm : m < t then digit (col ⟨i, by omega⟩) ⟨m, hm⟩ else 0
            let bFn : Nat → Fin 3 := fun m =>
              if hm : m < t then digit (col ⟨j, by omega⟩) ⟨m, hm⟩ else 0
            blockCol aFn bFn k off
          else 0
        else 0
    have hcolN_main : ∀ (i k : Nat) (hi : i < q) (hk : k < t) (hN : mainV t i k < N),
        colN ⟨mainV t i k, hN⟩ = digit (col ⟨i, hi⟩) ⟨k, hk⟩ := by
      intro i k hi hk hN
      have hlt : mainV t i k < q * t := mainV_lt hi hk
      dsimp only [colN]
      rw [dif_pos hlt]
      have hdiv : mainV t i k / t = i := by
        unfold mainV; rw [Nat.mul_comm i t, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero]
      have hmod : mainV t i k % t = k := by
        unfold mainV; rw [Nat.mul_comm i t, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
      congr 1
      · congr 1; apply Fin.ext; exact hdiv
      · apply Fin.ext; exact hmod
    have hcolN_priv : ∀ (e i j k off : Nat) (hij : i < j) (hj : j < q) (hpi : pairIdx i j = e)
        (he : e < E) (hx : x ⟨e, he⟩ = true) (hk : k < t) (hoff : off < G_SIZE)
        (hN : privV t q e k off < N),
        colN ⟨privV t q e k off, hN⟩ =
          blockCol
            (fun m => if hm : m < t then digit (col ⟨i, by omega⟩) ⟨m, hm⟩ else 0)
            (fun m => if hm : m < t then digit (col ⟨j, by omega⟩) ⟨m, hm⟩ else 0)
            k off := by
      intro e i j k off hij hj hpi he hx hk hoff hN
      have hge : ¬ privV t q e k off < q * t := by have := privV_ge (t := t) (q := q) (e := e) (k := k) (off := off); omega
      dsimp only [colN]
      rw [dif_neg hge]
      have hsub : privV t q e k off - q * t = (e * t + k) * G_SIZE + off := by
        unfold privV; omega
      have hblk : (privV t q e k off - q * t) / G_SIZE = e * t + k := by
        rw [hsub, Nat.mul_comm _ G_SIZE, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hoff, Nat.add_zero]
      have hoff' : (privV t q e k off - q * t) % G_SIZE = off := by
        rw [hsub, Nat.mul_comm _ G_SIZE, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]
      have he' : (e * t + k) / t = e := by
        rw [Nat.mul_comm e t, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero]
      have hk' : (e * t + k) % t = k := by
        rw [Nat.mul_comm e t, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
      simp only [hblk, hoff', he', hk', dif_pos he, hx, ↓reduceIte]
      set i' := Classical.choose (hpair e he)
      set h1 := Classical.choose_spec (hpair e he)
      set j' := Classical.choose h1
      set h2 := Classical.choose_spec h1
      obtain ⟨hi', hj'⟩ := pairIdx_inj h2.1 hij (h2.2.2.trans hpi.symm)
      have hf1 : (fun m => if hm : m < t then digit (col ⟨i', by omega⟩) ⟨m, hm⟩ else 0) =
          (fun m => if hm : m < t then digit (col ⟨i, by omega⟩) ⟨m, hm⟩ else 0) := by
        funext m; by_cases hm : m < t
        · simp only [hm, ↓reduceDIte]; exact congrArg (fun x => digit (col x) ⟨m, hm⟩) (Fin.ext hi')
        · simp only [hm, ↓reduceDIte]
      have hf2 : (fun m => if hm : m < t then digit (col ⟨j', by omega⟩) ⟨m, hm⟩ else 0) =
          (fun m => if hm : m < t then digit (col ⟨j, hj⟩) ⟨m, hm⟩ else 0) := by
        funext m; by_cases hm : m < t
        · simp only [hm, ↓reduceDIte]; exact congrArg (fun x => digit (col x) ⟨m, hm⟩) (Fin.ext hj')
        · simp only [hm, ↓reduceDIte]
      rw [hf1, hf2]
    refine ⟨colN, fun u v huv hy => ?_⟩
    have hy' : y ⟨pairIdx u.val v.val, pairIdx_lt huv v.isLt⟩ = true := by
      rw [← list_ofFn_getD y _ (pairIdx_lt huv v.isLt)]; exact hy
    obtain ⟨⟨e, he⟩, hx, i, j, hij, hj, hpi, hsym⟩ := (hy_char u v huv).mp hy'

    have hdir_ne : ∀ (a b : Nat) (ha : a < N) (hb : b < N),
        gadgetDir t q e i j a b → colN ⟨a, ha⟩ ≠ colN ⟨b, hb⟩ := by
      intro a b ha hb hdir
      let aFn : Nat → Fin 3 := fun m => if hm : m < t then digit (col ⟨i, by omega⟩) ⟨m, hm⟩ else 0
      let bFn : Nat → Fin 3 := fun m => if hm : m < t then digit (col ⟨j, by omega⟩) ⟨m, hm⟩ else 0
      have hP : ∀ k off (hk : k < t) (hoff : off < G_SIZE) (hN : privV t q e k off < N),
          colN ⟨privV t q e k off, hN⟩ = blockCol aFn bFn k off :=
        fun k off hk hoff hN => hcolN_priv e i j k off hij hj hpi he hx hk hoff hN
      have hM_i : ∀ k (hk : k < t) (hN : mainV t i k < N), colN ⟨mainV t i k, hN⟩ = aFn k := by
        intro k hk hN; rw [hcolN_main i k (by omega) hk hN]; dsimp only [aFn]; rw [dif_pos hk]
      have hM_j : ∀ k (hk : k < t) (hN : mainV t j k < N), colN ⟨mainV t j k, hN⟩ = bFn k := by
        intro k hk hN; rw [hcolN_main j k hj hk hN]; dsimp only [bFn]; rw [dif_pos hk]
      have hT0 : ∀ hN, colN ⟨privV t q e 0 0, hN⟩ = 0 := fun hN => hP 0 0 (by omega) (by decide) hN
      have hT1 : ∀ hN, colN ⟨privV t q e 0 1, hN⟩ = 1 := fun hN => hP 0 1 (by omega) (by decide) hN
      have hT2 : ∀ hN, colN ⟨privV t q e 0 2, hN⟩ = 2 := fun hN => hP 0 2 (by omega) (by decide) hN
      unfold gadgetDir at hdir
      rcases hdir with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨k, hk, hbody⟩
      · rw [hT0, hT1]; decide
      · rw [hT0, hT2]; decide
      · rw [hT1, hT2]; decide
      ·
        rw [hP (t - 1) 3 (by omega) (by decide), hT0, blockCol_sout]
        have hne_col : col ⟨i, by omega⟩ ≠ col ⟨j, hj⟩ := by
          apply hcol ⟨i, by omega⟩ ⟨j, hj⟩ hij
          have hltE : j * (j - 1) / 2 + i < E := pairIdx_lt hij hj
          rw [list_ofFn_getD x _ hltE]
          have : (⟨j * (j - 1) / 2 + i, hltE⟩ : Fin E) = ⟨e, he⟩ := Fin.ext hpi
          rw [this]; exact hx
        have hex_m : ∃ m : Fin t, digit (col ⟨i, by omega⟩) m ≠ digit (col ⟨j, hj⟩) m := by
          by_contra hall
          apply hne_col; apply eq_of_digits_eq; intro m
          by_contra hne'; exact hall ⟨m, hne'⟩
        obtain ⟨m, hm⟩ := hex_m
        have hhd : hasDiff 0 aFn bFn (t - 1) = true := by
          rw [hasDiff_eq_true_iff]
          refine ⟨m.val, by omega, ?_⟩
          dsimp only [aFn, bFn]; rw [dif_pos m.isLt, dif_pos m.isLt]; exact hm
        rw [hhd]; decide
      ·
        let sin : Fin 3 := if k = 0 then 0 else if hasDiff 0 aFn bFn (k - 1) then 1 else 0
        let w0 : Fin 3 := if aFn k = 0 ∧ bFn k ≠ 0 then 1 else 0
        let w1 : Fin 3 := if aFn k = 1 ∧ bFn k ≠ 1 then 1 else 0
        let w2 : Fin 3 := if aFn k = 2 ∧ bFn k ≠ 2 then 1 else 0
        let m1 := orZ sin w0
        let m2 := orZ m1 w1
        let sout := orZ m2 w2
        have hsin01 : sin = 0 ∨ sin = 1 := by dsimp only [sin]; split_ifs <;> simp
        have hw001 : w0 = 0 ∨ w0 = 1 := by dsimp only [w0]; split_ifs <;> simp
        have hw101 : w1 = 0 ∨ w1 = 1 := by dsimp only [w1]; split_ifs <;> simp
        have hw201 : w2 = 0 ∨ w2 = 1 := by dsimp only [w2]; split_ifs <;> simp
        have hor0 := or_complete hsin01 hw001
        have hor1 := or_complete hor0.1 hw101
        have hor2 := or_complete hor1.1 hw201
        have hSin_col : ∀ hN, colN ⟨if k = 0 then privV t q e 0 0 else privV t q e (k - 1) 3, hN⟩ = sin := by
          intro hN
          by_cases hk0 : k = 0
          · subst hk0; simp only [↓reduceIte, sin]; exact hT0 _
          · simp only [hk0, ↓reduceIte, sin]
            rw [hP (k - 1) 3 (by omega) (by decide), blockCol_sout]
        rcases hbody with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
          hOR0 | hOR1 | hOR2 | hF0a | hF0b | hF0c | hF1a | hF1b | hF1c | hF2a | hF2b | hF2c
        · rw [hP k 3 hk (by decide), hT2]
          change sout ≠ 2
          rcases hor2.1 with h | h <;> rw [show sout = orZ m2 w2 from rfl, h] <;> decide
        · rw [hP k 4 hk (by decide), hT2]; change w0 ≠ 2; rcases hw001 with h | h <;> rw [h] <;> decide
        · rw [hP k 5 hk (by decide), hT2]; change w1 ≠ 2; rcases hw101 with h | h <;> rw [h] <;> decide
        · rw [hP k 6 hk (by decide), hT2]; change w2 ≠ 2; rcases hw201 with h | h <;> rw [h] <;> decide
        · rw [hP k 7 hk (by decide), hT2]
          change m1 ≠ 2
          rcases hor0.1 with h | h <;> rw [show m1 = orZ sin w0 from rfl, h] <;> decide
        · rw [hP k 8 hk (by decide), hT2]
          change m2 ≠ 2
          rcases hor1.1 with h | h <;> rw [show m2 = orZ m1 w1 from rfl, h] <;> decide
        · rcases hOR0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hSin_col, hP k 9 hk (by decide)]; exact hor0.2.1
          · rw [hP k 4 hk (by decide), hP k 10 hk (by decide)]; exact hor0.2.2.1
          · rw [hP k 9 hk (by decide), hP k 10 hk (by decide)]; exact hor0.2.2.2.1
          · rw [hP k 9 hk (by decide), hP k 7 hk (by decide)]; exact hor0.2.2.2.2.1
          · rw [hP k 10 hk (by decide), hP k 7 hk (by decide)]; exact hor0.2.2.2.2.2
        · rcases hOR1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hP k 7 hk (by decide), hP k 11 hk (by decide)]; exact hor1.2.1
          · rw [hP k 5 hk (by decide), hP k 12 hk (by decide)]; exact hor1.2.2.1
          · rw [hP k 11 hk (by decide), hP k 12 hk (by decide)]; exact hor1.2.2.2.1
          · rw [hP k 11 hk (by decide), hP k 8 hk (by decide)]; exact hor1.2.2.2.2.1
          · rw [hP k 12 hk (by decide), hP k 8 hk (by decide)]; exact hor1.2.2.2.2.2
        · rcases hOR2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hP k 8 hk (by decide), hP k 13 hk (by decide)]; exact hor2.2.1
          · rw [hP k 6 hk (by decide), hP k 14 hk (by decide)]; exact hor2.2.2.1
          · rw [hP k 13 hk (by decide), hP k 14 hk (by decide)]; exact hor2.2.2.2.1
          · rw [hP k 13 hk (by decide), hP k 3 hk (by decide)]; exact hor2.2.2.2.2.1
          · rw [hP k 14 hk (by decide), hP k 3 hk (by decide)]; exact hor2.2.2.2.2.2
        ·
          have hc := f2_complete hw001 (a := aFn k) (by dsimp only [w0]; split_ifs with h <;> simp [h])
          rcases hF0a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hP k 4 hk (by decide), hP k 15 hk (by decide)]; exact hc.1
          · rw [hT0, hP k 15 hk (by decide)]; exact hc.2.1
          · rw [hM_i k hk, hP k 15 hk (by decide)]; exact hc.2.2
        ·
          have hc := f1_complete hw001 (a := aFn k) (by dsimp only [w0]; split_ifs with h <;> simp [h])
          rcases hF0b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hP k 4 hk (by decide), hP k 16 hk (by decide)]; exact hc.1
          · rw [hT2, hP k 16 hk (by decide)]; exact hc.2.1
          · rw [hP k 16 hk (by decide), hP k 17 hk (by decide)]; exact hc.2.2.1
          · rw [hT1, hP k 17 hk (by decide)]; exact hc.2.2.2.1
          · rw [hP k 17 hk (by decide), hP k 18 hk (by decide)]; exact hc.2.2.2.2.1
          · rw [hT0, hP k 18 hk (by decide)]; exact hc.2.2.2.2.2.1
          · rw [hM_i k hk, hP k 18 hk (by decide)]; exact hc.2.2.2.2.2.2
        ·
          have hc := f0_complete hw001 (a := bFn k) (by dsimp only [w0]; split_ifs with h <;> simp [h])
          rcases hF0c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hP k 4 hk (by decide), hP k 19 hk (by decide)]; exact hc.1
          · rw [hT0, hP k 19 hk (by decide)]; exact hc.2.1
          · rw [hP k 19 hk (by decide), hP k 20 hk (by decide)]; exact hc.2.2.1
          · rw [hT1, hP k 20 hk (by decide)]; exact hc.2.2.2.1
          · rw [hM_j k hk, hP k 20 hk (by decide)]; exact hc.2.2.2.2
        ·
          have hc := f2_complete hw101 (a := aFn k) (by dsimp only [w1]; split_ifs with h <;> simp [h])
          rcases hF1a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hP k 5 hk (by decide), hP k 21 hk (by decide)]; exact hc.1
          · rw [hT0, hP k 21 hk (by decide)]; exact hc.2.1
          · rw [hM_i k hk, hP k 21 hk (by decide)]; exact hc.2.2
        ·
          have hc := f0_complete hw101 (a := aFn k) (by dsimp only [w1]; split_ifs with h <;> simp [h])
          rcases hF1b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hP k 5 hk (by decide), hP k 22 hk (by decide)]; exact hc.1
          · rw [hT0, hP k 22 hk (by decide)]; exact hc.2.1
          · rw [hP k 22 hk (by decide), hP k 23 hk (by decide)]; exact hc.2.2.1
          · rw [hT1, hP k 23 hk (by decide)]; exact hc.2.2.2.1
          · rw [hM_i k hk, hP k 23 hk (by decide)]; exact hc.2.2.2.2
        ·
          have hc := f1_complete hw101 (a := bFn k) (by dsimp only [w1]; split_ifs with h <;> simp [h])
          rcases hF1c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hP k 5 hk (by decide), hP k 24 hk (by decide)]; exact hc.1
          · rw [hT2, hP k 24 hk (by decide)]; exact hc.2.1
          · rw [hP k 24 hk (by decide), hP k 25 hk (by decide)]; exact hc.2.2.1
          · rw [hT1, hP k 25 hk (by decide)]; exact hc.2.2.2.1
          · rw [hP k 25 hk (by decide), hP k 26 hk (by decide)]; exact hc.2.2.2.2.1
          · rw [hT0, hP k 26 hk (by decide)]; exact hc.2.2.2.2.2.1
          · rw [hM_j k hk, hP k 26 hk (by decide)]; exact hc.2.2.2.2.2.2
        ·
          have hc := f0_complete hw201 (a := aFn k) (by dsimp only [w2]; split_ifs with h <;> simp [h])
          rcases hF2a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hP k 6 hk (by decide), hP k 27 hk (by decide)]; exact hc.1
          · rw [hT0, hP k 27 hk (by decide)]; exact hc.2.1
          · rw [hP k 27 hk (by decide), hP k 28 hk (by decide)]; exact hc.2.2.1
          · rw [hT1, hP k 28 hk (by decide)]; exact hc.2.2.2.1
          · rw [hM_i k hk, hP k 28 hk (by decide)]; exact hc.2.2.2.2
        ·
          have hc := f1_complete hw201 (a := aFn k) (by dsimp only [w2]; split_ifs with h <;> simp [h])
          rcases hF2b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hP k 6 hk (by decide), hP k 29 hk (by decide)]; exact hc.1
          · rw [hT2, hP k 29 hk (by decide)]; exact hc.2.1
          · rw [hP k 29 hk (by decide), hP k 30 hk (by decide)]; exact hc.2.2.1
          · rw [hT1, hP k 30 hk (by decide)]; exact hc.2.2.2.1
          · rw [hP k 30 hk (by decide), hP k 31 hk (by decide)]; exact hc.2.2.2.2.1
          · rw [hT0, hP k 31 hk (by decide)]; exact hc.2.2.2.2.2.1
          · rw [hM_i k hk, hP k 31 hk (by decide)]; exact hc.2.2.2.2.2.2
        ·
          have hc := f2_complete hw201 (a := bFn k) (by dsimp only [w2]; split_ifs with h <;> simp [h])
          rcases hF2c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hP k 6 hk (by decide), hP k 32 hk (by decide)]; exact hc.1
          · rw [hT0, hP k 32 hk (by decide)]; exact hc.2.1
          · rw [hM_j k hk, hP k 32 hk (by decide)]; exact hc.2.2
    rcases hsym with hdir | hdir
    · exact hdir_ne u.val v.val u.isLt v.isLt hdir
    · exact (hdir_ne v.val u.val v.isLt u.isLt hdir).symm
  ·
    rintro ⟨colN, hcolN⟩
    let col : Fin q → Fin (3 ^ t) := fun i =>
      ofDigits t (fun k => colN ⟨mainV t i.val k.val,
        Nat.lt_of_lt_of_le (mainV_lt i.isLt k.isLt) (Nat.le_add_right _ _)⟩)
    refine ⟨col, fun i j hij hx heq => ?_⟩

    have hdig : ∀ k (hk : k < t),
        colN ⟨mainV t i.val k, Nat.lt_of_lt_of_le (mainV_lt i.isLt hk) (Nat.le_add_right _ _)⟩ =
        colN ⟨mainV t j.val k, Nat.lt_of_lt_of_le (mainV_lt j.isLt hk) (Nat.le_add_right _ _)⟩ := by
      intro k hk
      have h1 := congrArg (fun c => digit c ⟨k, hk⟩) heq
      dsimp only [col] at h1
      rw [digit_ofDigits, digit_ofDigits] at h1
      exact h1
    let e := pairIdx i.val j.val
    have he : e < E := pairIdx_lt hij j.isLt
    have hxe : x ⟨e, he⟩ = true := by
      rw [← list_ofFn_getD x e he]; exact hx

    have hne_dir : ∀ (u v : Nat) (hu : u < N) (hv : v < N), u ≠ v →
        gadgetDir t q e i.val j.val u v → colN ⟨u, hu⟩ ≠ colN ⟨v, hv⟩ := by
      intro u v hu hv hne hdir
      by_cases hlt : u < v
      · apply hcolN ⟨u, hu⟩ ⟨v, hv⟩ hlt
        change (List.ofFn y).getD (pairIdx u v) false = true
        rw [list_ofFn_getD y _ (pairIdx_lt hlt hv)]
        exact (hy_char ⟨u, hu⟩ ⟨v, hv⟩ hlt).mpr ⟨⟨e, he⟩, hxe, i.val, j.val, hij, j.isLt, rfl, Or.inl hdir⟩
      · have hgt : v < u := by omega
        apply Ne.symm
        apply hcolN ⟨v, hv⟩ ⟨u, hu⟩ hgt
        change (List.ofFn y).getD (pairIdx v u) false = true
        rw [list_ofFn_getD y _ (pairIdx_lt hgt hu)]
        exact (hy_char ⟨v, hv⟩ ⟨u, hu⟩ hgt).mpr ⟨⟨e, he⟩, hxe, i.val, j.val, hij, j.isLt, rfl, Or.inr hdir⟩
    have hVlt : ∀ k off, k < t → off < G_SIZE → privV t q e k off < N :=
      fun k off hk hoff => privV_lt he hk hoff
    have hVne : ∀ k1 off1 k2 off2, k1 < t → off1 < G_SIZE → k2 < t → off2 < G_SIZE →
        (k1 ≠ k2 ∨ off1 ≠ off2) → privV t q e k1 off1 ≠ privV t q e k2 off2 := by
      intro k1 off1 k2 off2 hk1 ho1 hk2 ho2 hneq heq'
      have ⟨_, hkk, hoo⟩ := privV_inj hk1 ho1 hk2 ho2 heq'
      rcases hneq with h | h <;> exact h (by assumption)
    let cV : ∀ k off, k < t → off < G_SIZE → Fin 3 := fun k off hk hoff =>
      colN ⟨privV t q e k off, hVlt k off hk hoff⟩
    let c0 := cV 0 0 (by omega) (by decide)
    let c1 := cV 0 1 (by omega) (by decide)
    let c2 := cV 0 2 (by omega) (by decide)
    have h01 : c0 ≠ c1 := hne_dir _ _ _ _ (hVne 0 0 0 1 (by omega) (by decide) (by omega) (by decide) (Or.inr (by decide)))
      (Or.inl (Or.inl ⟨rfl, rfl⟩))
    have h02 : c0 ≠ c2 := hne_dir _ _ _ _ (hVne 0 0 0 2 (by omega) (by decide) (by omega) (by decide) (Or.inr (by decide)))
      (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have h12 : c1 ≠ c2 := hne_dir _ _ _ _ (hVne 0 1 0 2 (by omega) (by decide) (by omega) (by decide) (Or.inr (by decide)))
      (Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩)))

    have hstep_k : ∀ (k : Nat) (hk : k < t),
        colN ⟨if k = 0 then privV t q e 0 0 else privV t q e (k - 1) 3,
          by split_ifs; exact hVlt 0 0 (by omega) (by decide); exact hVlt (k - 1) 3 (by omega) (by decide)⟩ = c0 →
        cV k 3 hk (by decide) = c0 := by
      intro k hk hSin
      have hMne : ∀ (a : Nat) (ha : a < q * t) (k' off : Nat) (hk' : k' < t) (hoff : off < G_SIZE),
          a ≠ privV t q e k' off := by
        intro a ha k' off _ _; have := privV_ge (t := t) (q := q) (e := e) (k := k') (off := off); omega
      have hAk_lt : mainV t i.val k < N := Nat.lt_of_lt_of_le (mainV_lt i.isLt hk) (Nat.le_add_right _ _)
      have hBk_lt : mainV t j.val k < N := Nat.lt_of_lt_of_le (mainV_lt j.isLt hk) (Nat.le_add_right _ _)
      have hAB : colN ⟨mainV t i.val k, hAk_lt⟩ = colN ⟨mainV t j.val k, hBk_lt⟩ := hdig k hk
      let cA := colN ⟨mainV t i.val k, hAk_lt⟩
      let cB := colN ⟨mainV t j.val k, hBk_lt⟩

      have hK_dir : ∀ {u v : Nat} (hu : u < N) (hv : v < N), u ≠ v →
          (((u = privV t q e k 3 ∧ v = privV t q e 0 2) ∨
            (u = privV t q e k 4 ∧ v = privV t q e 0 2) ∨
            (u = privV t q e k 5 ∧ v = privV t q e 0 2) ∨
            (u = privV t q e k 6 ∧ v = privV t q e 0 2) ∨
            (u = privV t q e k 7 ∧ v = privV t q e 0 2) ∨
            (u = privV t q e k 8 ∧ v = privV t q e 0 2)) ∨
           isOREdge (if k = 0 then privV t q e 0 0 else privV t q e (k - 1) 3) (privV t q e k 4) (privV t q e k 7) (privV t q e k 9) (privV t q e k 10) u v ∨
           isOREdge (privV t q e k 7) (privV t q e k 5) (privV t q e k 8) (privV t q e k 11) (privV t q e k 12) u v ∨
           isOREdge (privV t q e k 8) (privV t q e k 6) (privV t q e k 3) (privV t q e k 13) (privV t q e k 14) u v ∨
           isForbid2Edge (privV t q e 0 0) (mainV t i.val k) (privV t q e k 4) (privV t q e k 15) u v ∨
           isForbid1Edge (privV t q e 0 0) (privV t q e 0 1) (privV t q e 0 2) (mainV t i.val k) (privV t q e k 4) (privV t q e k 16) (privV t q e k 17) (privV t q e k 18) u v ∨
           isForbid0Edge (privV t q e 0 0) (privV t q e 0 1) (mainV t j.val k) (privV t q e k 4) (privV t q e k 19) (privV t q e k 20) u v ∨
           isForbid2Edge (privV t q e 0 0) (mainV t i.val k) (privV t q e k 5) (privV t q e k 21) u v ∨
           isForbid0Edge (privV t q e 0 0) (privV t q e 0 1) (mainV t i.val k) (privV t q e k 5) (privV t q e k 22) (privV t q e k 23) u v ∨
           isForbid1Edge (privV t q e 0 0) (privV t q e 0 1) (privV t q e 0 2) (mainV t j.val k) (privV t q e k 5) (privV t q e k 24) (privV t q e k 25) (privV t q e k 26) u v ∨
           isForbid0Edge (privV t q e 0 0) (privV t q e 0 1) (mainV t i.val k) (privV t q e k 6) (privV t q e k 27) (privV t q e k 28) u v ∨
           isForbid1Edge (privV t q e 0 0) (privV t q e 0 1) (privV t q e 0 2) (mainV t i.val k) (privV t q e k 6) (privV t q e k 29) (privV t q e k 30) (privV t q e k 31) u v ∨
           isForbid2Edge (privV t q e 0 0) (mainV t j.val k) (privV t q e k 6) (privV t q e k 32) u v) →
          colN ⟨u, hu⟩ ≠ colN ⟨v, hv⟩ :=
        fun hu hv hne hb => hne_dir _ _ hu hv hne (Or.inr (Or.inr ⟨k, hk, hb⟩))

      have hne_off : ∀ {k1 a k2 b : Nat} (hk1 : k1 < t) (ha : a < G_SIZE) (hk2 : k2 < t) (hb : b < G_SIZE),
          a ≠ b → privV t q e k1 a ≠ privV t q e k2 b :=
        fun hk1 ha hk2 hb hab => hVne _ _ _ _ hk1 ha hk2 hb (Or.inr hab)
      have hw0_ne2 : cV k 4 hk (by decide) ≠ c2 :=
        hK_dir _ _ (hne_off hk (by decide) (by omega) (by decide) (by decide)) (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      have hw1_ne2 : cV k 5 hk (by decide) ≠ c2 :=
        hK_dir _ _ (hne_off hk (by decide) (by omega) (by decide) (by decide)) (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      have hw2_ne2 : cV k 6 hk (by decide) ≠ c2 :=
        hK_dir _ _ (hne_off hk (by decide) (by omega) (by decide) (by decide)) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
      have hm1_ne2 : cV k 7 hk (by decide) ≠ c2 :=
        hK_dir _ _ (hne_off hk (by decide) (by omega) (by decide) (by decide)) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
      have hm2_ne2 : cV k 8 hk (by decide) ≠ c2 :=
        hK_dir _ _ (hne_off hk (by decide) (by omega) (by decide) (by decide)) (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))
      have hs_ne2 : cV k 3 hk (by decide) ≠ c2 :=
        hK_dir _ _ (hne_off hk (by decide) (by omega) (by decide) (by decide)) (Or.inl (Or.inl ⟨rfl, rfl⟩))

      have hw0_ne1 : cV k 4 hk (by decide) ≠ c1 := by
        intro hw
        have hA2 : cA ≠ c2 := forbid2_sound (qv := cV k 15 hk (by decide)) h01 h02 h12 hw
          (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; right; right; right; left; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hne_off (by omega) (by decide) hk (by decide) (by decide)) (by right; right; right; right; left; right; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hMne _ (mainV_lt i.isLt hk) k 15 hk (by decide)) (by right; right; right; right; left; right; right; exact ⟨rfl, rfl⟩))
        have hA1 : cA ≠ c1 := forbid1_sound (pv := cV k 16 hk (by decide)) (rv := cV k 17 hk (by decide)) (qv := cV k 18 hk (by decide)) h01 h02 h12 hw
          (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; left; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hne_off (by omega) (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; left; right; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; left; right; right; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hne_off (by omega) (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; left; right; right; right; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; left; right; right; right; right; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hne_off (by omega) (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; left; right; right; right; right; right; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hMne _ (mainV_lt i.isLt hk) k 18 hk (by decide)) (by right; right; right; right; right; left; right; right; right; right; right; right; exact ⟨rfl, rfl⟩))
        have hB0 : cB ≠ c0 := forbid0_sound (uv := cV k 19 hk (by decide)) (qv := cV k 20 hk (by decide)) h01 h02 h12 hw
          (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; right; left; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hne_off (by omega) (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; right; left; right; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; right; left; right; right; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hne_off (by omega) (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; right; left; right; right; right; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hMne _ (mainV_lt j.isLt hk) k 20 hk (by decide)) (by right; right; right; right; right; right; left; right; right; right; right; exact ⟨rfl, rfl⟩))
        have hA0 : cA = c0 := fin3_third h12 h01.symm h02.symm cA hA1 hA2
        exact hB0 (hAB.symm.trans hA0)
      have hw1_ne1 : cV k 5 hk (by decide) ≠ c1 := by
        intro hw
        have hA2 : cA ≠ c2 := forbid2_sound (qv := cV k 21 hk (by decide)) h01 h02 h12 hw
          (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; right; right; left; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hne_off (by omega) (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; right; right; left; right; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hMne _ (mainV_lt i.isLt hk) k 21 hk (by decide)) (by right; right; right; right; right; right; right; left; right; right; exact ⟨rfl, rfl⟩))
        have hA0 : cA ≠ c0 := forbid0_sound (uv := cV k 22 hk (by decide)) (qv := cV k 23 hk (by decide)) h01 h02 h12 hw
          (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; right; right; right; left; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hne_off (by omega) (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; right; right; right; left; right; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; right; right; right; left; right; right; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hne_off (by omega) (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; right; right; right; left; right; right; right; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hMne _ (mainV_lt i.isLt hk) k 23 hk (by decide)) (by right; right; right; right; right; right; right; right; left; right; right; right; right; exact ⟨rfl, rfl⟩))
        have hB1 : cB ≠ c1 := forbid1_sound (pv := cV k 24 hk (by decide)) (rv := cV k 25 hk (by decide)) (qv := cV k 26 hk (by decide)) h01 h02 h12 hw
          (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; right; right; right; right; left; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hne_off (by omega) (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; right; right; right; right; left; right; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; right; right; right; right; left; right; right; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hne_off (by omega) (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; right; right; right; right; left; right; right; right; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; right; right; right; right; left; right; right; right; right; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hne_off (by omega) (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; right; right; right; right; left; right; right; right; right; right; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hMne _ (mainV_lt j.isLt hk) k 26 hk (by decide)) (by right; right; right; right; right; right; right; right; right; left; right; right; right; right; right; right; exact ⟨rfl, rfl⟩))
        have hA1 : cA = c1 := fin3_third h02 h01 h12.symm cA hA0 hA2
        exact hB1 (hAB.symm.trans hA1)
      have hw2_ne1 : cV k 6 hk (by decide) ≠ c1 := by
        intro hw
        have hA0 : cA ≠ c0 := forbid0_sound (uv := cV k 27 hk (by decide)) (qv := cV k 28 hk (by decide)) h01 h02 h12 hw
          (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; right; right; right; right; right; left; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hne_off (by omega) (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; right; right; right; right; right; left; right; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; right; right; right; right; right; left; right; right; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hne_off (by omega) (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; right; right; right; right; right; left; right; right; right; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hMne _ (mainV_lt i.isLt hk) k 28 hk (by decide)) (by right; right; right; right; right; right; right; right; right; right; left; right; right; right; right; exact ⟨rfl, rfl⟩))
        have hA1 : cA ≠ c1 := forbid1_sound (pv := cV k 29 hk (by decide)) (rv := cV k 30 hk (by decide)) (qv := cV k 31 hk (by decide)) h01 h02 h12 hw
          (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; right; right; right; right; right; right; left; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hne_off (by omega) (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; right; right; right; right; right; right; left; right; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; right; right; right; right; right; right; left; right; right; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hne_off (by omega) (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; right; right; right; right; right; right; left; right; right; right; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; right; right; right; right; right; right; left; right; right; right; right; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hne_off (by omega) (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; right; right; right; right; right; right; left; right; right; right; right; right; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hMne _ (mainV_lt i.isLt hk) k 31 hk (by decide)) (by right; right; right; right; right; right; right; right; right; right; right; left; right; right; right; right; right; right; exact ⟨rfl, rfl⟩))
        have hB2 : cB ≠ c2 := forbid2_sound (qv := cV k 32 hk (by decide)) h01 h02 h12 hw
          (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; right; right; right; right; right; right; right; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hne_off (by omega) (by decide) hk (by decide) (by decide)) (by right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact ⟨rfl, rfl⟩))
          (hK_dir _ _ (hMne _ (mainV_lt j.isLt hk) k 32 hk (by decide)) (by right; right; right; right; right; right; right; right; right; right; right; right; right; right; exact ⟨rfl, rfl⟩))
        have hA2 : cA = c2 := fin3_third h01 h02 h12 cA hA0 hA1
        exact hB2 (hAB.symm.trans hA2)
      have hw0_c0 : cV k 4 hk (by decide) = c0 := fin3_third h12 h01.symm h02.symm _ hw0_ne1 hw0_ne2
      have hw1_c0 : cV k 5 hk (by decide) = c0 := fin3_third h12 h01.symm h02.symm _ hw1_ne1 hw1_ne2
      have hw2_c0 : cV k 6 hk (by decide) = c0 := fin3_third h12 h01.symm h02.symm _ hw2_ne1 hw2_ne2
      have hSin_ne9 : (if k = 0 then privV t q e 0 0 else privV t q e (k - 1) 3) ≠ privV t q e k 9 := by
        split_ifs
        · exact hne_off (by omega) (by decide) hk (by decide) (by decide)
        · exact hne_off (by omega) (by decide) hk (by decide) (by decide)
      have hm1_c0 : cV k 7 hk (by decide) = c0 := or_sound (p := cV k 9 hk (by decide)) (qv := cV k 10 hk (by decide)) h01 h02 h12 hSin hw0_c0 hm1_ne2
        (hK_dir _ _ hSin_ne9 (by right; left; left; exact ⟨rfl, rfl⟩))
        (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; left; right; left; exact ⟨rfl, rfl⟩))
        (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; left; right; right; left; exact ⟨rfl, rfl⟩))
        (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; left; right; right; right; left; exact ⟨rfl, rfl⟩))
        (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; left; right; right; right; right; exact ⟨rfl, rfl⟩))
      have hm2_c0 : cV k 8 hk (by decide) = c0 := or_sound (p := cV k 11 hk (by decide)) (qv := cV k 12 hk (by decide)) h01 h02 h12 hm1_c0 hw1_c0 hm2_ne2
        (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; right; left; left; exact ⟨rfl, rfl⟩))
        (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; right; left; right; left; exact ⟨rfl, rfl⟩))
        (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; right; left; right; right; left; exact ⟨rfl, rfl⟩))
        (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; right; left; right; right; right; left; exact ⟨rfl, rfl⟩))
        (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; right; left; right; right; right; right; exact ⟨rfl, rfl⟩))
      exact or_sound (p := cV k 13 hk (by decide)) (qv := cV k 14 hk (by decide)) h01 h02 h12 hm2_c0 hw2_c0 hs_ne2
        (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; right; right; left; left; exact ⟨rfl, rfl⟩))
        (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; right; right; left; right; left; exact ⟨rfl, rfl⟩))
        (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; right; right; left; right; right; left; exact ⟨rfl, rfl⟩))
        (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; right; right; left; right; right; right; left; exact ⟨rfl, rfl⟩))
        (hK_dir _ _ (hne_off hk (by decide) hk (by decide) (by decide)) (by right; right; right; left; right; right; right; right; exact ⟨rfl, rfl⟩))

    have hsout : ∀ k (hk : k < t), cV k 3 hk (by decide) = c0 := by
      intro k
      induction k with
      | zero =>
        intro hk
        exact hstep_k 0 hk rfl
      | succ m ih =>
        intro hk
        exact hstep_k (m + 1) hk (ih (by omega))

    have hlast : cV (t - 1) 3 (by omega) (by decide) ≠ c0 :=
      hne_dir _ _ _ _ (hVne (t - 1) 3 0 0 (by omega) (by decide) (by omega) (by decide) (Or.inr (by decide)))
        (Or.inr (Or.inl ⟨rfl, rfl⟩))
    exact hlast (hsout (t - 1) (by omega))

end PEqualNP.Outside.L_meta_171464_aux

theorem PEqualNP.Outside.L_meta_171464 : (∃ g : ℕ, ∀ t q : ℕ, 1 ≤ t →
  let N := q * t + q * (q - 1) / 2 * t * g
  ∃ pr : Fin (N * (N - 1) / 2) → Fin (q * (q - 1) / 2 + 2),
    ∀ x : Fin (q * (q - 1) / 2) → Bool,
      let y : Fin (N * (N - 1) / 2) → Bool := fun r =>
        if h : (pr r : ℕ) < q * (q - 1) / 2 then x ⟨(pr r : ℕ), h⟩
        else decide ((pr r : ℕ) = q * (q - 1) / 2 + 1)
      (¬ (∃ col : Fin q → Fin (3 ^ t), ∀ i j : Fin q, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → col i ≠ col j)) ↔
      (¬ (∃ col : Fin N → Fin 3, ∀ i j : Fin N, (i : ℕ) < (j : ℕ) → (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → col i ≠ col j))) :=
  ⟨PEqualNP.Outside.L_meta_171464_aux.G_SIZE, PEqualNP.Outside.L_meta_171464_aux.main_171464⟩
