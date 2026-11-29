import OMAStatements.S_oeis_a236383
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! OEIS A236383: for every n > 0 there is a square k^2 whose decimal expansion is the
concatenation of two (d+1)-digit blocks x and y = x + n^2.

Construction: q odd and coprime to 10, s = q - n with 1/2 < s/q <= 3/4, a = 10^m with
a == 1 (mod q), U = a + 1, V = (a^q + 1)/(a + 1), so U * V = 10^(q m) + 1 and V == q (mod U).
Then k + n = t * V and k - n = U * w with t = (s U + 2 n)/q, and x = t * w. -/

namespace OMA.A236383Proof

/-- `Vs a r = 1 - a + a^2 - ... + a^(2r)`, written without alternating signs. -/
def Vs (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => Vs a r + a ^ (2 * r + 1) * (a - 1)

theorem Vs_mul (a : ℕ) (ha : 1 ≤ a) : ∀ r, (a + 1) * Vs a r = a ^ (2 * r + 1) + 1
  | 0 => by simp [Vs]
  | r + 1 => by
    have ih := Vs_mul a ha r
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    simp only [Vs, Nat.add_sub_cancel]
    rw [mul_add, ih]
    ring

theorem Vs_mod (a : ℕ) (ha : 1 ≤ a) :
    ∀ r, (Vs a r : ℤ) ≡ 2 * r + 1 [ZMOD (a + 1 : ℕ)]
  | 0 => by simp [Vs]
  | r + 1 => by
    have ih := Vs_mod a ha r
    have hcast : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by push_cast [Nat.cast_sub ha]; ring
    have hneg : (a : ℤ) ≡ -1 [ZMOD (a + 1 : ℕ)] :=
      (Int.modEq_iff_dvd.2 ⟨-1, by push_cast; ring⟩)
    have h1 : ((a : ℤ) ^ (2 * r + 1)) * ((a : ℤ) - 1) ≡
        (-1) ^ (2 * r + 1) * (-1 - 1) [ZMOD (a + 1 : ℕ)] :=
      (hneg.pow _).mul (hneg.sub_right 1)
    have h2 : ((-1 : ℤ) ^ (2 * r + 1)) * (-1 - 1) = 2 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [h2] at h1
    have e1 : ((Vs a (r + 1) : ℕ) : ℤ) = Vs a r + (a : ℤ) ^ (2 * r + 1) * ((a : ℤ) - 1) := by
      simp only [Vs]; push_cast [hcast]; ring
    have e2 : (2 : ℤ) * ((r + 1 : ℕ) : ℤ) + 1 = 2 * r + 1 + 2 := by push_cast; ring
    rw [e1, e2]
    exact ih.add h1

theorem Vs_le (a : ℕ) (ha : 1 ≤ a) : ∀ r, Vs a r ≤ a ^ (2 * r)
  | 0 => by simp [Vs]
  | r + 1 => by
    have ih := Vs_le a ha r
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    simp only [Vs, Nat.add_sub_cancel]
    have h3 : (b + 1) ^ (2 * r) ≤ (b + 1) ^ (2 * r + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have e1 : (b + 1) ^ (2 * (r + 1)) = (b + 1) ^ (2 * r + 1) * b + (b + 1) ^ (2 * r + 1) := by
      ring
    rw [e1]
    omega

/-- The size estimates, as pure integer inequalities. -/
theorem bounds (K q s P V n x D : ℤ) (hn : 1 ≤ n) (hq : 1 ≤ q) (hs1 : q + 1 ≤ 2 * s)
    (hs2 : 4 * s ≤ 3 * q) (hV : 0 ≤ V) (hK : 0 ≤ K)
    (hT : q * K = s * (P + 1) + 2 * n * V) (hx : x * (P + 1) + 2 * n * K = K ^ 2)
    (hP : P = 10 * D) (hbig : 200 * n ^ 2 * q ^ 2 * (V + 1) ≤ P) :
    D ≤ x ∧ x + n ^ 2 < P := by
  have hs0 : 1 ≤ s := by linarith
  have hsq : s ≤ q := by linarith
  have hn2 : 1 ≤ n ^ 2 := by nlinarith only [hn]
  have hq2 : 1 ≤ q ^ 2 := by nlinarith only [hq]
  have hnq : 1 ≤ n ^ 2 * q ^ 2 := by nlinarith only [hn2, hq2]
  have hP1 : 200 * n ^ 2 * q ^ 2 ≤ P := by nlinarith only [hbig, hnq, hV]
  have hVP : 200 * V ≤ P := by nlinarith only [hbig, hnq, hV]
  have hPpos : 200 ≤ P := by linarith
  have hnq' : n * q ≤ n ^ 2 * q ^ 2 := by
    have h1 : n ≤ n ^ 2 := by nlinarith only [hn]
    have h2 : q ≤ q ^ 2 := by nlinarith only [hq]
    exact mul_le_mul h1 h2 (by linarith) (by linarith)
  have hnqP : 200 * n * q ≤ P := by
    linarith
  set A := s * (P + 1) with hA
  set T := q * K with hTdef
  have hTA : T = A + 2 * n * V := hT
  have hxT : q ^ 2 * (x * (P + 1)) = T ^ 2 - 2 * n * q * T := by
    have : q ^ 2 * (x * (P + 1)) = q ^ 2 * (K ^ 2 - 2 * n * K) := by rw [← hx]; ring
    rw [this, hTdef]; ring
  constructor
  · by_contra hlt
    replace hlt := not_le.1 hlt
    have hx10 : 10 * x ≤ P - 10 := by linarith
    -- lower estimate of T^2 - 2nqT
    have hA0 : P + 1 ≤ A := by nlinarith only [hs0, hPpos]
    have hTA2 : T ^ 2 - 2 * n * q * T ≥ A ^ 2 - 2 * n * q * A := by
      have e : T ^ 2 - 2 * n * q * T - (A ^ 2 - 2 * n * q * A)
          = (T - A) * (T + A - 2 * n * q) := by ring
      have h1 : 0 ≤ T - A := by
        have : 0 ≤ n * V := mul_nonneg (by linarith) hV
        linarith
      have h2 : 0 ≤ T + A - 2 * n * q := by linarith
      nlinarith only [e, h1, h2]
    have hup : 10 * (q ^ 2 * (x * (P + 1))) ≤ q ^ 2 * ((P - 10) * (P + 1)) := by
      have : 10 * (q ^ 2 * (x * (P + 1))) = q ^ 2 * ((10 * x) * (P + 1)) := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_left _ (by nlinarith only [hq])
      exact mul_le_mul_of_nonneg_right hx10 (by linarith)
    -- 10 A^2 - 20 n q A <= q^2 (P - 10)(P + 1)
    have hmain : 10 * (A ^ 2 - 2 * n * q * A) ≤ q ^ 2 * ((P - 10) * (P + 1)) := by
      linarith
    -- divide by P + 1
    have hdiv : (10 * s ^ 2 * (P + 1) - 20 * n * q * s) * (P + 1)
        ≤ (q ^ 2 * (P - 10)) * (P + 1) := by
      have : (10 * s ^ 2 * (P + 1) - 20 * n * q * s) * (P + 1)
          = 10 * (A ^ 2 - 2 * n * q * A) := by rw [hA]; ring
      rw [this]; linarith
    have hdiv2 : 10 * s ^ 2 * (P + 1) - 20 * n * q * s ≤ q ^ 2 * (P - 10) :=
      le_of_mul_le_mul_right hdiv (by linarith)
    have h4s : q ^ 2 + 1 ≤ 4 * s ^ 2 := by nlinarith only [hs1, hq]
    have h20 : 20 * n * q * s ≤ 20 * n * q * q := by
      have : 0 ≤ 20 * n * q := by nlinarith only [hn, hq]
      nlinarith only [this, hsq]
    have hqq : 20 * n * q * q * 10 ≤ q ^ 2 * P := by
      have : 200 * n ≤ P := by nlinarith only [hnqP, hn, hq]
      nlinarith only [this, hq2]
    nlinarith only [hdiv2, h4s, h20, hqq, hPpos, hq2]
  · -- upper estimate
    have hxK : q ^ 2 * (x * (P + 1)) ≤ T ^ 2 := by
      have : 0 ≤ 2 * n * q * T := by
        have : 0 ≤ T := by rw [hTdef]; exact mul_nonneg (by linarith) hK
        exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) this
      linarith
    have hT2 : 16 * T ^ 2 ≤ (P + 1) * (9 * q ^ 2 * (P + 1) + 64 * q * n * V + 64 * n ^ 2 * V) := by
      rw [hTA, hA]
      have e1 : 16 * s ^ 2 ≤ 9 * q ^ 2 := by nlinarith only [hs2, hs0]
      have hP0 : 0 ≤ P + 1 := by linarith
      have e2 : 16 * (s * (P + 1)) ^ 2 ≤ 9 * q ^ 2 * (P + 1) ^ 2 := by
        have : 16 * (s * (P + 1)) ^ 2 = (16 * s ^ 2) * (P + 1) ^ 2 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right e1 (by positivity)
      have nV : 0 ≤ n * V := by nlinarith only [hn, hV]
      have e3 : 64 * (s * (P + 1)) * (n * V) ≤ 64 * (q * (P + 1)) * (n * V) := by
        have : s * (P + 1) ≤ q * (P + 1) := mul_le_mul_of_nonneg_right hsq hP0
        nlinarith only [this, nV]
      have e4 : 64 * (n * V) ^ 2 ≤ 64 * (n ^ 2 * V) * (P + 1) := by
        have : (n * V) ^ 2 = (n ^ 2 * V) * V := by ring
        rw [this]
        have hn2V : 0 ≤ n ^ 2 * V := by nlinarith only [hn2, hV]
        have : V ≤ P + 1 := by linarith
        nlinarith only [this, hn2V]
      nlinarith only [e2, e3, e4]
    have hsmall : 9 * q ^ 2 + 64 * q * n * V + 64 * n ^ 2 * V + 16 * q ^ 2 * n ^ 2
        < 7 * q ^ 2 * P := by
      have a1 : q * n * V ≤ n ^ 2 * q ^ 2 * (V + 1) := by
        have : q * n ≤ n ^ 2 * q ^ 2 := by linarith
        nlinarith only [this, hV]
      have hnqV : 0 ≤ n ^ 2 * q ^ 2 * V := mul_nonneg (by linarith) hV
      have a2 : n ^ 2 * V ≤ n ^ 2 * q ^ 2 * (V + 1) := by
        have := mul_le_mul_of_nonneg_left hq2 (mul_nonneg (by linarith : (0 : ℤ) ≤ n ^ 2) hV)
        nlinarith only [this, hnq]
      have a3 : q ^ 2 * n ^ 2 ≤ n ^ 2 * q ^ 2 * (V + 1) := by
        nlinarith only [hnqV]
      have a4 : q ^ 2 ≤ n ^ 2 * q ^ 2 * (V + 1) := by
        have := mul_le_mul_of_nonneg_left hn2 (by linarith : (0 : ℤ) ≤ q ^ 2)
        nlinarith only [this, hnqV]
      have a5 : P ≤ q ^ 2 * P := by nlinarith only [hq2, hPpos]
      nlinarith only [a1, a2, a3, a4, a5, hbig, hnq, hV]
    have hfin : 16 * q ^ 2 * ((x + n ^ 2) * (P + 1)) < 16 * q ^ 2 * (P * (P + 1)) := by
      have : 16 * q ^ 2 * ((x + n ^ 2) * (P + 1))
          = 16 * (q ^ 2 * (x * (P + 1))) + (P + 1) * (16 * q ^ 2 * n ^ 2) := by ring
      rw [this]
      have hP0 : 0 < P + 1 := by linarith
      have h1 : (P + 1) * (9 * q ^ 2 * (P + 1) + 64 * q * n * V + 64 * n ^ 2 * V)
          + (P + 1) * (16 * q ^ 2 * n ^ 2) < 16 * q ^ 2 * (P * (P + 1)) := by
        have : (P + 1) * (9 * q ^ 2 * (P + 1) + 64 * q * n * V + 64 * n ^ 2 * V)
            + (P + 1) * (16 * q ^ 2 * n ^ 2)
            = (P + 1) * (9 * q ^ 2 * P + (9 * q ^ 2 + 64 * q * n * V + 64 * n ^ 2 * V
              + 16 * q ^ 2 * n ^ 2)) := by ring
        rw [this]
        have e : 16 * q ^ 2 * (P * (P + 1)) = (P + 1) * (9 * q ^ 2 * P + 7 * q ^ 2 * P) := by
          ring
        rw [e]
        exact mul_lt_mul_of_pos_left (by linarith) hP0
      linarith
    have hq16 : 0 < 16 * q ^ 2 := by linarith
    have := lt_of_mul_lt_mul_left hfin hq16.le
    have hP0 : 0 < P + 1 := by linarith
    exact lt_of_mul_lt_mul_right this hP0.le

/-- Choice of `q = 2r+1` coprime to 10 and `s = q - n` with `1/2 < s/q <= 3/4`. -/
theorem choose_qs (n : ℕ) (hn : 0 < n) : ∃ r s : ℕ, s + n = 2 * r + 1 ∧ 2 * r + 2 ≤ 2 * s ∧
    4 * s ≤ 3 * (2 * r + 1) ∧ Nat.Coprime 10 (2 * r + 1) := by
  have key : ∀ r : ℕ, ¬ 5 ∣ 2 * r + 1 → Nat.Coprime 10 (2 * r + 1) := by
    intro r h5
    have h2 : Nat.Coprime 2 (2 * r + 1) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
    have h5' : Nat.Coprime 5 (2 * r + 1) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 h5
    have := Nat.coprime_mul_iff_left.2 ⟨h2, h5'⟩
    simpa using this
  by_cases h5 : 5 ∣ 2 * n + 1
  · exact ⟨n + 1, n + 3, by ring, by omega, by omega, key _ (by omega)⟩
  · exact ⟨n, n + 1, by ring, by omega, by omega, key _ h5⟩

theorem main_proof : ∀ n : ℕ, 0 < n →
    ∃ d k x y : ℕ, 10 ^ d ≤ x ∧ x ≤ y ∧ y < 10 ^ (d + 1) ∧
      y = x + n ^ 2 ∧ k ^ 2 = x * 10 ^ (d + 1) + y := by
  intro n hn
  obtain ⟨r, s, hsn, hs1, hs2, hcop⟩ := choose_qs n hn
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * r + 1 := ⟨_, rfl⟩
  rw [← hq] at hsn hs2 hcop
  have hq0 : 0 < q := by omega
  have hφ : 0 < Nat.totient q := Nat.totient_pos.2 hq0
  obtain ⟨c, hc⟩ : ∃ c, c = 20 * n + q + 50 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.totient q * c := ⟨_, rfl⟩
  have hcm : c ≤ m := by rw [hm]; exact Nat.le_mul_of_pos_left c hφ
  obtain ⟨a, ha⟩ : ∃ a, a = 10 ^ m := ⟨_, rfl⟩
  have ha1 : a ≡ 1 [MOD q] := by
    have h := (Nat.ModEq.pow_totient hcop).pow c
    rw [one_pow, ← pow_mul, ← hm, ← ha] at h
    exact h
  have ha_pos : 1 ≤ a := by rw [ha]; exact Nat.one_le_pow _ _ (by norm_num)
  have hbig : 400 * n ^ 2 * q ^ 2 ≤ a := by
    have h1 : n < 10 ^ n := Nat.lt_pow_self (by norm_num)
    have h2 : q < 10 ^ q := Nat.lt_pow_self (by norm_num)
    have h3 : 10 ^ (2 * n + 2 * q + 3) ≤ a := by
      rw [ha]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have e : 10 ^ (2 * n + 2 * q + 3) = 1000 * (10 ^ n) ^ 2 * (10 ^ q) ^ 2 := by ring
    have h4 := Nat.mul_le_mul (Nat.mul_le_mul (show 400 ≤ 1000 by norm_num)
      (Nat.pow_le_pow_left h1.le 2)) (Nat.pow_le_pow_left h2.le 2)
    omega
  obtain ⟨V, hV⟩ : ∃ V, V = Vs a r := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 10 ^ (q * m) := ⟨_, rfl⟩
  have hPa : P = a * a ^ (2 * r) := by
    rw [hP, ha, ← pow_mul, ← pow_add]; congr 1; rw [hq]; ring
  have hUV : (a + 1) * V = P + 1 := by
    rw [hV, hPa, Vs_mul a ha_pos r, pow_succ]; ring
  have hVmod : (V : ℤ) ≡ q [ZMOD (a + 1 : ℕ)] := by
    have h := Vs_mod a ha_pos r
    have e : ((q : ℕ) : ℤ) = 2 * (r : ℤ) + 1 := by rw [hq]; push_cast; ring
    rw [hV, e]; exact h
  have hV1 : 1 ≤ V := by
    rcases Nat.eq_zero_or_pos V with h | h
    · rw [h] at hUV; omega
    · exact h
  have hVle : V ≤ a ^ (2 * r) := by rw [hV]; exact Vs_le a ha_pos r
  have hbig2 : 200 * n ^ 2 * q ^ 2 * (V + 1) ≤ P := by
    have hA1 : 1 ≤ a ^ (2 * r) := Nat.one_le_pow _ _ ha_pos
    calc 200 * n ^ 2 * q ^ 2 * (V + 1) ≤ 200 * n ^ 2 * q ^ 2 * (2 * a ^ (2 * r)) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = (400 * n ^ 2 * q ^ 2) * a ^ (2 * r) := by ring
      _ ≤ a * a ^ (2 * r) := Nat.mul_le_mul_right _ hbig
      _ = P := hPa.symm
  have hs0 : 1 ≤ s := by omega
  have hdq : q ∣ s * (a + 1) + 2 * n := by
    have h := ((ha1.add_right 1).mul_left s).add_right (2 * n)
    have e : s * (1 + 1) + 2 * n = q * 2 := by omega
    rw [e] at h
    exact Nat.modEq_zero_iff_dvd.1 (h.trans (Nat.modEq_zero_iff_dvd.2 (dvd_mul_right q 2)))
  obtain ⟨t, ht⟩ := hdq
  have hqt : a + 1 ≤ q * t := by
    rw [← ht]
    calc a + 1 ≤ s * (a + 1) := Nat.le_mul_of_pos_left _ hs0
      _ ≤ s * (a + 1) + 2 * n := Nat.le_add_right _ _
  have h2nq : q * (2 * n) ≤ 400 * n ^ 2 * q ^ 2 := by
    have : n * q ≤ n ^ 2 * q ^ 2 :=
      Nat.mul_le_mul (Nat.le_self_pow two_ne_zero n) (Nat.le_self_pow two_ne_zero q)
    nlinarith only [this]
  have ht2 : 2 * n < t := Nat.lt_of_mul_lt_mul_left (a := q) (by linarith)
  obtain ⟨K, hKdef⟩ : ∃ K, K = t * V := ⟨_, rfl⟩
  have hK : 2 * n ≤ K := by
    rw [hKdef]
    have := Nat.le_mul_of_pos_right t hV1
    omega
  have hKmod : ((K : ℕ) : ℤ) ≡ 2 * n [ZMOD (a + 1 : ℕ)] := by
    have h1 : ((t : ℤ) * V) ≡ t * q [ZMOD (a + 1 : ℕ)] := hVmod.mul_left t
    have h2 : (t : ℤ) * q = s * ((a + 1 : ℕ) : ℤ) + 2 * n := by
      have := congrArg (Nat.cast (R := ℤ)) ht
      push_cast at this ⊢
      linarith
    have h3 : (s : ℤ) * ((a + 1 : ℕ) : ℤ) + 2 * n ≡ 2 * n [ZMOD (a + 1 : ℕ)] :=
      Int.modEq_iff_dvd.2 ⟨-s, by ring⟩
    rw [h2] at h1
    have e : ((K : ℕ) : ℤ) = (t : ℤ) * V := by rw [hKdef]; push_cast; ring
    rw [e]
    exact h1.trans h3
  have hdvdN : (a + 1) ∣ K - 2 * n := by
    have h := hKmod.symm.dvd
    have e : ((K - 2 * n : ℕ) : ℤ) = ((K : ℕ) : ℤ) - 2 * n := by
      push_cast [Nat.cast_sub hK]; ring
    rw [← e] at h
    exact Int.natCast_dvd_natCast.1 h
  obtain ⟨w, hw⟩ := hdvdN
  obtain ⟨j, hj⟩ : ∃ j, j = K - 2 * n := ⟨_, rfl⟩
  have hjK : K = j + 2 * n := by omega
  rw [← hj] at hw
  have hm1 : 1 ≤ q * m := Nat.mul_pos hq0 (by omega)
  obtain ⟨D, hD⟩ : ∃ D, D = 10 ^ (q * m - 1) := ⟨_, rfl⟩
  have hPD : P = 10 * D := by
    rw [hP, hD, ← pow_succ']; congr 1; omega
  -- the key identities
  have hTn : q * K = s * (P + 1) + 2 * n * V := by
    rw [hKdef, ← hUV, ← mul_assoc, ← ht]; ring
  have hxn : t * w * (P + 1) + 2 * n * K = K ^ 2 := by
    rw [← hUV]
    calc t * w * ((a + 1) * V) + 2 * n * K = ((a + 1) * w) * (t * V) + 2 * n * K := by ring
      _ = K ^ 2 := by rw [← hw, ← hKdef, hjK]; ring
  have hB := bounds (K : ℤ) q s P V n ((t * w : ℕ) : ℤ) D (by exact_mod_cast hn)
    (by exact_mod_cast hq0) (by omega) (by exact_mod_cast hs2) (by positivity)
    (by positivity) (by exact_mod_cast hTn) (by exact_mod_cast hxn) (by exact_mod_cast hPD)
    (by exact_mod_cast hbig2)
  obtain ⟨hlo, hhi⟩ := hB
  have hlo' : D ≤ t * w := by exact_mod_cast hlo
  have hhi' : t * w + n ^ 2 < P := by exact_mod_cast hhi
  have hd1 : q * m - 1 + 1 = q * m := by omega
  refine ⟨q * m - 1, j + n, t * w, t * w + n ^ 2, ?_, Nat.le_add_right _ _, ?_, rfl, ?_⟩
  · rw [← hD]; exact hlo'
  · rw [hd1, ← hP]; exact hhi'
  · rw [hd1, ← hP]
    calc (j + n) ^ 2 = j * (j + 2 * n) + n ^ 2 := by ring
      _ = ((a + 1) * w) * (t * V) + n ^ 2 := by rw [← hjK, hKdef, hw]
      _ = t * w * ((a + 1) * V) + n ^ 2 := by ring
      _ = t * w * P + (t * w + n ^ 2) := by rw [hUV]; ring

end OMA.A236383Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a236383.main := OMA.A236383Proof.main_proof
