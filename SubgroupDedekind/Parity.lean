module

public import SubgroupDedekind.Defs

@[expose] public section

/-! # Parity-split orthogonality -/

open Real Finset

namespace SubgroupDedekind

lemma cexp_two_pi_div_eq_one_iff {n : ℕ} (hn : 0 < n) (i : ℤ) :
    Complex.exp (2 * π * Complex.I * i / n) = 1 ↔ (n : ℤ) ∣ i := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have h1 : (i : ℂ) = n * t := by
      have h2 : 2 * (π : ℂ) * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      field_simp at ht
      linear_combination ht
    exact_mod_cast h1
  · rintro ⟨t, rfl⟩
    exact ⟨t, by push_cast; field_simp⟩

/-- **Parity-split orthogonality** (averaging paper, Proposition dedekind, finite step). Let `m = 2n`.
Summing `ζ_m^{j i}` over the odd residues `j = 2l + 1` modulo `m` and dividing by `n = m/2` gives
`1` if `m ∣ i`, `-1` if `m ∣ i - n`, and `0` otherwise. With `i` the index of `a/b` modulo the
subgroup `H` of index `m` (so that `-1` has index `n`, see `index_neg_one`), this is
`(2/m) ∑_{χ odd, χ|H = 1} χ(a) χ̄(b) = 1_H(a/b) - 1_H(-a/b)`. -/
theorem parity_split' {n : ℕ} (hn : 0 < n) (i : ℤ) :
    (1 / (n : ℂ)) * ∑ l ∈ range n, Complex.exp (2 * π * Complex.I * ((2 * l + 1) * i) / (2 * n)) =
      (if ((2 * n : ℕ) : ℤ) ∣ i then 1 else 0) - (if ((2 * n : ℕ) : ℤ) ∣ i - n then 1 else 0) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  set w : ℂ := Complex.exp (π * Complex.I * i / n) with hw
  have hterm : ∀ l ∈ range n, Complex.exp (2 * π * Complex.I * ((2 * l + 1) * i) / (2 * n)) =
      w * (w ^ 2) ^ l := by
    intro l _
    rw [hw, ← pow_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; field_simp; ring
  rw [sum_congr rfl hterm, ← mul_sum]
  have hw2 : w ^ 2 = Complex.exp (2 * π * Complex.I * i / n) := by
    rw [hw, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  by_cases hdiv : (n : ℤ) ∣ i
  · obtain ⟨t, rfl⟩ := hdiv
    have hw1 : w ^ 2 = 1 := by rw [hw2, cexp_two_pi_div_eq_one_iff hn]; exact ⟨t, rfl⟩
    simp only [hw1, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    have hwt : w = (-1) ^ t := by
      rw [hw, show (π : ℂ) * Complex.I * ((n * t : ℤ) : ℂ) / n = t * (π * Complex.I) by
        push_cast; field_simp, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rcases Int.even_or_odd t with ⟨s, hs⟩ | ⟨s, hs⟩
    · have h1 : ((2 * n : ℕ) : ℤ) ∣ n * t := ⟨s, by subst hs; push_cast; ring⟩
      have h2 : ¬ ((2 * n : ℕ) : ℤ) ∣ n * t - n := by
        rintro ⟨u, hu⟩
        subst hs
        have : (n : ℤ) * (2 * s - 1 - 2 * u) = 0 := by push_cast at hu; linarith
        rcases mul_eq_zero.mp this with h | h <;> omega
      rw [if_pos h1, if_neg h2, hwt, Even.neg_one_zpow ⟨s, hs⟩]
      field_simp; norm_num
    · have h1 : ¬ ((2 * n : ℕ) : ℤ) ∣ n * t := by
        rintro ⟨u, hu⟩
        subst hs
        have : (n : ℤ) * (2 * s + 1 - 2 * u) = 0 := by push_cast at hu; linarith
        rcases mul_eq_zero.mp this with h | h <;> omega
      have h2 : ((2 * n : ℕ) : ℤ) ∣ n * t - n := ⟨s, by subst hs; push_cast; ring⟩
      rw [if_neg h1, if_pos h2, hwt, Odd.neg_one_zpow ⟨s, hs⟩]
      field_simp; norm_num
  · have hw1 : w ^ 2 ≠ 1 := by rw [hw2, Ne, cexp_two_pi_div_eq_one_iff hn]; exact hdiv
    have hwn : (w ^ 2) ^ n = 1 := by
      rw [hw2, ← Complex.exp_nat_mul, show (n : ℂ) * (2 * π * Complex.I * i / n) = i * (2 * π * Complex.I) by
        field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I i
    rw [geom_sum_eq hw1 n, hwn, sub_self, zero_div, mul_zero, mul_zero]
    have h1 : ¬ ((2 * n : ℕ) : ℤ) ∣ i := fun h => hdiv (Dvd.dvd.trans ⟨2, by push_cast; ring⟩ h)
    have h2 : ¬ ((2 * n : ℕ) : ℤ) ∣ i - n := by
      intro h
      apply hdiv
      have : (n : ℤ) ∣ i - n := Dvd.dvd.trans ⟨2, by push_cast; ring⟩ h
      have := Int.dvd_add this (dvd_refl (n : ℤ))
      simpa using this
    rw [if_neg h1, if_neg h2]; ring

/-- For `H` of odd order `d` and index `m = 2n` in a cyclic group of order `md`, the index of `-1`
(namely `md/2`) is `n` modulo `m`. -/
theorem index_neg_one' {n d : ℕ} (hd : Odd d) : (2 * n * d / 2) % (2 * n) = n % (2 * n) := by
  obtain ⟨e, rfl⟩ := hd
  rw [show 2 * n * (2 * e + 1) / 2 = n + 2 * n * e by
    rw [show 2 * n * (2 * e + 1) = 2 * (n + 2 * n * e) by ring]; omega]
  rw [Nat.add_mul_mod_self_left]

end SubgroupDedekind
