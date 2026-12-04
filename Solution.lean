module

public import SubgroupDedekind

public section

/-! Each theorem below has exactly the statement of its counterpart in `Challenge.lean` and is
proved from the development. -/

open Real Filter Topology Finset

noncomputable section

namespace SubgroupDedekind


/-- **The Maillet determinant at every level `2^a`** (companion paper, Theorem 2.9).
For `n = 2^{b+2}`, `det M = (-1)^{(2^b - 2)/2} ∏_{ψ odd} B_{1,ψ}/2`, the product over the odd
characters `ψ` modulo `n`, with truncated (natural-number) subtraction and division in the
exponent: it is `0` for `n = 4, 8` and `n/8 - 1` for `n ≥ 16`. The factorization is classical (Carlitz and Olson, Metsänkylä,
Tateyama, Wang, Okada, Girstmair; see the companion paper), here in a centred form for the set of
representatives `S = {j ≡ 1 (mod 4)}`. -/
theorem maillet_factorization (b : ℕ) :
    ((maillet (2 ^ (b + 2))).det : ℂ) = (-1) ^ ((2 ^ b - 2) / 2) *
      ∏ ψ ∈ univ.filter (fun ψ : MulChar (ZMod (2 ^ (b + 2))) ℂ => ψ (-1) = -1), bernoulliOne ψ / 2 :=
  maillet_factorization' b

/-- **The Maillet determinants** (companion paper, Corollary 2.11). With
`S = {j mod n : j ≡ 1 (mod 4)}` and `M = (⟨jt/n⟩ - 1/2)_{t,j ∈ S}`:
`det M = -1/4, 1/8, -1/16, -1/32, -17/64` for `n = 4, 8, 16, 32, 64`. -/
theorem maillet_dets :
    (maillet 4).det = -1 / 4 ∧ (maillet 8).det = 1 / 8 ∧ (maillet 16).det = -1 / 16 ∧
    (maillet 32).det = -1 / 32 ∧ (maillet 64).det = -17 / 64 :=
  maillet_dets' 

/-- **The cotangent formula** (companion paper, Theorem 3.5):
`∑_{a=1}^{k-1} cot(πa/k) cot(πah/k) = 4k s(h,k)` for `h` prime to `k`. -/
theorem cot_dedekind {k h : ℕ} (hk : 0 < k) (hcop : Nat.Coprime h k) :
    ∑ a ∈ Ico 1 k, Real.cot (π * a / k) * Real.cot (π * a * h / k) = 4 * k * (dedekindSum h k : ℝ) :=
  cot_dedekind' hk hcop

/-- **Dedekind sums at cube roots of unity.** If `k ∣ h² + h + 1`, then `s(h,k) = (k-1)/(12k)`. -/
theorem dedekindSum_order_three {k h : ℕ} (hk : 0 < k) (hdiv : k ∣ h ^ 2 + h + 1) :
    dedekindSum h k = ((k : ℚ) - 1) / (12 * k) :=
  dedekindSum_order_three' hk hdiv

/-- **Louboutin's Corollary 8.** For a prime `p` and the subgroup `H₃` of order `3` of `(ℤ/pℤ)ˣ`,
`N(H₃, p) = 12 S(H₃, p) - p = -1`. -/
theorem louboutin_order_three {p : ℕ} [hp : Fact p.Prime] (H : Subgroup (ZMod p)ˣ)
    (hH : Nat.card H = 3) : 12 * subgroupSum H - p = -1 :=
  louboutin_order_three' H hH

/-- **Parity-split orthogonality** (companion paper, Theorem 4.1). Let `m = 2n`.
Summing `ζ_m^{j i}` over the odd residues `j = 2l + 1` modulo `m` and dividing by `n = m/2` gives
`1` if `m ∣ i`, `-1` if `m ∣ i - n`, and `0` otherwise. With `i` the index of `a/b` modulo the
subgroup `H` of index `m` (so that `-1` has index `n`, see `index_neg_one`), this is
`(2/m) ∑_{χ odd, χ|H = 1} χ(a) χ̄(b) = 1_H(a/b) - 1_H(-a/b)`. -/
theorem parity_split {n : ℕ} (hn : 0 < n) (i : ℤ) :
    (1 / (n : ℂ)) * ∑ l ∈ range n, Complex.exp (2 * π * Complex.I * ((2 * l + 1) * i) / (2 * n)) =
      (if ((2 * n : ℕ) : ℤ) ∣ i then 1 else 0) - (if ((2 * n : ℕ) : ℤ) ∣ i - n then 1 else 0) :=
  parity_split' hn i

/-- At exact order `2^a` with `a ≥ 2`, the quadratic character `χ^{2^{a-1}}` is even and its Gauss
sum squares to `|F|`; hence `τ(χ)^{2^a} = |F| · ∏_{s<a-1} J(χ^{2^s}, χ^{2^s})^{2^{a-1-s}}`. -/
theorem gaussSum_quadratic_sq {F R : Type*} [Field F] [Fintype F] [DecidableEq F] [CommRing R] [IsDomain R]
    (χ : MulChar F R) {a : ℕ} (ha : 2 ≤ a) (hord : orderOf χ = 2 ^ a)
    {ψ : AddChar F R} (hψ : ψ.IsPrimitive) :
    (χ ^ 2 ^ (a - 1)) (-1) = 1 ∧ gaussSum (χ ^ 2 ^ (a - 1)) ψ ^ 2 = Fintype.card F ∧
    gaussSum χ ψ ^ 2 ^ a =
      Fintype.card F * ∏ s ∈ range (a - 1), jacobiSum (χ ^ 2 ^ s) (χ ^ 2 ^ s) ^ 2 ^ (a - 1 - s) :=
  gaussSum_quadratic_sq' χ ha hord hψ

/-- **The cross-term identity** (companion paper, Theorem 5.3). For distinct characters
`χ ≠ χ'` into `ℂ`: `τ(χ) · conj τ(χ') = χ'(-1) J(χ, χ̄') τ(χ χ̄')`. -/
theorem gaussSum_mul_star {F : Type*} [Field F] [Fintype F] {χ χ' : MulChar F ℂ} (h : χ ≠ χ') (ψ : AddChar F ℂ) :
    gaussSum χ ψ * star (gaussSum χ' ψ) =
      χ' (-1) * jacobiSum χ χ'⁻¹ * gaussSum (χ * χ'⁻¹) ψ :=
  gaussSum_mul_star' h ψ

end SubgroupDedekind
