module

public import SubgroupDedekind.MailletCert

@[expose] public section

/-! # The Maillet determinants at levels 4 to 64 -/

namespace SubgroupDedekind

lemma maillet_eq_smul {n : ℕ} (hn : 0 < n) :
    maillet n = (1 / (2 * n : ℚ)) • (mailletInt n).map (Int.castRingHom ℚ) := by
  ext t j
  simp only [maillet, mailletInt, Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, eq_intCast, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
  have : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  push_cast
  ring

lemma det_maillet {n : ℕ} (hn : 0 < n) :
    (maillet n).det = (1 / (2 * n : ℚ)) ^ (n / 4) * ((mailletInt n).det : ℚ) := by
  rw [maillet_eq_smul hn, Matrix.det_smul, Fintype.card_fin]
  congr 1
  exact ((Int.castRingHom ℚ).map_det (mailletInt n)).symm

/-- **The Maillet determinants** (Paper VII, Lemma conjind, levels 4 to 64). With
`S = {j mod n : j ≡ 1 (mod 4)}` and `M = (⟨jt/n⟩ - 1/2)_{t,j ∈ S}`:
`det M = -1/4, 1/8, -1/16, -1/32, -17/64` for `n = 4, 8, 16, 32, 64`. -/
theorem maillet_dets' :
    (maillet 4).det = -1 / 4 ∧ (maillet 8).det = 1 / 8 ∧ (maillet 16).det = -1 / 16 ∧
    (maillet 32).det = -1 / 32 ∧ (maillet 64).det = -17 / 64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [det_maillet (by norm_num), det_mailletInt4]; norm_num
  · rw [det_maillet (by norm_num), det_mailletInt8]; norm_num
  · rw [det_maillet (by norm_num), det_mailletInt16]; norm_num
  · rw [det_maillet (by norm_num), det_mailletInt32]; norm_num
  · rw [det_maillet (by norm_num), det_mailletInt64]; norm_num

end SubgroupDedekind
