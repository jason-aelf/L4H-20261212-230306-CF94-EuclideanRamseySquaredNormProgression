import Target

theorem Ramsey.squaredNorm {n : ℕ} (a d : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖a + k • d‖ ^ 2 = ‖d‖ ^ 2 * (k : ℝ) ^ 2 + (2 * inner ℝ a d) * k + ‖a‖ ^ 2 := by
  rw [← Nat.cast_smul_eq_nsmul ℝ k, norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem wishpool_solution : wishpool_target_prop := by
  constructor
  · intro n M a d U _ hU
    refine ⟨2 * inner ℝ a d, ‖a‖ ^ 2, fun k => ?_⟩
    rw [Ramsey.squaredNorm, hU]
  · intro n a d R hR
    have h1 := Ramsey.squaredNorm a d 1
    have h2 := Ramsey.squaredNorm a d 2
    norm_num [one_nsmul] at h1 h2
    linarith only [h1, h2, hR]
