import OMAReductions.R_Erdos138_erdos_138_variants_upper_R1_H2_R2
import Mathlib

/-!
# The finite real U² inverse theorem

We use uniform expectations on `ZMod P` and Mathlib's negative-sign discrete Fourier
transform divided by `P`. With this normalization Parseval takes a sum over frequencies
and an average over the original group.
-/

namespace Erdos138Fourier

open scoped BigOperators ComplexConjugate

variable {P : ℕ} [NeZero P]

/-- The normalized Fourier coefficient at frequency `ξ`. -/
noncomputable def fourierCoeff (f : ZMod P → ℂ) (ξ : ZMod P) : ℂ :=
  ZMod.dft f ξ / (P : ℂ)

theorem fourierCoeff_eq_expect (f : ZMod P → ℂ) (ξ : ZMod P) :
    fourierCoeff f ξ = 𝔼 x, ZMod.stdAddChar (-(x * ξ)) * f x := by
  simp only [fourierCoeff, ZMod.dft_apply, smul_eq_mul, Fintype.expect_eq_sum_div_card,
    ZMod.card]

/-- Fourier inversion at zero with the normalized coefficients. -/
theorem sum_fourierCoeff (f : ZMod P → ℂ) : ∑ ξ, fourierCoeff f ξ = f 0 := by
  simp only [fourierCoeff, ← Finset.sum_div, ← ZMod.dft_apply_zero, ZMod.dft_dft,
    neg_zero, smul_eq_mul]
  exact mul_div_cancel_left₀ _ (NeZero.ne (P : ℂ))

/-- The autocorrelation at displacement `h`. -/
noncomputable def autocorrelation (f : ZMod P → ℂ) (h : ZMod P) : ℂ :=
  𝔼 x, conj (f x) * f (x + h)

/-- The Fourier transform of the autocorrelation is the squared magnitude of the transform. -/
theorem fourierCoeff_autocorrelation (f : ZMod P → ℂ) (ξ : ZMod P) :
    fourierCoeff (autocorrelation f) ξ = ((‖fourierCoeff f ξ‖ ^ 2 : ℝ) : ℂ) := by
  calc
    _ = 𝔼 x, 𝔼 h, ZMod.stdAddChar (-(h * ξ)) * (conj (f x) * f (x + h)) := by
      simp_rw [fourierCoeff_eq_expect, autocorrelation, Finset.mul_expect]
      exact Finset.expect_comm _ _ _
    _ = 𝔼 x, 𝔼 y, conj (ZMod.stdAddChar (-(x * ξ)) * f x) *
          (ZMod.stdAddChar (-(y * ξ)) * f y) := by
      refine Finset.expect_congr rfl fun x _ ↦ ?_
      refine Fintype.expect_equiv (Equiv.addLeft x) _ _ fun h ↦ ?_
      simp only [Equiv.coe_addLeft, map_mul, ← AddChar.map_neg_eq_conj, neg_neg]
      rw [show -(h * ξ) = x * ξ + -((x + h) * ξ) by ring, AddChar.map_add_eq_mul]
      ac_rfl
    _ = conj (fourierCoeff f ξ) * fourierCoeff f ξ := by
      rw [← Fintype.expect_mul_expect, fourierCoeff_eq_expect, map_expect]
    _ = _ := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]

/-- Parseval's identity for the normalized Fourier transform. -/
theorem sum_norm_fourierCoeff_sq (f : ZMod P → ℂ) :
    ∑ ξ, ‖fourierCoeff f ξ‖ ^ 2 = 𝔼 x, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  calc
    _ = ∑ ξ, fourierCoeff (autocorrelation f) ξ := by
      simp only [Complex.ofReal_sum, fourierCoeff_autocorrelation]
    _ = autocorrelation f 0 := sum_fourierCoeff _
    _ = _ := by
      simp only [autocorrelation, add_zero, Complex.ofReal_expect, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_conj_mul_self]

/-- The real parallelogram average is the mean square of the real autocorrelation. -/
theorem parallelogram_eq_expect_autocorrelation_sq (f : ZMod P → ℝ) :
    (𝔼 x, 𝔼 h, 𝔼 l, f x * f (x + h) * f (x + l) * f (x + h + l)) =
      𝔼 h, (𝔼 x, f x * f (x + h)) ^ 2 := by
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun h _ ↦ ?_
  rw [pow_two, Fintype.expect_mul_expect]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  refine Fintype.expect_equiv (Equiv.addLeft x) _ _ fun l ↦ ?_
  simp only [Equiv.coe_addLeft, add_right_comm x l h, mul_assoc]

/-- The real four-point average equals the fourth moment of the normalized Fourier coefficients. -/
theorem parallelogram_eq_sum_fourierCoeff_fourth (f : ZMod P → ℝ) :
    (𝔼 x, 𝔼 h, 𝔼 l, f x * f (x + h) * f (x + l) * f (x + h + l)) =
      ∑ ξ, ‖fourierCoeff (fun x ↦ (f x : ℂ)) ξ‖ ^ 4 := by
  let g (x : ZMod P) : ℂ := f x
  have hc (h : ZMod P) : autocorrelation g h = ((𝔼 x, f x * f (x + h) : ℝ) : ℂ) := by
    simp only [autocorrelation, g, Complex.conj_ofReal, Complex.ofReal_expect, Complex.ofReal_mul]
  calc
    _ = 𝔼 h, (𝔼 x, f x * f (x + h)) ^ 2 := parallelogram_eq_expect_autocorrelation_sq f
    _ = ∑ ξ, ‖fourierCoeff (autocorrelation g) ξ‖ ^ 2 := by
      simp only [sum_norm_fourierCoeff_sq, hc, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ = ∑ ξ, ‖fourierCoeff g ξ‖ ^ 4 := by
      apply Finset.sum_congr rfl
      intro ξ _
      rw [fourierCoeff_autocorrelation, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring

/-- The parallelogram average is bounded by the largest squared coefficient times the mean
square of `f`. -/
theorem parallelogram_le_max_fourierCoeff_sq_mul_energy (f : ZMod P → ℝ) :
    (𝔼 x, 𝔼 h, 𝔼 l, f x * f (x + h) * f (x + l) * f (x + h + l)) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun ξ ↦ ‖fourierCoeff (fun x ↦ (f x : ℂ)) ξ‖ ^ 2) *
        (𝔼 x, f x ^ 2) := by
  let g (x : ZMod P) : ℂ := f x
  let M := Finset.univ.sup' Finset.univ_nonempty (fun ξ ↦ ‖fourierCoeff g ξ‖ ^ 2)
  calc
    _ = ∑ ξ, ‖fourierCoeff g ξ‖ ^ 4 := parallelogram_eq_sum_fourierCoeff_fourth f
    _ ≤ ∑ ξ, M * ‖fourierCoeff g ξ‖ ^ 2 := by
      refine Finset.sum_le_sum fun ξ _ ↦ ?_
      have hξ : ‖fourierCoeff g ξ‖ ^ 2 ≤ M :=
        Finset.le_sup' (fun η ↦ ‖fourierCoeff g η‖ ^ 2) (Finset.mem_univ ξ)
      calc
        _ = ‖fourierCoeff g ξ‖ ^ 2 * ‖fourierCoeff g ξ‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hξ (sq_nonneg _)
    _ = M * (𝔼 x, f x ^ 2) := by
      rw [← Finset.mul_sum, sum_norm_fourierCoeff_sq]
      simp only [g, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- For a one-bounded real function, the largest squared coefficient bounds the four-point
average. -/
theorem parallelogram_le_max_fourierCoeff_sq (f : ZMod P → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    (𝔼 x, 𝔼 h, 𝔼 l, f x * f (x + h) * f (x + l) * f (x + h + l)) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun ξ ↦ ‖fourierCoeff (fun x ↦ (f x : ℂ)) ξ‖ ^ 2) := by
  refine (parallelogram_le_max_fourierCoeff_sq_mul_energy f).trans (mul_le_of_le_one_right ?_ ?_)
  · exact Finset.le_sup'_of_le _ (Finset.mem_univ (0 : ZMod P)) (sq_nonneg _)
  · exact Finset.expect_le Finset.univ_nonempty fun x _ ↦ (sq_le_one_iff_abs_le_one _).2 (hf x)

/-- A lower bound on the real parallelogram average is attained or exceeded by the squared
magnitude of some normalized Fourier coefficient. -/
theorem real_u2_inverse (f : ZMod P → ℝ) (hf : ∀ x, |f x| ≤ 1) {τ : ℝ}
    (hτ : τ ≤ 𝔼 x, 𝔼 h, 𝔼 l, f x * f (x + h) * f (x + l) * f (x + h + l)) :
    ∃ ξ : ZMod P, τ ≤ ‖ZMod.dft (fun x ↦ (f x : ℂ)) ξ / (P : ℂ)‖ ^ 2 := by
  obtain ⟨ξ, _, hξ⟩ := (Finset.le_sup'_iff Finset.univ_nonempty).mp
    (hτ.trans (parallelogram_le_max_fourierCoeff_sq f hf))
  exact ⟨ξ, hξ⟩

end Erdos138Fourier

theorem OMA.solution : OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2.H1 := by
  intro P _ g hg σ hσ
  exact Erdos138Fourier.real_u2_inverse g hg hσ
