import OMAReductions.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R1
import Mathlib

/-! Recovering a large Boolean cube from a positive proportion of Fourier-biased derivatives. -/

noncomputable section

/- A positive fraction of Fourier-biased real derivatives gives a lower bound on the cube average. -/

open Finset
open scoped BigOperators Classical ComplexConjugate

namespace Erdos138SpectralProof

private lemma expect_head_tail {G : Type*} [Fintype G] {n : ℕ}
    (F : (Fin (n + 1) → G) → ℝ) :
    (𝔼 h, F h) = 𝔼 v : G, 𝔼 t : Fin n → G, F (Fin.cons v t) := by
  classical
  calc
    _ = 𝔼 p : G × (Fin n → G), F (Fin.cons p.1 p.2) :=
      (Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (n+1) => G) _ _ (fun _ => rfl)).symm
    _ = _ := by
      simpa only [univ_product_univ] using
        (expect_product' (univ : Finset G) (univ : Finset (Fin n → G))
          (fun v t => F (Fin.cons v t)))

private lemma cube_head_tail {G : Type*} [AddCommMonoid G] {n : ℕ}
    (f : G → ℝ) (x v : G) (t : Fin n → G) :
    (∏ w : Fin (n+1) → Bool, f (x + ∑ j, if w j then Fin.cons v t j else 0)) =
      (∏ w : Fin n → Bool, f (x + v + ∑ j, if w j then t j else 0)) *
      (∏ w : Fin n → Bool, f (x + ∑ j, if w j then t j else 0)) := by
  classical
  let F (w : Fin (n+1) → Bool) := f (x + ∑ j, if w j then Fin.cons v t j else 0)
  change (∏ w, F w) = _
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).prod_comp F]
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  change (∏ w, F (Fin.cons true w)) * (∏ w, F (Fin.cons false w)) = _
  simp only [F, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, if_true, if_false,
    Bool.false_eq_true, zero_add, add_assoc]

/-- Splitting off two directions expresses any real cube average as an average of
four-point parallelogram counts of its remaining multiplicative derivatives. -/
private lemma cube_as_parallelograms {G : Type*} [AddCommMonoid G] [Fintype G]
    (n : ℕ) (f : G → ℝ) (D : (Fin n → G) → G → ℝ)
    (hD : ∀ t x, D t x = ∏ w : Fin n → Bool, f (x + ∑ j, if w j then t j else 0)) :
    (𝔼 x : G, 𝔼 h : Fin (n+2) → G,
      ∏ w : Fin (n+2) → Bool, f (x + ∑ j, if w j then h j else 0)) =
    𝔼 t : Fin n → G, 𝔼 x : G, 𝔼 v : G, 𝔼 u : G,
      D t x * D t (x+v) * D t (x+u) * D t (x+v+u) := by
  classical
  let B (t : Fin n → G) (x v u : G) := D t x * D t (x+v) * D t (x+u) * D t (x+v+u)
  calc
    _ = 𝔼 x : G, 𝔼 v : G, 𝔼 u : G, 𝔼 t : Fin n → G, B t x v u := by
      congr 1; funext x
      rw [expect_head_tail]
      congr 1; funext v
      rw [expect_head_tail]
      congr 1; funext u
      congr 1; funext t
      rw [cube_head_tail, cube_head_tail, cube_head_tail]
      simp only [← hD, B]; ring
    _ = 𝔼 x : G, 𝔼 v : G, 𝔼 t : Fin n → G, 𝔼 u : G, B t x v u := by
      congr 1; funext x; congr 1; funext v; apply Finset.expect_comm
    _ = 𝔼 x : G, 𝔼 t : Fin n → G, 𝔼 v : G, 𝔼 u : G, B t x v u := by
      congr 1; funext x; apply Finset.expect_comm
    _ = _ := Finset.expect_comm _ _ _

variable {P : ℕ} [NeZero P]

/-- The normalized Fourier coefficient at frequency `ξ`. -/
private noncomputable def fourierCoeff (f : ZMod P → ℂ) (ξ : ZMod P) : ℂ :=
  ZMod.dft f ξ / (P : ℂ)

private theorem fourierCoeff_eq_expect (f : ZMod P → ℂ) (ξ : ZMod P) :
    fourierCoeff f ξ = 𝔼 x, ZMod.stdAddChar (-(x * ξ)) * f x := by
  simp only [fourierCoeff, ZMod.dft_apply, smul_eq_mul, Fintype.expect_eq_sum_div_card,
    ZMod.card]

/-- Fourier inversion at zero with the normalized coefficients. -/
private theorem sum_fourierCoeff (f : ZMod P → ℂ) : ∑ ξ, fourierCoeff f ξ = f 0 := by
  simp only [fourierCoeff, ← Finset.sum_div, ← ZMod.dft_apply_zero, ZMod.dft_dft,
    neg_zero, smul_eq_mul]
  exact mul_div_cancel_left₀ _ (NeZero.ne (P : ℂ))

/-- The autocorrelation at displacement `h`. -/
private noncomputable def autocorrelation (f : ZMod P → ℂ) (h : ZMod P) : ℂ :=
  𝔼 x, conj (f x) * f (x + h)

/-- The Fourier transform of the autocorrelation is the squared magnitude of the transform. -/
private theorem fourierCoeff_autocorrelation (f : ZMod P → ℂ) (ξ : ZMod P) :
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
private theorem sum_norm_fourierCoeff_sq (f : ZMod P → ℂ) :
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
private theorem parallelogram_eq_expect_autocorrelation_sq (f : ZMod P → ℝ) :
    (𝔼 x, 𝔼 h, 𝔼 l, f x * f (x + h) * f (x + l) * f (x + h + l)) =
      𝔼 h, (𝔼 x, f x * f (x + h)) ^ 2 := by
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun h _ ↦ ?_
  rw [pow_two, Fintype.expect_mul_expect]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  refine Fintype.expect_equiv (Equiv.addLeft x) _ _ fun l ↦ ?_
  simp only [Equiv.coe_addLeft, add_right_comm x l h, mul_assoc]

/-- The real four-point average equals the fourth moment of the normalized Fourier coefficients. -/
private theorem parallelogram_eq_sum_fourierCoeff_fourth (f : ZMod P → ℝ) :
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

end Erdos138SpectralProof

/-- The reverse spectral bridge for the real cube of order n + 2. -/
theorem OMA.solution : OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R1.H3 := by
  intro n P _ f σ D hfreq
  let c (t : Fin n → ZMod P) (ξ : ZMod P) := ‖ZMod.dft (fun x ↦ (D t x : ℂ)) ξ / (P : ℂ)‖
  have hcube :
      (𝔼 x : ZMod P, 𝔼 h : Fin (n + 2) → ZMod P,
        ∏ v : Fin (n + 2) → Bool, f (x + ∑ i, if v i then h i else 0)) =
      𝔼 t : Fin n → ZMod P, ∑ ξ, c t ξ ^ 4 := by
    rw [Erdos138SpectralProof.cube_as_parallelograms n f D (fun _ _ ↦ rfl)]
    exact expect_congr rfl fun t _ ↦
      Erdos138SpectralProof.parallelogram_eq_sum_fourierCoeff_fourth (D t)
  rw [hcube]
  rcases le_total σ 0 with hσ | hσ
  · rw [pow_succ σ 2]
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg σ) hσ).trans (by positivity)
  let good (t : Fin n → ZMod P) := ∃ ξ, σ ≤ c t ξ ^ 2
  have hmass : σ ≤ 𝔼 t, if good t then (1 : ℝ) else 0 := by
    rw [Fintype.expect_eq_sum_div_card, sum_boole]
    exact (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).2 hfreq
  have hpoint (t : Fin n → ZMod P) :
      (if good t then (1 : ℝ) else 0) * σ ^ 2 ≤ ∑ ξ, c t ξ ^ 4 := by
    by_cases ht : good t
    · rw [if_pos ht, one_mul]
      obtain ⟨ξ, hξ⟩ := ht
      calc
        σ ^ 2 ≤ (c t ξ ^ 2) ^ 2 := (sq_le_sq₀ hσ (sq_nonneg _)).2 hξ
        _ = c t ξ ^ 4 := by ring
        _ ≤ _ := single_le_sum (f := fun η ↦ c t η ^ 4) (fun _ _ ↦ by positivity) (mem_univ ξ)
    · rw [if_neg ht, zero_mul]
      exact sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4
  calc
    σ ^ 3 = σ * σ ^ 2 := by ring
    _ ≤ (𝔼 t, if good t then (1 : ℝ) else 0) * σ ^ 2 :=
      mul_le_mul_of_nonneg_right hmass (sq_nonneg _)
    _ = 𝔼 t, (if good t then (1 : ℝ) else 0) * σ ^ 2 := expect_mul _ _ _
    _ ≤ _ := expect_le_expect fun t _ ↦ hpoint t
