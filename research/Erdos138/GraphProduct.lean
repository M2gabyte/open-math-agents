import Mathlib

/-!
# Simultaneously additive restrictions of derivative frequencies

W. T. Gowers, *A new proof of Szemerédi's theorem* (2001), Propositions 12.1
and 14.1 and Lemma 14.2. All Fourier coefficients use the negative-sign DFT.
-/

namespace E138.GraphProduct

open Finset
open scoped BigOperators ComplexConjugate

variable {P : ℕ} [NeZero P]

-- The normalized Parseval calculation from Fourier.lean, included for standalone checking.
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

/-- Cauchy–Schwarz against a function in the unit disk. -/
private lemma correlation_sq_le {X : Type*} [Fintype X] [Nonempty X]
    (f K : X → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖𝔼 x, f x * K x‖ ^ 2 ≤ 𝔼 x, ‖K x‖ ^ 2 := by
  have h : ‖𝔼 x, f x * K x‖ ≤ 𝔼 x, ‖K x‖ := by
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    refine expect_le_expect fun x _ ↦ ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf x)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  simpa using expect_mul_sq_le_sq_mul_sq univ (fun _ : X ↦ (1 : ℝ)) (fun x ↦ ‖K x‖)

/-- Expand a mean square into pair correlations and take absolute values. -/
private lemma mean_square_sum_le {X I : Type*} [Fintype X]
    (S : Finset I) (A : I → X → ℂ) :
    (𝔼 x, ‖∑ p ∈ S, A p x‖ ^ 2) ≤
      ∑ p ∈ S, ∑ q ∈ S, ‖𝔼 x, A p x * conj (A q x)‖ := by
  have h : ((𝔼 x, ‖∑ p ∈ S, A p x‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ S, ∑ q ∈ S, 𝔼 x, A p x * conj (A q x) := by
    simp only [Complex.ofReal_expect, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      map_sum, sum_mul, mul_sum, expect_sum_comm]
    exact sum_comm
  calc
    _ = ‖((𝔼 x, ‖∑ p ∈ S, A p x‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (expect_nonneg fun _ _ ↦ sq_nonneg _)]
    _ = _ := congrArg norm h
    _ ≤ ∑ p ∈ S, ‖∑ q ∈ S, 𝔼 x, A p x * conj (A q x)‖ := norm_sum_le _ _
    _ ≤ _ := sum_le_sum fun _ _ ↦ norm_sum_le _ _

/-- The weighted count of ordered quadruples with equal sums under `g`.
Taking `g h = (h, σ h)` enforces additivity of the shifts and of every frequency. -/
noncomputable def weightedEnergy {H A : Type*} [Fintype H] [Add A] [DecidableEq A]
    (g : H → A) (w : H → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, if g a + g b = g c + g d then w a * w b * w c * w d else 0

/-- On a graph, a counted quadruple must preserve the shift sum and all frequency sums. -/
theorem weightedEnergy_graph {H I A : Type*} [Fintype H] [Fintype I] [Add A] [DecidableEq A]
    (k : H → A) (σ : H → I → A) (w : H → ℝ) :
    weightedEnergy (fun a ↦ (k a, σ a)) w =
      ∑ a, ∑ b, ∑ c, ∑ d, if k a + k b = k c + k d ∧
        ∀ i, σ a i + σ b i = σ c i + σ d i then w a * w b * w c * w d else 0 := by
  simp only [weightedEnergy, Prod.ext_iff, Prod.fst_add, Prod.snd_add, funext_iff, Pi.add_apply]

private lemma weighted_diff_cauchy {H A : Type*} [Fintype H] [Fintype A]
    [AddCommGroup A] [DecidableEq A] (g : H → A) (w : H → ℝ) (v : A → ℝ) :
    (∑ a, ∑ b, w a * w b * v (g a - g b)) ^ 2 ≤ weightedEnergy g w * ∑ t, v t ^ 2 := by
  classical
  let m (t : A) := ∑ a, ∑ b, if g a - g b = t then w a * w b else 0
  have groupBy (u : A → ℝ) :
      (∑ t, m t * u t) = ∑ a, ∑ b, w a * w b * u (g a - g b) := by
    simp only [m, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    simp
  have energy : (∑ t, m t ^ 2) = weightedEnergy g w := by
    simp only [sq]
    rw [groupBy m]
    simp only [m, mul_sum, mul_ite, mul_zero, weightedEnergy]
    apply sum_congr rfl
    intro a _
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro c _
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun d _ ↦ sum_congr rfl fun b _ ↦ ?_
    have he : g d - g b = g a - g c ↔ g a + g b = g c + g d := by
      rw [sub_eq_sub_iff_add_eq_add]
      abel_nf
      tauto
    by_cases h : g d - g b = g a - g c
    · rw [if_pos h, if_pos (he.mp h)]
      ring
    · rw [if_neg h, if_neg (fun e ↦ h (he.mpr e))]
  rw [← groupBy, ← energy]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- The weighted Gram bound. The test functions and atoms have norm at most one,
while each nonnegative weight may be arbitrarily large. -/
private lemma weighted_gram {X H : Type*} [Fintype X] [Nonempty X] [Fintype H]
    (F : X → ℂ) (A : H → X → ℂ) (w : H → ℝ) (hw : ∀ h, 0 ≤ w h)
    (hF : ∀ x, ‖F x‖ ≤ 1) (hA : ∀ h x, ‖A h x‖ ≤ 1) :
    (∑ h, w h * ‖𝔼 x, F x * A h x‖ ^ 2) ^ 2 ≤
      ∑ a, ∑ b, w a * w b * ‖𝔼 x, A a x * conj (A b x)‖ := by
  let z (h : H) := 𝔼 x, F x * A h x
  let c (h : H) := (w h : ℂ) * conj (z h)
  let U (h : H) (x : X) := c h * A h x
  have hz (h) : ‖z h‖ ≤ 1 := by
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    refine expect_le univ_nonempty fun x _ ↦ ?_
    rw [norm_mul]
    exact mul_le_one₀ (hF x) (norm_nonneg _) (hA h x)
  have hc (h) : ‖c h‖ ≤ w h := by
    rw [show ‖c h‖ = w h * ‖z h‖ by
      simp only [c, norm_mul, Complex.norm_of_nonneg (hw h), Complex.norm_conj]]
    exact mul_le_of_le_one_right (hw h) (hz h)
  have hsingle (h) : (𝔼 x, F x * U h x) = ((w h * ‖z h‖ ^ 2 : ℝ) : ℂ) := by
    calc
      _ = c h * z h := by
        simp only [z, mul_expect]
        exact expect_congr rfl fun x _ ↦ by dsimp [U]; ring
      _ = _ := by
        rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
        dsimp only [c]
        ring
  have hsum : (𝔼 x, F x * ∑ h, U h x) = ((∑ h, w h * ‖z h‖ ^ 2 : ℝ) : ℂ) := by
    simp only [mul_sum, expect_sum_comm, hsingle, Complex.ofReal_sum]
  have hpair (a b) : ‖𝔼 x, U a x * conj (U b x)‖ ≤
      w a * w b * ‖𝔼 x, A a x * conj (A b x)‖ := by
    have e : (𝔼 x, U a x * conj (U b x)) =
        (c a * conj (c b)) * 𝔼 x, A a x * conj (A b x) := by
      rw [mul_expect]
      exact expect_congr rfl fun x _ ↦ by simp only [U, map_mul]; ring
    rw [e, norm_mul, norm_mul, Complex.norm_conj (c b)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hc a) (hc b) (norm_nonneg _) (hw a))
      (norm_nonneg _)
  calc
    _ = ‖𝔼 x, F x * ∑ h, U h x‖ ^ 2 := by
      rw [hsum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ ≤ _ := correlation_sq_le F _ hF
    _ ≤ _ := mean_square_sum_le univ U
    _ ≤ _ := sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ hpair a b

/-- Independent uniform averages factor over a finite product of coordinates. -/
private lemma expect_prod_independent {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (a : I → X → ℂ) :
    (𝔼 x : I → X, ∏ i, a i (x i)) = ∏ i, 𝔼 t, a i t := by
  classical
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Nat.cast_pow,
    prod_div_distrib, prod_const, card_univ, Fintype.prod_sum]

section Cyclic

local notation "G" => ZMod P

-- The shift (h, s*h) treats both coefficients at once. Taking s=0 yields a
-- horizontal correlation, while s=1 and F(x,y)=f(y) gives a first derivative.
private noncomputable def mixedCoeff (s : G) (F : G × G → ℂ) (h r : G) : ℂ :=
  fourierCoeff (fun y ↦ 𝔼 x, F (x, y) * conj (F (x - h, y - s * h))) r

private noncomputable def atom (s : G) (F : G × G → ℂ) (h r : G) (z : G × G) : ℂ :=
  ZMod.stdAddChar (-(z.2 * r)) * conj (F (z.1 - h, z.2 - s * h))

private lemma mixedCoeff_eq (s : G) (F : G × G → ℂ) (h r : G) :
    mixedCoeff s F h r = 𝔼 z : G × G, F z * atom s F h r z := by
  rw [mixedCoeff, fourierCoeff_eq_expect]
  simp_rw [mul_expect]
  rw [← univ_product_univ, expect_product, expect_comm]
  exact expect_congr rfl fun _ _ ↦ expect_congr rfl fun _ _ ↦ by simp only [atom]; ring

private lemma norm_atom_corr (s : G) (F : G × G → ℂ) (a b r t : G) :
    ‖𝔼 z, atom s F a r z * conj (atom s F b t z)‖ = ‖mixedCoeff s F (a - b) (r - t)‖ := by
  let ζ := ZMod.stdAddChar (-(s * b * (r - t)))
  have e : (𝔼 z, atom s F a r z * conj (atom s F b t z)) =
      ζ * mixedCoeff s F (a - b) (r - t) := by
    rw [mixedCoeff_eq, mul_expect]
    refine Fintype.expect_equiv (Equiv.subRight (b, s * b)) _ _ fun z ↦ ?_
    simp only [atom, ζ, Equiv.subRight_apply, Prod.fst_sub, Prod.snd_sub, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply, ← AddChar.map_neg_eq_conj, neg_neg]
    rw [show z.1 - b - (a - b) = z.1 - a by ring,
      show z.2 - s * b - s * (a - b) = z.2 - s * a by ring]
    have hχ : ZMod.stdAddChar (-(z.2 * r)) * ZMod.stdAddChar (z.2 * t) =
        ζ * ZMod.stdAddChar (-((z.2 - s * b) * (r - t))) := by
      dsimp only [ζ]
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    change _ = ζ * (F (z.1 - b, z.2 - s * b) * _)
    linear_combination conj (F (z.1 - a, z.2 - s * a)) * F (z.1 - b, z.2 - s * b) * hχ
  rw [e, norm_mul, AddChar.norm_apply, one_mul]

private lemma mixedCoeff_parseval_le (s : G) (F : G × G → ℂ) (hF : ∀ z, ‖F z‖ ≤ 1)
    (h : G) : ∑ r, ‖mixedCoeff s F h r‖ ^ 2 ≤ 1 := by
  unfold mixedCoeff
  rw [sum_norm_fourierCoeff_sq]
  refine expect_le univ_nonempty fun y _ ↦ pow_le_one₀ (norm_nonneg _) ?_
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  refine expect_le univ_nonempty fun x _ ↦ ?_
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_one₀ (hF _) (norm_nonneg _) (hF _)

private lemma energy_nonneg {H A : Type*} [Fintype H] [Add A] [DecidableEq A]
    (g : H → A) (w : H → ℝ) (hw : ∀ h, 0 ≤ w h) : 0 ≤ weightedEnergy g w := by
  unfold weightedEnergy
  refine sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ sum_nonneg fun c _ ↦ sum_nonneg fun d _ ↦ ?_
  split
  · exact mul_nonneg (mul_nonneg (mul_nonneg (hw a) (hw b)) (hw c)) (hw d)
  · exact le_rfl

/-- The tensor-product estimate with arbitrary nonnegative weights and simultaneous
frequency tests. Each fixed shift costs one Parseval bound per factor, hence one in total. -/
private theorem mixed_weighted_bound {I H : Type*} [Fintype I] [DecidableEq I] [Fintype H]
    (s : G) (F : I → G × G → ℂ) (hF : ∀ i z, ‖F i z‖ ≤ 1)
    (k : H → G) (σ : H → I → G) (w : H → ℝ) (hw : ∀ a, 0 ≤ w a) :
    (∑ a, w a * ∏ i, ‖mixedCoeff s (F i) (k a) (σ a i)‖ ^ 2) ^ 4 ≤
      weightedEnergy (fun a ↦ (k a, σ a)) w * (P : ℝ) := by
  classical
  let g (a : H) := (k a, σ a)
  let U (x : I → G × G) := ∏ i, F i (x i)
  let A (a : H) (x : I → G × G) := ∏ i, atom s (F i) (k a) (σ a i) (x i)
  let v (t : G × (I → G)) := ∏ i, ‖mixedCoeff s (F i) t.1 (t.2 i)‖
  have hU (x) : ‖U x‖ ≤ 1 := by
    simp only [U, norm_prod]
    exact prod_le_one (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hF i _)
  have hA (a x) : ‖A a x‖ ≤ 1 := by
    simp only [A, atom, norm_prod, norm_mul, AddChar.norm_apply, one_mul, Complex.norm_conj]
    exact prod_le_one (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hF i _)
  have hz (a) : ‖𝔼 x, U x * A a x‖ ^ 2 =
      ∏ i, ‖mixedCoeff s (F i) (k a) (σ a i)‖ ^ 2 := by
    simp only [U, A, ← prod_mul_distrib]
    rw [expect_prod_independent (fun i z ↦ F i z * atom s (F i) (k a) (σ a i) z)]
    simp only [← mixedCoeff_eq, norm_prod, prod_pow]
  have hpair (a b) : ‖𝔼 x, A a x * conj (A b x)‖ = v (g a - g b) := by
    simp only [A, map_prod, ← prod_mul_distrib]
    rw [expect_prod_independent (fun i z ↦ atom s (F i) (k a) (σ a i) z *
      conj (atom s (F i) (k b) (σ b i) z)), norm_prod]
    exact prod_congr rfl fun i _ ↦ norm_atom_corr s (F i) _ _ _ _
  have hgram := weighted_gram U A w hw hU hA
  simp only [hz, hpair] at hgram
  have hv : ∑ t, v t ^ 2 ≤ (P : ℝ) := by
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ _ : G, (1 : ℝ) := by
        apply sum_le_sum
        intro h _
        change (∑ r : I → G, (∏ i, ‖mixedCoeff s (F i) h (r i)‖) ^ 2) ≤ 1
        simp only [← prod_pow]
        rw [← Fintype.prod_sum (fun i r ↦ ‖mixedCoeff s (F i) h r‖ ^ 2)]
        exact prod_le_one (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
          (fun i _ ↦ mixedCoeff_parseval_le s (F i) (hF i) h)
      _ = _ := by simp [ZMod.card]
  calc
    _ = ((∑ a, w a * ∏ i, ‖mixedCoeff s (F i) (k a) (σ a i)‖ ^ 2) ^ 2) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) hgram 2
    _ ≤ _ := weighted_diff_cauchy g w v
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (energy_nonneg g w hw)

/-- The unnormalized Fourier transform in `y` of the horizontal correlation
`∑ x, F (x+h,y) * conj (F (x,y))` used in Proposition 14.1. -/
noncomputable def rowDFT (F : G × G → ℂ) (h r : G) : ℂ :=
  ZMod.dft (fun y ↦ ∑ x, F (x + h, y) * conj (F (x, y))) r

private lemma rowDFT_scale (F : G × G → ℂ) (h r : G) :
    rowDFT F h r = (P : ℂ) ^ 2 * mixedCoeff 0 F h r := by
  have shift (y : G) : (∑ x, F (x + h, y) * conj (F (x, y))) =
      ∑ x, F (x, y) * conj (F (x - h, y)) := by
    exact Fintype.sum_equiv (Equiv.addRight h) _ _ fun x ↦ by simp
  simp only [rowDFT, ZMod.dft_apply, smul_eq_mul, shift, mixedCoeff, fourierCoeff_eq_expect,
    Fintype.expect_eq_sum_div_card, ZMod.card, zero_mul, sub_zero, mul_div_assoc', ← sum_div]
  field_simp [NeZero.ne (P : ℂ)]

/-- Gowers's Proposition 14.1, with raw Fourier sums, `p` tests, and nonnegative weights. -/
theorem gowers_prop_14_1 (p : ℕ) (F : Fin p → G × G → ℂ) (hF : ∀ i z, ‖F i z‖ ≤ 1)
    (σ : G → Fin p → G) (w : G → ℝ) (hw : ∀ h, 0 ≤ w h) {α : ℝ} (hα : 0 ≤ α)
    (hmass : α * (P : ℝ) ^ (4 * p + 1) ≤
      ∑ h, w h * ∏ i, ‖rowDFT (F i) h (σ h i)‖ ^ 2) :
    α ^ 4 * (P : ℝ) ^ 3 ≤ weightedEnergy (fun h ↦ (h, σ h)) w := by
  have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  let M := ∑ h, w h * ∏ i, ‖mixedCoeff 0 (F i) h (σ h i)‖ ^ 2
  have scale (h : G) : (∏ i, ‖rowDFT (F i) h (σ h i)‖ ^ 2) =
      (P : ℝ) ^ (4 * p) * ∏ i, ‖mixedCoeff 0 (F i) h (σ h i)‖ ^ 2 := by
    simp only [rowDFT_scale, norm_mul, norm_pow, Complex.norm_natCast, mul_pow, prod_mul_distrib,
      prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  have hm : α * P ≤ M := by
    apply le_of_mul_le_mul_left (a := (P : ℝ) ^ (4 * p)) _ (pow_pos hP _)
    calc
      (P : ℝ) ^ (4 * p) * (α * P) = α * (P : ℝ) ^ (4 * p + 1) := by rw [pow_succ]; ring
      _ ≤ _ := hmass
      _ = _ := by
        simp only [M, scale, mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
  apply le_of_mul_le_mul_right (a := (P : ℝ)) _ hP
  calc
    α ^ 4 * (P : ℝ) ^ 3 * P = (α * P) ^ 4 := by ring
    _ ≤ M ^ 4 := pow_le_pow_left₀ (mul_nonneg hα hP.le) hm _
    _ ≤ _ := mixed_weighted_bound 0 F hF id σ w hw

/-- The normalized weighted derivative estimate (Proposition 12.1) on any finite
index set of shifts. This permits a weight supported on a common restriction domain. -/
theorem weighted_derivatives {H : Type*} [Fintype H] (p : ℕ) (F : Fin p → G → ℂ)
    (hF : ∀ i x, ‖F i x‖ ≤ 1) (k : H → G) (σ : H → Fin p → G)
    (w : H → ℝ) (hw : ∀ a, 0 ≤ w a) :
    (∑ a, w a * ∏ i, ‖ZMod.dft (fun x ↦ F i x * conj (F i (x - k a))) (σ a i) /
      (P : ℂ)‖ ^ 2) ^ 4 ≤ weightedEnergy (fun a ↦ (k a, σ a)) w * (P : ℝ) := by
  have h := mixed_weighted_bound (1 : G) (fun i (z : G × G) ↦ F i z.2)
    (fun i z ↦ hF i z.2) k σ w hw
  simpa only [mixedCoeff, one_mul, Fintype.expect_const, fourierCoeff] using h

open scoped Classical in
/-- A backward multiplicative face. An odd-cardinality vertex contributes the
complex conjugate of `f` at its shifted base point. -/
noncomputable def multiplicativeFace {V ι : Type*} [AddCommGroup V] (S : Finset ι)
    (f : V → ℂ) (h : ι → V) (x : V) : ℂ :=
  ∏ T ∈ S.powerset, if Even T.card then f (x - ∑ i ∈ T, h i)
    else conj (f (x - ∑ i ∈ T, h i))

theorem multiplicativeFace_insert {ι V : Type*} [DecidableEq ι] [AddCommGroup V]
    {j : ι} {S : Finset ι} (hj : j ∉ S) (h : ι → V) (f : V → ℂ) (x : V) :
    multiplicativeFace (insert j S) f h x =
      multiplicativeFace S f h x * conj (multiplicativeFace S f h (x - h j)) := by
  unfold multiplicativeFace
  rw [prod_powerset_insert hj, map_prod]
  congr 1
  refine prod_congr rfl fun T hT ↦ ?_
  have hjT := notMem_mono (mem_powerset.mp hT) hj
  rw [card_insert_of_notMem hjT, sum_insert hjT,
    show x - (h j + ∑ i ∈ T, h i) = x - h j - ∑ i ∈ T, h i by abel]
  by_cases he : Even T.card <;> simp [Nat.even_add_one, he]

private lemma face_congr_steps {ι V : Type*} [AddCommGroup V] (S : Finset ι)
    {h h' : ι → V} (hh : ∀ i ∈ S, h i = h' i) (f : V → ℂ) (x : V) :
    multiplicativeFace S f h x = multiplicativeFace S f h' x := by
  unfold multiplicativeFace
  refine prod_congr rfl fun T hT ↦ ?_
  rw [sum_congr rfl (fun i hi ↦ hh i (mem_powerset.mp hT hi))]

/-- Isolating any coordinate gives the first derivative of the complementary face. -/
theorem multiplicativeFace_update {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V]
    (y : ι → V) (j : ι) (r : V) (f : V → ℂ) (x : V) :
    multiplicativeFace univ f (Function.update y j r) x =
      multiplicativeFace (univ.erase j) f y x * conj (multiplicativeFace (univ.erase j) f y (x - r)) := by
  have he (t : V) : multiplicativeFace (univ.erase j) f (Function.update y j r) t =
      multiplicativeFace (univ.erase j) f y t :=
    face_congr_steps _ (fun _ hi ↦ Function.update_of_ne (ne_of_mem_erase hi) _ _) f t
  simpa only [insert_erase (mem_univ j), he, Function.update_self] using
    multiplicativeFace_insert (notMem_erase j univ) (Function.update y j r) f x

private lemma norm_face_le_one {ι V : Type*} [AddCommGroup V] (S : Finset ι) (h : ι → V)
    (f : V → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (x : V) : ‖multiplicativeFace S f h x‖ ≤ 1 := by
  simp only [multiplicativeFace, norm_prod]
  apply prod_le_one (fun _ _ ↦ norm_nonneg _)
  intro T _
  split <;> simpa only [Complex.norm_conj] using hf _

/-- Gowers's product property. A direction `j`, any number of parallel restrictions,
and any common subdomain `E` are allowed. The graph records every selected frequency. -/
def ProductProperty {k : ℕ} (B : Finset (Fin k → G)) (φ : B → G) (γ : ℝ) : Prop :=
  ∀ (j : Fin k) (p : ℕ) (y : Fin p → Fin k → G) (E : Finset G)
    (hE : ∀ a : E, ∀ i, Function.update (y i) j (a : G) ∈ B) (θ : E → ℝ),
    (∀ a, 0 ≤ θ a) →
    γ ^ (8 * p) * (∑ a, θ a) ^ 4 / (P : ℝ) ≤
      weightedEnergy (fun a : E ↦ ((a : G), fun i ↦ φ ⟨Function.update (y i) j (a : G), hE a i⟩)) θ

/-- Gowers's Lemma 14.2. A raw Fourier coefficient of magnitude at least
`γ * P` at each selected frequency gives the product property with parameter `γ`. -/
theorem gowers_lemma_14_2 (k : ℕ) (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (B : Finset (Fin k → G)) (φ : B → G) {γ : ℝ} (hγ : 0 ≤ γ)
    (hlarge : ∀ h : B, γ * (P : ℝ) ≤ ‖ZMod.dft (multiplicativeFace univ f (h : Fin k → G)) (φ h)‖) :
    ProductProperty B φ γ := by
  intro j p y E hE θ hθ
  let D (i : Fin p) := multiplicativeFace (univ.erase j) f (y i)
  let σ (a : E) (i : Fin p) := φ ⟨Function.update (y i) j (a : G), hE a i⟩
  let C (a : E) (i : Fin p) := ZMod.dft (fun x ↦ D i x * conj (D i (x - (a : G)))) (σ a i) / (P : ℂ)
  have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have hc (a : E) (i : Fin p) : γ ≤ ‖C a i‖ := by
    rw [show ‖C a i‖ = ‖ZMod.dft (fun x ↦ D i x * conj (D i (x - (a : G)))) (σ a i)‖ / P by
      simp only [C, norm_div, Complex.norm_natCast]]
    apply (le_div_iff₀ hP).2
    have h := hlarge ⟨Function.update (y i) j (a : G), hE a i⟩
    change γ * P ≤ ‖ZMod.dft (fun x ↦ multiplicativeFace univ f (Function.update (y i) j (a : G)) x)
      (σ a i)‖ at h
    simpa only [multiplicativeFace_update, D] using h
  have hprod (a : E) : γ ^ (2 * p) ≤ ∏ i, ‖C a i‖ ^ 2 := by
    calc
      _ = ∏ _ : Fin p, γ ^ 2 := by simp [pow_mul]
      _ ≤ _ := prod_le_prod (fun _ _ ↦ sq_nonneg _) (fun i _ ↦ pow_le_pow_left₀ hγ (hc a i) 2)
  have hm : γ ^ (2 * p) * ∑ a, θ a ≤ ∑ a, θ a * ∏ i, ‖C a i‖ ^ 2 := by
    rw [mul_comm, sum_mul]
    exact sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hprod a) (hθ a)
  apply (div_le_iff₀ hP).2
  calc
    γ ^ (8 * p) * (∑ a, θ a) ^ 4 = (γ ^ (2 * p) * ∑ a, θ a) ^ 4 := by
      rw [mul_pow, ← pow_mul, show (2 * p) * 4 = 8 * p by omega]
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hγ _) (sum_nonneg fun a _ ↦ hθ a)) hm 4
    _ ≤ _ := weighted_derivatives p D (fun i x ↦ norm_face_le_one _ _ _ hf x)
      (fun a : E ↦ (a : G)) σ θ hθ

/-- Lemma 14.2 for derivative frequencies selected using the normalized DFT. -/
theorem gowers_lemma_14_2_normalized (k : ℕ) (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (B : Finset (Fin k → G)) (φ : B → G) {γ : ℝ} (hγ : 0 ≤ γ)
    (hlarge : ∀ h : B, γ ≤ ‖ZMod.dft (multiplicativeFace univ f (h : Fin k → G)) (φ h) / (P : ℂ)‖) :
    ProductProperty B φ γ := by
  apply gowers_lemma_14_2 k f hf B φ hγ
  intro h
  have hh := hlarge h
  rw [norm_div, Complex.norm_natCast] at hh
  exact (le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos P) : (0 : ℝ) < P)).mp hh

end Cyclic


end E138.GraphProduct
