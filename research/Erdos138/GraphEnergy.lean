import Mathlib

/-!
# Additive energy of selected derivative frequencies

W. T. Gowers, *A new proof of Szemerédi's theorem* (2001), Proposition 6.1,
pp. 498–500. The Fourier transform in the statements is the negative-sign DFT
divided by the order of the cyclic group.
-/

namespace E138.GraphEnergy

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

/-- The normalized Fourier coefficient of the first multiplicative derivative at shift
`k` and frequency `ξ`, with Gowers's backward-shift convention. -/
noncomputable def derivativeCoeff (f : ZMod P → ℂ) (k ξ : ZMod P) : ℂ :=
  ZMod.dft (fun x ↦ f x * conj (f (x - k))) ξ / (P : ℂ)

private noncomputable def atom (f : ZMod P → ℂ) (p : ZMod P × ZMod P) (x : ZMod P) : ℂ :=
  ZMod.stdAddChar (-(x * p.2)) * conj (f (x - p.1))

private lemma derivativeCoeff_eq_expect_atom (f : ZMod P → ℂ) (p : ZMod P × ZMod P) :
    derivativeCoeff f p.1 p.2 = 𝔼 x, f x * atom f p x := by
  change fourierCoeff _ _ = _
  rw [fourierCoeff_eq_expect]
  exact expect_congr rfl fun x _ ↦ by simp only [atom]; ring

private lemma norm_atom (f : ZMod P → ℂ) (p : ZMod P × ZMod P) (x : ZMod P) :
    ‖atom f p x‖ = ‖f (x - p.1)‖ := by
  simp only [atom, norm_mul, AddChar.norm_apply, one_mul, Complex.norm_conj]

private lemma norm_derivativeCoeff_le_one (f : ZMod P → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (p : ZMod P × ZMod P) : ‖derivativeCoeff f p.1 p.2‖ ≤ 1 := by
  rw [derivativeCoeff_eq_expect_atom f p]
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply expect_le univ_nonempty
  intro x _
  rw [norm_mul, norm_atom]
  exact mul_le_one₀ (hf x) (norm_nonneg _) (hf _)

/-- The Gram coefficient of two modulated translates is a unit phase times the
derivative coefficient at their difference. -/
private lemma norm_atom_correlation (f : ZMod P → ℂ) (p q : ZMod P × ZMod P) :
    ‖𝔼 x, atom f p x * conj (atom f q x)‖ =
      ‖derivativeCoeff f (p.1 - q.1) (p.2 - q.2)‖ := by
  let ζ := ZMod.stdAddChar (-(q.1 * (p.2 - q.2)))
  have h : (𝔼 x, atom f p x * conj (atom f q x)) =
      ζ * derivativeCoeff f (p.1 - q.1) (p.2 - q.2) := by
    rw [derivativeCoeff_eq_expect_atom f (p.1 - q.1, p.2 - q.2), mul_expect]
    refine Fintype.expect_equiv (Equiv.subRight q.1) _ _ fun x ↦ ?_
    simp only [atom, ζ, Equiv.subRight_apply, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply, ← AddChar.map_neg_eq_conj, neg_neg]
    rw [show x - q.1 - (p.1 - q.1) = x - p.1 by abel]
    have hχ : ZMod.stdAddChar (-(x * p.2)) * ZMod.stdAddChar (x * q.2) =
        ZMod.stdAddChar (-(q.1 * (p.2 - q.2))) *
          ZMod.stdAddChar (-((x - q.1) * (p.2 - q.2))) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    linear_combination conj (f (x - p.1)) * f (x - q.1) * hχ
  rw [h, norm_mul]
  rw [AddChar.norm_apply, one_mul]

/-- Parseval on each shift gives a bound on the total mass of all derivative
coefficients on the time-frequency plane. -/
private lemma sum_plane_sq_le (f : ZMod P → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    (∑ p : ZMod P × ZMod P, ‖derivativeCoeff f p.1 p.2‖ ^ 2) ≤ (P : ℝ) := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ k : ZMod P, 𝔼 x, ‖f x * conj (f (x - k))‖ ^ 2 :=
      sum_congr rfl fun k _ ↦ sum_norm_fourierCoeff_sq _
    _ ≤ ∑ _ : ZMod P, (1 : ℝ) := by
      apply sum_le_sum
      intro k _
      apply expect_le univ_nonempty
      intro x _
      rw [norm_mul, Complex.norm_conj]
      exact pow_le_one₀ (by positivity) (mul_le_one₀ (hf x) (norm_nonneg _) (hf _))
    _ = _ := by simp [ZMod.card]

section Differences

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

private def diffCount (S : Finset A) (t : A) : ℕ :=
  ((S ×ˢ S).filter (fun p ↦ p.1 - p.2 = t)).card

private lemma sum_diffCount_sq (S : Finset A) :
    ∑ t, diffCount S t ^ 2 = S.addEnergy S := by
  let D := S ×ˢ S
  have hrev (t : A) : diffCount S t = (D.filter (fun p ↦ p.2 - p.1 = t)).card := by
    apply card_equiv (Equiv.prodComm A A)
    intro p
    simp [D, and_comm]
  calc
    _ = ∑ p ∈ D, diffCount S (p.1 - p.2) := by
      simpa only [sum_const, nsmul_eq_mul, Nat.cast_id, diffCount, sq, D] using
        (sum_fiberwise' D (fun p ↦ p.1 - p.2) (diffCount S))
    _ = ∑ p ∈ D, (D.filter (fun q ↦ p.1 + q.1 = p.2 + q.2)).card := by
      apply sum_congr rfl
      intro p _
      rw [hrev]
      congr 1
      ext q
      simp only [mem_filter]
      rw [sub_eq_sub_iff_add_eq_add]
      abel_nf
      tauto
    _ = _ := by
      change _ = ((D ×ˢ D).filter _).card
      simp only [card_filter, sum_product]

private lemma diff_cauchy (S : Finset A) (v : A → ℝ) :
    (∑ p ∈ S, ∑ q ∈ S, v (p - q)) ^ 2 ≤ (S.addEnergy S : ℝ) * ∑ t, v t ^ 2 := by
  have hgroup : (∑ t, (diffCount S t : ℝ) * v t) = ∑ p ∈ S, ∑ q ∈ S, v (p - q) := by
    simpa only [sum_const, nsmul_eq_mul, diffCount, sum_product] using
      (sum_fiberwise' (S ×ˢ S) (fun p ↦ p.1 - p.2) v)
  have hcount : (∑ t, (diffCount S t : ℝ) ^ 2) = (S.addEnergy S : ℝ) := by
    exact_mod_cast sum_diffCount_sq S
  rw [← hgroup, ← hcount]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

end Differences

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

/-- Weight each atom by the conjugate of its selected coefficient. Its correlation
with `f` contributes the squared magnitude of that coefficient. -/
private lemma mass_sq_le_sum_differences (f : ZMod P → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (S : Finset (ZMod P × ZMod P)) :
    (∑ p ∈ S, ‖derivativeCoeff f p.1 p.2‖ ^ 2) ^ 2 ≤
      ∑ p ∈ S, ∑ q ∈ S, ‖derivativeCoeff f (p.1 - q.1) (p.2 - q.2)‖ := by
  let c (p : ZMod P × ZMod P) := conj (derivativeCoeff f p.1 p.2)
  let A (p : ZMod P × ZMod P) (x : ZMod P) := c p * atom f p x
  have hsingle (p) : (𝔼 x, f x * A p x) = ((‖derivativeCoeff f p.1 p.2‖ ^ 2 : ℝ) : ℂ) := by
    calc
      _ = c p * (𝔼 x, f x * atom f p x) := by
        rw [mul_expect]
        exact expect_congr rfl fun x _ ↦ by dsimp [A]; ring
      _ = _ := by
        rw [← derivativeCoeff_eq_expect_atom f p, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_conj_mul_self]
  have hmass : (𝔼 x, f x * ∑ p ∈ S, A p x) =
      ((∑ p ∈ S, ‖derivativeCoeff f p.1 p.2‖ ^ 2 : ℝ) : ℂ) := by
    simp only [mul_sum, expect_sum_comm, hsingle, Complex.ofReal_sum]
  have hc (p) : ‖c p‖ ≤ 1 := by
    simpa only [c, Complex.norm_conj] using norm_derivativeCoeff_le_one f hf p
  have hpq (p q) : ‖𝔼 x, A p x * conj (A q x)‖ ≤
      ‖derivativeCoeff f (p.1 - q.1) (p.2 - q.2)‖ := by
    have h : (𝔼 x, A p x * conj (A q x)) =
        (c p * conj (c q)) * 𝔼 x, atom f p x * conj (atom f q x) := by
      rw [mul_expect]
      exact expect_congr rfl fun x _ ↦ by simp only [A, map_mul]; ring
    rw [h, norm_mul, norm_atom_correlation]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [norm_mul, Complex.norm_conj (c q)]
    exact mul_le_one₀ (hc p) (norm_nonneg _) (hc q)
  calc
    _ = ‖𝔼 x, f x * ∑ p ∈ S, A p x‖ ^ 2 := by
      rw [hmass, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ ≤ 𝔼 x, ‖∑ p ∈ S, A p x‖ ^ 2 := correlation_sq_le f _ hf
    _ ≤ _ := mean_square_sum_le S A
    _ ≤ _ := sum_le_sum fun p _ ↦ sum_le_sum fun q _ ↦ hpq p q

/-- The fourth power of the selected squared Fourier mass is bounded by the order
of the group times the additive energy of the selected shift-frequency pairs. -/
theorem selected_mass_fourth_le (f : ZMod P → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (S : Finset (ZMod P × ZMod P)) :
    (∑ p ∈ S, ‖derivativeCoeff f p.1 p.2‖ ^ 2) ^ 4 ≤
      (S.addEnergy S : ℝ) * P := by
  let v (p : ZMod P × ZMod P) := ‖derivativeCoeff f p.1 p.2‖
  calc
    _ = ((∑ p ∈ S, v p ^ 2) ^ 2) ^ 2 := by dsimp [v]; ring
    _ ≤ (∑ p ∈ S, ∑ q ∈ S, v (p - q)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (mass_sq_le_sum_differences f hf S) 2
    _ ≤ (S.addEnergy S : ℝ) * ∑ t, v t ^ 2 := diff_cauchy S v
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_plane_sq_le f hf) (Nat.cast_nonneg _)

/-- The graph in `ZMod P × ZMod P` of frequencies selected only on `B`. -/
def frequencyGraph (B : Finset (ZMod P)) (φ : B → ZMod P) : Finset (ZMod P × ZMod P) :=
  univ.map ⟨fun k : B ↦ ((k : ZMod P), φ k), fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h)⟩

omit [NeZero P] in
/-- The graph energy counts exactly the ordered quadruples in `B` for which both
coordinate sums agree. -/
theorem frequencyGraph_energy_eq_card (B : Finset (ZMod P)) (φ : B → ZMod P) :
    (frequencyGraph B φ).addEnergy (frequencyGraph B φ) =
      (univ.filter (fun q : (B × B) × (B × B) ↦
        (q.1.1 : ZMod P) + q.1.2 = (q.2.1 : ZMod P) + q.2.2 ∧
        φ q.1.1 + φ q.1.2 = φ q.2.1 + φ q.2.2)).card := by
  rw [addEnergy_eq_card_filter]
  simp only [frequencyGraph, ← prodMap_map_product, univ_product_univ, filter_map, card_map]
  congr 1
  ext q
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply, Prod.ext_iff]
  rfl

/-- Gowers's Proposition 6.1. If the sum of squared normalized derivative coefficients
over `B`, divided by `P`, is at least `α`, the graph has at least `α ^ 4 * P ^ 3`
ordered additive quadruples. -/
theorem gowers_prop_6_1 (f : ZMod P → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (B : Finset (ZMod P)) (φ : B → ZMod P) {α : ℝ} (hα : 0 ≤ α)
    (hmass : α ≤ (∑ k : B, ‖derivativeCoeff f k (φ k)‖ ^ 2) / (P : ℝ)) :
    α ^ 4 * (P : ℝ) ^ 3 ≤
      ((frequencyGraph B φ).addEnergy (frequencyGraph B φ) : ℝ) := by
  have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have h := selected_mass_fourth_le f hf (frequencyGraph B φ)
  simp only [frequencyGraph, sum_map] at h
  apply le_of_mul_le_mul_right (a := (P : ℝ)) _ hP
  calc
    α ^ 4 * (P : ℝ) ^ 3 * P = (α * P) ^ 4 := by ring
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hα hP.le) ((le_div_iff₀ hP).mp hmass) 4
    _ ≤ _ := h

/-- A density `δ` of shifts with selected squared coefficient at least `τ` gives
the mass lower bound `δ * τ` in Proposition 6.1. -/
theorem gowers_prop_6_1_of_many (f : ZMod P → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (B : Finset (ZMod P)) (φ : B → ZMod P) {δ τ : ℝ} (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hB : δ * P ≤ (B.card : ℝ)) (hlarge : ∀ k : B, τ ≤ ‖derivativeCoeff f k (φ k)‖ ^ 2) :
    (δ * τ) ^ 4 * (P : ℝ) ^ 3 ≤
      ((frequencyGraph B φ).addEnergy (frequencyGraph B φ) : ℝ) := by
  apply gowers_prop_6_1 f hf B φ (mul_nonneg hδ hτ)
  apply (le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos P) : (0 : ℝ) < P)).2
  calc
    δ * τ * (P : ℝ) = (δ * P) * τ := by ring
    _ ≤ (B.card : ℝ) * τ := mul_le_mul_of_nonneg_right hB hτ
    _ = ∑ _ : B, τ := by simp
    _ ≤ _ := sum_le_sum fun k _ ↦ hlarge k

/-- Proposition 6.1 with Gowers's unnormalized Fourier hypothesis and the literal
cardinality of the ordered additive quadruples. -/
theorem gowers_prop_6_1_unnormalized (f : ZMod P → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (B : Finset (ZMod P)) (φ : B → ZMod P) {α : ℝ} (hα : 0 ≤ α)
    (hmass : α * (P : ℝ) ^ 3 ≤
      ∑ k : B, ‖ZMod.dft (fun x ↦ f x * conj (f (x - k))) (φ k)‖ ^ 2) :
    α ^ 4 * (P : ℝ) ^ 3 ≤
      ((univ.filter (fun q : (B × B) × (B × B) ↦
        (q.1.1 : ZMod P) + q.1.2 = (q.2.1 : ZMod P) + q.2.2 ∧
        φ q.1.1 + φ q.1.2 = φ q.2.1 + φ q.2.2)).card : ℝ) := by
  rw [← frequencyGraph_energy_eq_card]
  apply gowers_prop_6_1 f hf B φ hα
  have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  simp only [derivativeCoeff, norm_div, Complex.norm_natCast, div_pow, ← sum_div, div_div]
  apply (le_div_iff₀ (mul_pos (pow_pos hP 2) hP)).2
  simpa only [← pow_succ] using hmass


end E138.GraphEnergy
