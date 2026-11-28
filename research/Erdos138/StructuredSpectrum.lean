import Erdos138.ComplexCube
import Erdos138.GraphProduct

/-! The analytic input to Corollary 16.11: in every degree a large complex cube
gives a dense family of biased derivatives whose selected frequencies satisfy
Gowers's weighted product property on every coordinate. -/

open Finset Erdos138Cube E138.GraphProduct
open scoped BigOperators Classical

namespace Erdos138StructuredSpectrum

theorem product_property_of_large_cube {P : ℕ} [NeZero P] (n : ℕ) (f : ZMod P → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) {α : ℝ} (hα : 0≤α) (hbig : α ≤ cube (n+2) f) :
    ∃ (B : Finset (Fin n → ZMod P)) (φ : B → ZMod P),
      (α/2)*(P:ℝ)^n ≤ (B.card:ℝ) ∧
      (∀ h : B, α/2 ≤ ‖ZMod.dft (face univ f (h:Fin n → ZMod P)) (φ h)/(P:ℂ)‖) ∧
      ProductProperty B φ (α/2) := by
  obtain ⟨B,ψ,hB,hψ⟩ := select_derivative_frequencies n f hf hα hbig
  let φ (h : B) := ψ h
  have hcert (h : B) := hψ h h.property
  refine ⟨B,φ,?_,hcert,gowers_lemma_14_2_normalized n f hf B φ (by positivity) hcert⟩
  simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow] using hB

/-- The same structural certificate in the real, positive-direction convention
of the Erdős 138 reduction. -/
theorem product_property_of_real_cube {P : ℕ} [NeZero P] (n : ℕ) (f : ZMod P → ℝ)
    (hf : ∀ x, |f x|≤1) {α : ℝ} (hα : 0≤α)
    (hbig : α ≤ 𝔼 x : ZMod P, 𝔼 h : Fin (n+2) → ZMod P,
      ∏ w : Fin (n+2) → Bool, f (x+∑ j, if w j then h j else 0)) :
    ∃ (B : Finset (Fin n → ZMod P)) (φ : B → ZMod P),
      (α/2)*(P:ℝ)^n ≤ (B.card:ℝ) ∧
      (∀ h : B, α/2 ≤ ‖ZMod.dft (face univ (fun x => (f x:ℂ)) (h:Fin n → ZMod P)) (φ h)/(P:ℂ)‖) ∧
      ProductProperty B φ (α/2) := by
  apply product_property_of_large_cube n (fun x => (f x:ℂ)) _ hα
  · rwa [cube_real]
  · intro x
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hf x

noncomputable def spectrumGraph {P : ℕ} [NeZero P] (n : ℕ) (f : ZMod P → ℂ) (γ : ℝ) :
    Finset ((Fin n → ZMod P) × ZMod P) :=
  univ.filter fun p => γ ≤ ‖ZMod.dft (face univ f p.1) p.2/(P:ℂ)‖

/-- Product property for a multifunction in the sense used in Theorem 16.2.
It is imposed on every single-valued selection of any part of its graph. -/
def HasGraphProduct {P n : ℕ} [NeZero P]
    (Γ : Finset ((Fin n → ZMod P) × ZMod P)) (γ : ℝ) : Prop :=
  ∀ (B : Finset (Fin n → ZMod P)) (φ : B → ZMod P),
    (∀ t : B, ((t:Fin n → ZMod P),φ t) ∈ Γ) → ProductProperty B φ γ

theorem spectral_graph_product {P : ℕ} [NeZero P] (n : ℕ) (f : ZMod P → ℂ)
    (hf : ∀ x, ‖f x‖≤1) {γ : ℝ} (hγ : 0≤γ) : HasGraphProduct (spectrumGraph n f γ) γ := by
  intro B φ hφ
  apply gowers_lemma_14_2_normalized n f hf B φ hγ
  exact fun h => (mem_filter.mp (hφ h)).2

/-- Parseval bounds the total size of the derivative spectrum by γ⁻² Pⁿ.
This also applies when some of the derivative fibres have no large coefficient. -/
theorem spectral_graph_size {P : ℕ} [NeZero P] (n : ℕ) (f : ZMod P → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) {γ : ℝ} (hγ : 0 < γ) :
    ((spectrumGraph n f γ).card : ℝ) ≤ γ⁻¹^2*(P:ℝ)^n := by
  let c (h : Fin n → ZMod P) (j : ZMod P) := ‖ZMod.dft (face univ f h) j/(P:ℂ)‖
  let R (h : Fin n → ZMod P) := univ.filter fun j => γ≤c h j
  have hrow (h : Fin n → ZMod P) : γ^2*((R h).card:ℝ) ≤ 1 := by
    calc
      _ = ∑ _ ∈ R h, γ^2 := by simp [mul_comm]
      _ ≤ ∑ j ∈ R h, c h j^2 := sum_le_sum fun j hj =>
        pow_le_pow_left₀ hγ.le (mem_filter.mp hj).2 2
      _ ≤ ∑ j, c h j^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = 𝔼 x, ‖face univ f h x‖^2 := E138.sum_norm_fourierCoeff_sq _
      _ ≤ 1 := by
        apply expect_le univ_nonempty
        intro x _
        have hx := face_unit_bound univ f hf h x
        rw [sq]
        exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans hx
  have hcount : ((spectrumGraph n f γ).card:ℝ) = ∑ h : Fin n → ZMod P, ((R h).card:ℝ) := by
    calc
      _ = ∑ z : (Fin n → ZMod P) × ZMod P, if γ≤c z.1 z.2 then (1:ℝ) else 0 :=
        (sum_boole _ _).symm
      _ = _ := by rw [Fintype.sum_prod_type]; simp only [sum_boole, R]
  have htotal : γ^2*((spectrumGraph n f γ).card:ℝ) ≤ (P:ℝ)^n := by
    rw [hcount,mul_sum]
    calc
      _ ≤ ∑ _ : Fin n → ZMod P, (1:ℝ) := sum_le_sum fun h _ => hrow h
      _ = _ := by simp
  calc
    _ ≤ (P:ℝ)^n/γ^2 := (le_div_iff₀ (sq_pos_of_pos hγ)).mpr (by simpa only [mul_comm] using htotal)
    _ = _ := by rw [inv_pow]; ring

/-- All three inputs used before applying the structural theorem: the graph is small,
all of its restrictions have the product property, and its projection has large density. -/
theorem spectrum_inputs {P : ℕ} [NeZero P] (n : ℕ) (f : ZMod P → ℂ) (hf : ∀ x, ‖f x‖≤1)
    {α : ℝ} (hα : 0<α) (hbig : α≤cube (n+2) f) :
    let γ := α/2
    let Γ := spectrumGraph n f γ
    (Γ.card:ℝ) ≤ γ⁻¹^2*(P:ℝ)^n ∧ HasGraphProduct Γ γ ∧
    γ*(P:ℝ)^n ≤ ((Γ.image Prod.fst).card:ℝ) := by
  intro γ Γ
  obtain ⟨B,φ,hB,hcert,_⟩ := product_property_of_large_cube n f hf hα.le hbig
  refine ⟨spectral_graph_size n f hf (half_pos hα),spectral_graph_product n f hf (half_pos hα).le,
    hB.trans ?_⟩
  exact_mod_cast card_le_card (show B ⊆ Γ.image Prod.fst from fun x hx =>
    mem_image.mpr ⟨(x,φ ⟨x,hx⟩),mem_filter.mpr ⟨mem_univ _,hcert ⟨x,hx⟩⟩,rfl⟩)

end Erdos138StructuredSpectrum
