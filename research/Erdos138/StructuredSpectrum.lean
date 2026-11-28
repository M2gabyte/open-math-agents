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

end Erdos138StructuredSpectrum
