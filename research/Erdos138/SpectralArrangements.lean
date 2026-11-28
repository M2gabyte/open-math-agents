import Erdos138.StructuredSpectrum
import Erdos138.GraphArrangements

/-! A large cube of arbitrary degree gives many congruent derivative cubes on
which the selected frequencies have the same alternating sum. -/

open Finset Erdos138Cube Erdos138StructuredSpectrum E138.GraphArrangements
open scoped BigOperators Classical

namespace Erdos138SpectralArrangements

theorem arrangements_of_large_cube {P : ℕ} [NeZero P] (n : ℕ) (f : ZMod P → ℂ)
    (hf : ∀ x, ‖f x‖≤1) {α : ℝ} (hα : 0≤α) (hbig : α≤cube (n+2) f) :
    let b := α/2
    let L := b^((1+2*n)*4^n)*(P:ℝ)^(3*n)
    ∃ (B : Finset (Fin n → ZMod P)) (φ : B → ZMod P),
      b*(P:ℝ)^n ≤ (B.card:ℝ) ∧
      (∀ h : B, b ≤ ‖ZMod.dft (face univ f (h:Fin n → ZMod P)) (φ h)/(P:ℂ)‖) ∧
      L ≤ ((respectedConfigurations B φ).card:ℝ) ∧ L ≤ ((respectedCubePairs B φ).card:ℝ) := by
  intro b L
  obtain ⟨B,φ,hB,hφ,hprod⟩ := product_property_of_large_cube n f hf hα hbig
  have hb : 0≤b := by dsimp [b]; positivity
  refine ⟨B,φ,hB,hφ,?_⟩
  have he : (1+2*n)*4^n = 4^n+2*n*4^n := by ring
  simpa only [L,he,pow_add] using respected_counts_of_density_lower_bound B φ hb hB hb hprod

end Erdos138SpectralArrangements

