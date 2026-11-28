import Erdos138.BSG76
import Erdos138.SpectralGraph

/-! A large cubic moment produces an order-eight Freiman map of biased
frequencies on a dense set of shifts. -/

open Finset E138.BSG E138.GraphEnergy Erdos138SpectralGraph
open scoped Pointwise

namespace Erdos138CubicFreiman

set_option exponentiation.threshold 800 in
theorem freiman_frequencies_of_cube {P : ℕ} [Fact P.Prime] (f : ZMod P → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hbig : α ≤ Erdos138Cube.cube 3 f) :
    ∃ (B : Finset (ZMod P)) (ψ : ZMod P → ZMod P),
      (α/2)^2434*(P:ℝ) ≤ (B.card:ℝ) ∧
      (∀ x ∈ B, α/2 ≤ ‖derivativeCoeff f x (ψ x)‖) ∧
      IsAddFreimanHom 8 (B:Set _) Set.univ ψ := by
  let b := α/2
  have hb : 0 < b := half_pos hα
  have hb2 : b ≤ 1/2 := by dsimp [b]; linarith
  obtain ⟨A,φ,_,hφ,henergy⟩ := graph_energy_of_large_cube f hf hα.le hbig
  have hAN : A.card ≤ P := (card_le_univ A).trans_eq (ZMod.card P)
  obtain ⟨B,ψ,hBA,_,hB,hagree,hFreiman⟩ := freiman_restriction_of_ambient_graph_energy A φ
    (Fact.out : P.Prime).pos hAN (pow_pos hb 12) henergy
  refine ⟨B,ψ,?_,?_,hFreiman⟩
  · have hsmall : b^382 ≤ (1/2:ℝ)^382 := pow_le_pow_left₀ hb.le hb2 382
    change b^2434*(P:ℝ) ≤ (B.card:ℝ)
    calc
      _ = b^382*(b^12)^171*(P:ℝ) := by rw [← pow_mul,← pow_add]
      _ ≤ (1/2:ℝ)^382*(b^12)^171*(P:ℝ) := by gcongr
      _ = (b^12)^171/2^382*(P:ℝ) := by simp only [div_eq_mul_inv,one_mul,mul_comm,inv_pow]
      _ ≤ _ := hB
  · intro x hx
    rw [hagree ⟨x,hBA hx⟩]
    exact hφ ⟨x,hBA hx⟩

end Erdos138CubicFreiman
