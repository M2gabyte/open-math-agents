import Erdos138.BSGGraph
import Erdos138.FreimanSelection

/-! # Gowers's Corollary 7.6 -/

open Finset E138.GraphEnergy Erdos138FreimanSelection
open scoped Pointwise

namespace E138.BSG

variable {P : ℕ} [Fact P.Prime]

/-- An energy-rich graph has an order-eight Freiman restriction of the stated size. -/
theorem gowers_7_6_strong (A : Finset (ZMod P)) (φ : ZMod P → ZMod P)
    (hA : A.Nonempty) {γ : ℝ} (hγ : 0 < γ)
    (hE : γ * (A.card : ℝ) ^ 3 ≤ ((graph A φ).addEnergy (graph A φ) : ℝ)) :
    ∃ B ⊆ A, B.Nonempty ∧ γ ^ 321 / 2 ^ 713 * (A.card : ℝ) ≤ B.card ∧
      IsAddFreimanHom 8 (B : Set _) Set.univ φ := by
  have he (S : Finset (ZMod P)) : frequencyGraph S (fun x => φ x) = graph S φ :=
    frequencyGraph_eq_image S φ
  obtain ⟨S, hSA, hS, hsize, hdiff⟩ := frequencyGraph_small_difference A (fun x => φ x)
    hA hγ (by simpa only [he] using hE)
  change (((frequencyGraph S (fun x => φ x)) - (frequencyGraph S (fun x => φ x))).card : ℝ)
    ≤ (2 ^ 22 / γ ^ 10) * (frequencyGraph S (fun x => φ x)).card at hdiff
  rw [he, graph_card] at hdiff
  obtain ⟨B, hBS, hB, hsel, hhom⟩ := gowers_7_5 8 (by decide) S φ hS hdiff
  refine ⟨B, hBS.trans hSA, hB, gowers_7_6_size_strong hγ hsize ?_, hhom⟩
  simpa only [Nat.cast_ofNat, show (8 : ℝ) * 8 = 64 by norm_num] using hsel

/-- Corollary 7.6 with the published constants. The empty domain is included. -/
theorem gowers_7_6 (A : Finset (ZMod P)) (φ : ZMod P → ZMod P) {γ : ℝ} (hγ : 0 < γ)
    (hE : γ * (A.card : ℝ) ^ 3 ≤ ((graph A φ).addEnergy (graph A φ) : ℝ)) :
    ∃ B ⊆ A, γ ^ 1164 / 2 ^ 1882 * (A.card : ℝ) ≤ B.card ∧
      IsAddFreimanHom 8 (B : Set _) Set.univ φ := by
  obtain rfl | hA := A.eq_empty_or_nonempty
  · exact ⟨∅, by simp, by simp, by simp⟩
  have hcap : ((graph A φ).addEnergy (graph A φ) : ℝ) ≤ (A.card : ℝ) ^ 3 := by
    exact_mod_cast (graph_card A φ) ▸ addEnergy_self_le_cube (graph A φ)
  have hγ₁ : γ ≤ 1 := le_of_mul_le_mul_right (by simpa using hE.trans hcap)
    (pow_pos (Nat.cast_pos.mpr hA.card_pos) 3)
  obtain ⟨B, hBA, _, hs, hf⟩ := gowers_7_6_strong A φ hA hγ hE
  exact ⟨B, hBA, (mul_le_mul_of_nonneg_right (gowers_7_6_density_le hγ.le hγ₁)
    (Nat.cast_nonneg A.card)).trans hs, hf⟩

set_option exponentiation.threshold 512 in
/-- Direct interface for the subtype-valued frequencies selected from a large cube.
At any ambient scale `N ≥ |A|`, the sharper vertical selection gives density
`γ^171 / 2^382`. The total map agrees with the input on all of `A`. -/
theorem freiman_restriction_of_ambient_graph_energy (A : Finset (ZMod P)) (φ : A → ZMod P)
    {N : ℕ} (hN : 0 < N) (hAN : A.card ≤ N) {γ : ℝ} (hγ : 0 < γ)
    (hE : γ * (N : ℝ) ^ 3 ≤ ((frequencyGraph A φ).addEnergy (frequencyGraph A φ) : ℝ)) :
    ∃ (B : Finset (ZMod P)) (ψ : ZMod P → ZMod P), B ⊆ A ∧ B.Nonempty ∧
      γ ^ 171 / 2 ^ 382 * (N : ℝ) ≤ B.card ∧
      (∀ x : A, ψ x = φ x) ∧ IsAddFreimanHom 8 (B : Set _) Set.univ ψ := by
  let ψ (x : ZMod P) := if hx : x ∈ A then φ ⟨x, hx⟩ else 0
  have hagree (x : A) : ψ x = φ x := dif_pos x.2
  obtain ⟨S, hSA, hS, hsize, hdiff⟩ :=
    frequencyGraph_small_difference_of_ambient_energy A φ hN hAN hγ hE
  have he : frequencyGraph S (fun x => φ ⟨x.1, hSA x.2⟩) = graph S ψ := by
    calc
      _ = frequencyGraph S (fun x => ψ x) :=
        congrArg (frequencyGraph S) (funext fun x => (hagree ⟨x.1, hSA x.2⟩).symm)
      _ = _ := frequencyGraph_eq_image S ψ
  dsimp only at hdiff
  rw [he, graph_card] at hdiff
  obtain ⟨B, hBS, hB, hsel, hhom⟩ := select_freiman 8 (by decide) S ψ hS hdiff
  have hsel' : (S.card : ℝ) / (32 * (2 ^ 22 / γ ^ 10) ^ 17) ≤ B.card := by
    simpa only [Nat.cast_ofNat, show (4 : ℝ) * 8 = 32 by norm_num] using hsel
  refine ⟨B, ψ, hBS.trans hSA, hB, ?_, hagree, hhom⟩
  calc
    _ = (γ / 8 * N) / (32 * (2 ^ 22 / γ ^ 10) ^ 17) := by
      rw [div_pow, ← pow_mul, ← pow_mul]
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right hsize (by positivity)
    _ ≤ _ := hsel'

end E138.BSG
