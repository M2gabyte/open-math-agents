import Erdos138.BSG
import Erdos138.GraphEnergy

/-! # From graph energy to the small-difference input of Gowers's Lemma 7.5 -/

open Finset E138.GraphEnergy
open scoped Pointwise

namespace E138.BSG

variable {P : ℕ}

@[simp] theorem card_frequencyGraph (B : Finset (ZMod P)) (φ : B → ZMod P) :
    (frequencyGraph B φ).card = B.card := by
  simp [frequencyGraph]

theorem mem_frequencyGraph_iff {B : Finset (ZMod P)} {φ : B → ZMod P} {x y : ZMod P} :
    (x, y) ∈ frequencyGraph B φ ↔ ∃ hx : x ∈ B, φ ⟨x, hx⟩ = y := by
  constructor
  · intro h
    obtain ⟨⟨z, hz⟩, _, he⟩ := mem_map.mp h
    change (z, φ ⟨z, hz⟩) = (x, y) at he
    cases he
    exact ⟨hz, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact mem_map.mpr ⟨⟨x, hx⟩, mem_univ _, rfl⟩

/-- The graph of a total map restricted to a finset also has the ordinary image form. -/
theorem frequencyGraph_eq_image (B : Finset (ZMod P)) (φ : ZMod P → ZMod P) :
    frequencyGraph B (fun x => φ x) = B.image (fun x => (x, φ x)) := by
  ext ⟨x, y⟩
  rw [mem_frequencyGraph_iff, mem_image]
  constructor
  · rintro ⟨hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨z, hz, he⟩
    cases he
    exact ⟨hz, rfl⟩

/-- A subset of a frequency graph is exactly the graph of the original map on a subdomain. -/
theorem exists_restriction_of_subset_frequencyGraph {B₀ : Finset (ZMod P)} {φ : B₀ → ZMod P}
    {S : Finset (ZMod P × ZMod P)} (hS : S ⊆ frequencyGraph B₀ φ) :
    ∃ B₁ : Finset (ZMod P), ∃ h₁ : B₁ ⊆ B₀,
      frequencyGraph B₁ (fun x => φ ⟨x.1, h₁ x.2⟩) = S := by
  classical
  let B₁ := B₀.filter fun x => ∃ y, (x, y) ∈ S
  have h₁ : B₁ ⊆ B₀ := filter_subset _ _
  refine ⟨B₁, h₁, ?_⟩
  ext ⟨x, y⟩
  constructor
  · intro h
    obtain ⟨hx, hy⟩ := mem_frequencyGraph_iff.mp h
    obtain ⟨y', hy'S⟩ := (mem_filter.mp hx).2
    obtain ⟨_, hy'⟩ := mem_frequencyGraph_iff.mp (hS hy'S)
    exact hy'.symm.trans hy ▸ hy'S
  · intro h
    obtain ⟨hx, hy⟩ := mem_frequencyGraph_iff.mp (hS h)
    exact mem_frequencyGraph_iff.mpr ⟨mem_filter.mpr ⟨hx, y, h⟩, hy⟩

/-- At ambient scale `N`, energy at least `γ N³` gives a restriction of size at
least `γ N / 8` with relative difference constant `2²² / γ¹⁰`. -/
theorem frequencyGraph_small_difference_of_ambient_energy
    (B₀ : Finset (ZMod P)) (φ : B₀ → ZMod P) {N : ℕ} (hN : 0 < N) (hB₀ : B₀.card ≤ N)
    {γ : ℝ} (hγ : 0 < γ)
    (hE : γ * (N : ℝ) ^ 3 ≤ ((frequencyGraph B₀ φ).addEnergy (frequencyGraph B₀ φ) : ℝ)) :
    ∃ B₁ : Finset (ZMod P), ∃ h₁ : B₁ ⊆ B₀, B₁.Nonempty ∧
      (γ / 8) * (N : ℝ) ≤ B₁.card ∧
      let Γ₁ := frequencyGraph B₁ (fun x => φ ⟨x.1, h₁ x.2⟩)
      ((Γ₁ - Γ₁).card : ℝ) ≤ (2 ^ 22 / γ ^ 10) * Γ₁.card := by
  obtain ⟨S, hS, hSne, hsize, hdiff⟩ := small_difference_of_ambient_energy hN
    ((card_frequencyGraph B₀ φ).le.trans hB₀) hγ hE
  obtain ⟨B₁, h₁, he⟩ := exists_restriction_of_subset_frequencyGraph hS
  have hcard := (congrArg Finset.card he).symm.trans (card_frequencyGraph _ _)
  refine ⟨B₁, h₁, card_pos.mp (hcard ▸ hSne.card_pos), hcard ▸ hsize, ?_⟩
  dsimp only
  rw [he]
  calc
    _ ≤ 2 ^ 19 / γ ^ 9 * (N : ℝ) := hdiff
    _ = (2 ^ 22 / γ ^ 10) * (γ / 8 * N) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsize (by positivity)

/-- The graph input for Lemma 7.5, with energy measured relative to the original domain. -/
theorem frequencyGraph_small_difference (B₀ : Finset (ZMod P)) (φ : B₀ → ZMod P)
    (hB₀ : B₀.Nonempty) {γ : ℝ} (hγ : 0 < γ)
    (hE : γ * (B₀.card : ℝ) ^ 3 ≤
      ((frequencyGraph B₀ φ).addEnergy (frequencyGraph B₀ φ) : ℝ)) :
    ∃ B₁ : Finset (ZMod P), ∃ h₁ : B₁ ⊆ B₀, B₁.Nonempty ∧
      (γ / 8) * (B₀.card : ℝ) ≤ B₁.card ∧
      let Γ₁ := frequencyGraph B₁ (fun x => φ ⟨x.1, h₁ x.2⟩)
      ((Γ₁ - Γ₁).card : ℝ) ≤ (2 ^ 22 / γ ^ 10) * Γ₁.card :=
  frequencyGraph_small_difference_of_ambient_energy B₀ φ hB₀.card_pos le_rfl hγ hE

set_option exponentiation.threshold 800 in
/-- Combine the BSG size and the order-eight loss from Lemma 7.5. -/
theorem gowers_7_6_size_strong {γ m n t : ℝ} (hγ : 0 < γ)
    (hsize : γ / 8 * m ≤ n) (hsel : n / (64 * (2 ^ 22 / γ ^ 10) ^ 32) ≤ t) :
    γ ^ 321 / 2 ^ 713 * m ≤ t := by
  calc
    _ = (γ / 8 * m) / (64 * (2 ^ 22 / γ ^ 10) ^ 32) := by
      rw [div_pow, ← pow_mul, ← pow_mul]
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right hsize (by positivity)
    _ ≤ _ := hsel

/-- The stronger density from the graph selection dominates Gowers's printed density. -/
theorem gowers_7_6_density_le {γ : ℝ} (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    γ ^ 1164 / 2 ^ 1882 ≤ γ ^ 321 / 2 ^ 713 := by
  have hp : γ ^ 1164 ≤ γ ^ 321 := pow_le_pow_of_le_one hγ hγ₁ (by decide)
  have hd : (2 : ℝ) ^ 713 ≤ 2 ^ 1882 := pow_le_pow_right₀ (by norm_num) (by decide : 713 ≤ 1882)
  exact div_le_div₀ (pow_nonneg hγ 321) hp (by positivity) hd

/-- Recover the printed cardinality in Corollary 7.6. -/
theorem gowers_7_6_size {γ m n t : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hm : 0 ≤ m)
    (hsize : γ / 8 * m ≤ n) (hsel : n / (64 * (2 ^ 22 / γ ^ 10) ^ 32) ≤ t) :
    γ ^ 1164 / 2 ^ 1882 * m ≤ t :=
  (mul_le_mul_of_nonneg_right (gowers_7_6_density_le hγ.le hγ₁) hm).trans
    (gowers_7_6_size_strong hγ hsize hsel)

end E138.BSG
