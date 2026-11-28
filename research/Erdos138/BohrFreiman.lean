import Erdos138.BohrVolume
import Erdos138.BohrFreimanExtension
import Erdos138.BohrFreimanSpectrum

/-! # Gowers's Bohr extension and progression rigidity, Lemma 7.8 and Corollary 7.9 -/

open Finset Erdos138Bohr
open scoped Pointwise

namespace E138.BohrFreiman

variable {P : ℕ}

/-- The Bohr neighbourhood defined by the signed representatives lies inside `2A - 2A`. -/
theorem bohr_subset_two_add_sub_two [NeZero P] (A : Finset (ZMod P)) (hA : A.Nonempty) :
    bohr (largeSpectrum A) (density A / (32 * Real.pi)) ⊆ (A + A) - (A + A) :=
  fun _ hd => mem_two_add_sub_two_of_spectrum A hA (mem_bohr.mp hd)

/-- Gowers 7.8, also for maps into an arbitrary abelian group. -/
theorem gowers_7_8 [NeZero P] {H : Type*} [AddCommGroup H]
    (A : Finset (ZMod P)) (φ : ZMod P → H) (hA : A.Nonempty)
    (hf : IsAddFreimanHom 8 (A : Set _) Set.univ φ) :
    ((largeSpectrum A).card : ℝ) ≤ 16 / density A ^ 2 ∧
      let U := bohr (largeSpectrum A) (density A / (32 * Real.pi))
      ∃ ψ : ZMod P → H, ψ 0 = 0 ∧ IsAddFreimanHom 2 (U : Set _) Set.univ ψ ∧
        ∀ x ∈ A, ∀ y ∈ A, x - y ∈ U → φ x - φ y = ψ (x-y) := by
  obtain ⟨ψ, hzero, hψ, hdiff⟩ := extend_order_eight A φ hA hf
  exact ⟨card_largeSpectrum A hA, ψ, hzero,
    IsAddFreimanHom.subset (bohr_subset_two_add_sub_two A hA) hψ (Set.mapsTo_univ _ _),
    fun x hx y hy _ => (hdiff x hx y hy).symm⟩

/-- All signed multiples of a step in radius `ρ/m`, up to and including `±m`, lie in radius `ρ`. -/
theorem signed_mul_mem_bohr [NeZero P] {K : Finset (ZMod P)} {ρ : ℝ} {m : ℕ}
    (hm : 0 < m) {d : ZMod P} (hd : d ∈ bohr K (ρ / m)) (j : ℤ) (hj : j.natAbs ≤ m) :
    (j : ZMod P) * d ∈ bohr K ρ := by
  apply mem_bohr.mpr
  intro r hr
  have hcast : ((j * (r*d).valMinAbs : ℤ) : ZMod P) = r * (j * d) := by
    rw [Int.cast_mul, ZMod.coe_valMinAbs]
    ring
  have hj' : |(j : ℝ)| ≤ (m : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast hj
  calc
    _ ≤ |((j * (r*d).valMinAbs : ℤ) : ℝ)| := lift_bound _ _ hcast
    _ = |(j : ℝ)| * |((r*d).valMinAbs : ℝ)| := by rw [Int.cast_mul, abs_mul]
    _ ≤ (m : ℝ) * (ρ / m * P) := mul_le_mul hj' (mem_bohr.mp hd r hr) (abs_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by field_simp

/-- An order-two Freiman map fixing zero is linear in the integer parameter
on every centered progression in its domain, including repeated group elements. -/
theorem freiman_on_signed_multiples {U : Set (ZMod P)} (ψ : ZMod P → ZMod P)
    (hψ : IsAddFreimanHom 2 U Set.univ ψ) (hzero : ψ 0 = 0)
    {d : ZMod P} {m : ℕ} (hm : 0 < m)
    (hmem : ∀ j : ℤ, j.natAbs ≤ m → (j : ZMod P) * d ∈ U) (j : ℤ) (hj : j.natAbs ≤ m) :
    ψ ((j : ZMod P) * d) = (j : ZMod P) * ψ d := by
  have h0 : 0 ∈ U := by simpa using hmem 0 (by simp)
  have h1 : d ∈ U := by simpa using hmem 1 (show 1 ≤ m by omega)
  have hnatmem (n : ℕ) (hn : n ≤ m) : (n : ZMod P) * d ∈ U := by
    simpa only [Int.cast_natCast] using hmem (n : ℤ) hn
  have hadd {x y : ZMod P} (hx : x ∈ U) (hy : y ∈ U) (hxy : x+y ∈ U) :
      ψ (x+y) = ψ x + ψ y := by
    simpa only [hzero, add_zero] using hψ.add_eq_add hxy h0 hx hy (add_zero (x+y))
  have hn (n : ℕ) (hn : n ≤ m) : ψ ((n : ZMod P) * d) = (n : ZMod P) * ψ d := by
    induction n with
    | zero => simp [hzero]
    | succ n ih =>
      have hle := Nat.le_of_succ_le hn
      have hx := hnatmem n hle
      have hy : (n : ZMod P)*d + d ∈ U := by
        simpa only [Nat.cast_succ, add_mul, one_mul] using hnatmem (n+1) hn
      simp only [Nat.cast_succ, add_mul, one_mul, hadd hx h1 hy, ih hle]
  cases j with
  | ofNat n => simpa using hn n hj
  | negSucc n =>
    have hpos : ((n+1 : ℕ) : ZMod P) * d ∈ U := by simpa using hmem (n+1 : ℕ) hj
    have hneg : -(((n+1 : ℕ) : ZMod P) * d) ∈ U := by
      simpa only [Int.cast_negSucc, Nat.cast_succ, neg_mul] using hmem (Int.negSucc n) hj
    have he := hadd hneg hpos (by simpa using h0)
    rw [neg_add_cancel, hzero] at he
    have hn' := eq_neg_of_add_eq_zero_left he.symm
    rw [hn (n+1) hj] at hn'
    simpa only [Int.cast_negSucc, Nat.cast_succ, neg_mul] using hn'

/-- Gowers 7.9. The slope works simultaneously for every signed multiple of the selected step. -/
theorem gowers_7_9 [Fact P.Prime] (A : Finset (ZMod P)) (φ : ZMod P → ZMod P)
    (hA : A.Nonempty) (hf : IsAddFreimanHom 8 (A : Set _) Set.univ φ)
    {m : ℕ} (hm : 0 < m) {d : ZMod P}
    (hd : d ∈ bohr (largeSpectrum A) (density A / (32 * Real.pi * m))) :
    ∃ c : ZMod P, ∀ x ∈ A, ∀ y ∈ A, ∀ j : ℤ, j.natAbs ≤ m →
      x-y = (j : ZMod P)*d → φ x - φ y = c*(x-y) := by
  obtain ⟨_, ψ, hz, hψ, hdiff⟩ := gowers_7_8 A φ hA hf
  rw [← div_div] at hd
  have hmem := signed_mul_mem_bohr hm hd
  by_cases hd0 : d = 0
  · refine ⟨0, fun x _ y _ j _ he => ?_⟩
    have hxy : x = y := sub_eq_zero.mp (by simpa [hd0] using he)
    simp [hxy]
  refine ⟨ψ d / d, fun x hx y hy j hj he => ?_⟩
  calc
    φ x - φ y = ψ (x-y) := hdiff x hx y hy (he ▸ hmem j hj)
    _ = (j : ZMod P) * ψ d := he ▸ freiman_on_signed_multiples ψ hψ hz hm hmem j hj
    _ = _ := by rw [he]; field_simp

/-- On the intersection of `A` with any translate of the progression indexed
by `0,…,m`, the same difference law gives a single affine formula. -/
theorem affine_on_progression [Fact P.Prime] (A : Finset (ZMod P)) (φ : ZMod P → ZMod P)
    (hA : A.Nonempty) (hf : IsAddFreimanHom 8 (A : Set _) Set.univ φ)
    {m : ℕ} (hm : 0 < m) {d : ZMod P}
    (hd : d ∈ bohr (largeSpectrum A) (density A / (32 * Real.pi * m))) :
    ∃ c : ZMod P, ∀ a : ZMod P, ∃ b : ZMod P, ∀ i : ℕ, i ≤ m → a + (i : ZMod P)*d ∈ A →
      φ (a + (i : ZMod P)*d) = c * (a + (i : ZMod P)*d) + b := by
  obtain ⟨c, hc⟩ := gowers_7_9 A φ hA hf hm hd
  refine ⟨c, fun a => ?_⟩
  by_cases hex : ∃ i : ℕ, i ≤ m ∧ a + (i : ZMod P)*d ∈ A
  · obtain ⟨i₀, hi₀, hx₀⟩ := hex
    let x₀ := a + (i₀ : ZMod P)*d
    refine ⟨φ x₀ - c*x₀, fun i hi hx => ?_⟩
    have hj : ((i : ℤ) - i₀).natAbs ≤ m := by omega
    have he : a + (i : ZMod P)*d - x₀ = (((i : ℤ) - i₀ : ℤ) : ZMod P)*d := by
      push_cast
      dsimp only [x₀]
      ring
    have h := hc _ hx _ hx₀ _ hj he
    rw [mul_sub] at h
    linear_combination h
  · exact ⟨0, fun i hi hx => (hex ⟨i, hi, hx⟩).elim⟩

end E138.BohrFreiman
