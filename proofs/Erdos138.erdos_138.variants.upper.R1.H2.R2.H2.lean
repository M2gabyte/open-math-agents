import OMAReductions.R_Erdos138_erdos_138_variants_upper_R1_H2_R2
import Mathlib

/-!
# A Fourier density increment on an ordinary arithmetic progression

Dirichlet approximation gives a single step on which the chosen character rotates
slowly. Split the interval by this step and divide each residue class into blocks.
Triangle inequalities turn the Fourier coefficient into a lower bound for total
absolute discrepancy. The number of blocks controls the cost of the endpoints and
forces a long ordinary progression with the specified positive density increment.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace Erdos138Linear


section

/-- An ordinary arithmetic progression with coordinates `0, …, m - 1`. -/
def affineAPCell (a d m : ℕ) : Finset ℕ :=
  (range m).image fun t => a + t * d

private theorem geometry_affine_injective (a : ℕ) {d : ℕ} (hd : 0 < d) :
    Function.Injective (fun t : ℕ => a + t * d) :=
  fun _ _ h => Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)

theorem card_affineAPCell (a m : ℕ) {d : ℕ} (hd : 0 < d) :
    (affineAPCell a d m).card = m := by
  rw [affineAPCell, card_image_of_injective _ (geometry_affine_injective a hd), card_range]

private theorem geometry_card_inter_image (A I : Finset ℕ) (a : ℕ) {d : ℕ} (hd : 0 < d) :
    (A ∩ I.image (fun t => a + t * d)).card =
      (I.filter fun t => a + t * d ∈ A).card := by
  rw [inter_comm, ← filter_mem_eq_inter, filter_image,
    card_image_of_injective _ (geometry_affine_injective a hd)]

/-- When the first point is at least the step, all coordinates can be shifted by one. -/
theorem affineAPCell_eq_oneBased {a d : ℕ} (m : ℕ) (hda : d ≤ a) :
    affineAPCell a d m = (Icc 1 m).image (fun i => a - d + i * d) := by
  have hshift (t : ℕ) : a - d + (t + 1) * d = a + t * d := by
    rw [Nat.succ_mul]
    omega
  ext x
  simp only [affineAPCell, mem_image, mem_range, mem_Icc]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t + 1, ⟨by omega, by omega⟩, hshift t⟩
  · rintro ⟨i, ⟨hi, him⟩, rfl⟩
    cases i with
    | zero => omega
    | succ t => exact ⟨t, by omega, (hshift t).symm⟩

private theorem geometry_range_split {m : ℕ} (hm : 1 ≤ m) :
    range m = insert 0 (Icc 1 (m - 1)) := by
  ext i
  simp only [mem_range, mem_insert, mem_Icc]
  omega

/-- Positive coordinates recover the tail. The only possible lost hit is the first point. -/
theorem affineAPCell_tail_count (A : Finset ℕ) (a : ℕ) {d m : ℕ} (hd : 0 < d) (hm : 1 ≤ m) :
    ((Icc 1 (m - 1)).filter fun i => a + i * d ∈ A).card +
      (if a ∈ A then 1 else 0) = (A ∩ affineAPCell a d m).card := by
  rw [affineAPCell, geometry_card_inter_image _ _ _ hd, geometry_range_split hm]
  by_cases ha : a ∈ A <;> simp [filter_insert, ha]

/-- Exact length, containment, and hit count for the positive-index representation of a cell. -/
theorem affineAPCell_reindex (A : Finset ℕ) {a d m N : ℕ} (hd : 0 < d) (hm : 1 ≤ m)
    (hcell : affineAPCell a d m ⊆ Icc 1 N) :
    let b := if d ≤ a then a - d else a
    let M := if d ≤ a then m else m - 1
    (∀ i ∈ Icc 1 M, b + i * d ∈ Icc 1 N) ∧
      ((Icc 1 M).filter fun i => b + i * d ∈ A).card +
        (if a < d ∧ a ∈ A then 1 else 0) = (A ∩ affineAPCell a d m).card := by
  dsimp only
  by_cases hda : d ≤ a
  · simp only [if_pos hda, not_lt_of_ge hda, false_and, if_false, add_zero]
    rw [affineAPCell_eq_oneBased m hda] at hcell ⊢
    exact ⟨fun i hi => hcell (mem_image_of_mem _ hi),
      (geometry_card_inter_image _ _ _ hd).symm⟩
  · simp only [if_neg hda, lt_of_not_ge hda, true_and]
    refine ⟨fun i hi => hcell (mem_image_of_mem _ (mem_range.mpr ?_)),
      affineAPCell_tail_count A a hd hm⟩
    have := (mem_Icc.mp hi).2
    omega

/-- The progression conclusion of Erdős 138 H2, with its original coordinate filter. -/
abbrev HasH2Progression (A : Finset ℕ) (N : ℕ) (δ η : ℝ) : Prop :=
  ∃ (a d M : ℕ), 1 ≤ d ∧ 1 ≤ M ∧ (N : ℝ) ^ η ≤ (M : ℝ) ∧
    (∀ i ∈ Icc 1 M, a + i * d ∈ Icc 1 N) ∧
    (δ + η) * (M : ℝ) ≤ (((Icc 1 M).filter fun i => a + i * d ∈ A).card : ℝ)

/-- Exact cell-to-H2 conversion. Only a discarded hit is charged to the density bound. -/
theorem h2_of_affineAPCell (A : Finset ℕ) {a d m N : ℕ} {δ η : ℝ}
    (hd : 0 < d) (hm : 2 ≤ m) (hcell : affineAPCell a d m ⊆ Icc 1 N) :
    let M := if d ≤ a then m else m - 1
    let lost : ℕ := if a < d ∧ a ∈ A then 1 else 0
    (N : ℝ) ^ η ≤ (M : ℝ) →
    (δ + η) * (M : ℝ) + (lost : ℝ) ≤ ((A ∩ affineAPCell a d m).card : ℝ) →
    HasH2Progression A N δ η := by
  dsimp only
  intro hlen hhits
  obtain ⟨hsub, hcount⟩ := affineAPCell_reindex A hd (by omega : 1 ≤ m) hcell
  refine ⟨_, d, _, hd, ?_, hlen, hsub, ?_⟩
  · split <;> omega
  · rw [← hcount, Nat.cast_add] at hhits
    exact le_of_add_le_add_right hhits

/-- Uniform sufficient margins when the relative sizes of the first point and step are unknown. -/
theorem h2_of_affineAPCell_margin (A : Finset ℕ) {a d m N : ℕ} {δ η : ℝ}
    (hd : 0 < d) (hm : 2 ≤ m) (hcell : affineAPCell a d m ⊆ Icc 1 N)
    (hlen : (N : ℝ) ^ η + 1 ≤ (m : ℝ))
    (hhits : (δ + η) * (m : ℝ) + max 0 (1 - (δ + η)) ≤
      ((A ∩ affineAPCell a d m).card : ℝ)) :
    HasH2Progression A N δ η := by
  apply h2_of_affineAPCell A hd hm hcell
  · split
    · linarith
    · rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      linarith
  · have hzero := le_max_left (0 : ℝ) (1 - (δ + η))
    have hone := le_max_right (0 : ℝ) (1 - (δ + η))
    by_cases hda : d ≤ a
    · simp only [if_pos hda, not_lt_of_ge hda, false_and, if_false, Nat.cast_zero, add_zero]
      linarith
    · simp only [if_neg hda, lt_of_not_ge hda, true_and, Nat.cast_sub (by omega : 1 ≤ m),
        Nat.cast_one]
      by_cases ha : a ∈ A <;> simp [ha] <;> linarith

private theorem geometry_exists_large_discrepancy {ι : Type*} {s : Finset ι} {D T : ι → ℝ}
    (hs : s.Nonempty) (hT : ∀ i ∈ s, 0 < T i) (hbalance : ∑ i ∈ s, D i = 0)
    (hbudget : 2 * (∑ i ∈ s, T i) ≤ ∑ i ∈ s, |D i|) :
    ∃ i ∈ s, T i ≤ D i := by
  have hsum : ∑ i ∈ s, 2 * T i ≤ ∑ i ∈ s, (|D i| + D i) := by
    rwa [← mul_sum, sum_add_distrib, hbalance, add_zero]
  obtain ⟨i, hi, h⟩ := exists_le_of_sum_le hs hsum
  refine ⟨i, hi, ?_⟩
  by_cases hsign : 0 ≤ D i
  · rw [abs_of_nonneg hsign] at h
    linarith
  · rw [abs_of_neg (lt_of_not_ge hsign)] at h
    linarith [hT i hi]

/-- A partition of `[1,N]` into ordinary AP cells yields H2 if its total absolute
discrepancy covers the density increment and a length allowance for each cell. -/
theorem h2_of_affineAPPartition {ι : Type*} (s : Finset ι) (a d m : ι → ℕ)
    (A : Finset ℕ) {N : ℕ} {δ η : ℝ}
    (hN : 1 ≤ N) (hA : A ⊆ Icc 1 N) (hδ : δ = (A.card : ℝ) / (N : ℝ)) (hη : 0 ≤ η)
    (hd : ∀ i ∈ s, 0 < d i)
    (hdis : (s : Set ι).PairwiseDisjoint (fun i => affineAPCell (a i) (d i) (m i)))
    (hcover : s.biUnion (fun i => affineAPCell (a i) (d i) (m i)) = Icc 1 N)
    (hbudget : 2 * (η * (N : ℝ) + (s.card : ℝ) * ((N : ℝ) ^ η + 1)) ≤
      ∑ i ∈ s, |((A ∩ affineAPCell (a i) (d i) (m i)).card : ℝ) - δ * (m i : ℝ)|) :
    HasH2Progression A N δ η := by
  let P (i : ι) := affineAPCell (a i) (d i) (m i)
  change (s : Set ι).PairwiseDisjoint P at hdis
  change s.biUnion P = Icc 1 N at hcover
  have hcard (i : ι) (hi : i ∈ s) : (P i).card = m i := card_affineAPCell _ _ (hd i hi)
  have hlengthNat : ∑ i ∈ s, m i = N := calc
    _ = ∑ i ∈ s, (P i).card := sum_congr rfl fun i hi => (hcard i hi).symm
    _ = (s.biUnion P).card := (card_biUnion hdis).symm
    _ = N := by rw [hcover, Nat.card_Icc]; omega
  have hdisA : (s : Set ι).PairwiseDisjoint (fun i => A ∩ P i) :=
    fun i hi j hj hij => (hdis hi hj hij).mono inter_subset_right inter_subset_right
  have hhitsNat : ∑ i ∈ s, (A ∩ P i).card = A.card := calc
    _ = (s.biUnion fun i => A ∩ P i).card := (card_biUnion hdisA).symm
    _ = A.card := by rw [← inter_biUnion, hcover, inter_eq_left.mpr hA]
  have hlength : ∑ i ∈ s, (m i : ℝ) = (N : ℝ) := by exact_mod_cast hlengthNat
  have hhits : ∑ i ∈ s, ((A ∩ P i).card : ℝ) = (A.card : ℝ) := by exact_mod_cast hhitsNat
  let D (i : ι) := ((A ∩ P i).card : ℝ) - δ * (m i : ℝ)
  have hbalance : ∑ i ∈ s, D i = 0 := by
    simp only [D, sum_sub_distrib, ← mul_sum, hhits, hlength, hδ]
    rw [div_mul_cancel₀ _ (by positivity), sub_self]
  let L := (N : ℝ) ^ η + 1
  have hL : 2 ≤ L := by
    have := Real.one_le_rpow (by exact_mod_cast hN : (1 : ℝ) ≤ N) hη
    dsimp [L]
    linarith
  let T (i : ι) := η * (m i : ℝ) + L
  have hT (i : ι) (_ : i ∈ s) : 0 < T i := by
    dsimp [T]
    linarith [mul_nonneg hη (Nat.cast_nonneg (α := ℝ) (m i))]
  have hsum : 2 * (∑ i ∈ s, T i) ≤ ∑ i ∈ s, |D i| := by
    simpa only [T, sum_add_distrib, ← mul_sum, hlength, sum_const, nsmul_eq_mul] using! hbudget
  have hs : s.Nonempty := by
    have h1 : 1 ∈ s.biUnion P := hcover ▸ mem_Icc.mpr ⟨le_rfl, hN⟩
    obtain ⟨i, hi, _⟩ := mem_biUnion.mp h1
    exact ⟨i, hi⟩
  obtain ⟨i, hi, hlarge⟩ := geometry_exists_large_discrepancy hs hT hbalance hsum
  change η * (m i : ℝ) + L ≤ ((A ∩ P i).card : ℝ) - δ * (m i : ℝ) at hlarge
  have hle : ((A ∩ P i).card : ℝ) ≤ (m i : ℝ) := by
    exact_mod_cast (card_le_card inter_subset_right).trans_eq (hcard i hi)
  have hδ₀ : 0 ≤ δ := by rw [hδ]; positivity
  have hlen : L ≤ (m i : ℝ) := by
    have hm₀ := Nat.cast_nonneg (α := ℝ) (m i)
    linarith [mul_nonneg hη hm₀, mul_nonneg hδ₀ hm₀]
  have hm : 2 ≤ m i := by exact_mod_cast hL.trans hlen
  have hcell : P i ⊆ Icc 1 N := hcover ▸ subset_biUnion_of_mem P hi
  apply h2_of_affineAPCell_margin A (hd i hi) hm hcell hlen
  have hmargin : max 0 (1 - (δ + η)) ≤ L := max_le (by linarith) (by linarith)
  change (δ + η) * (m i : ℝ) + max 0 (1 - (δ + η)) ≤ ((A ∩ P i).card : ℝ)
  rw [add_mul]
  linarith

end

section

/-- The floors of the square root and fourth root give the two scales for the
three-term density increment. -/
theorem k3_scales (N : ℕ) (η : ℝ) (hη : 0 < η) (hη_le : η ≤ 1 / 16)
    (hN : (64 / η) ^ 8 ≤ (N : ℝ)) :
    ∃ B J : ℕ, 0 < B ∧ 0 < J ∧
      2 * Real.pi * (J : ℝ) / (B : ℝ) ≤ η ∧
      ((B : ℝ) + (N : ℝ) / (J : ℝ)) * ((N : ℝ) ^ η + 1) ≤ η * (N : ℝ) := by
  let r := (N : ℝ) ^ (1 / 8 : ℝ)
  have hr₀ : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hpow (k : ℕ) : r ^ k = (N : ℝ) ^ ((1 / 8 : ℝ) * k) :=
    (Real.rpow_mul_natCast (Nat.cast_nonneg N) _ k).symm
  have hquarter : r ^ 2 = (N : ℝ) ^ (1 / 4 : ℝ) := by rw [hpow]; norm_num
  have hhalf : r ^ 4 = (N : ℝ) ^ (1 / 2 : ℝ) := by rw [hpow]; norm_num
  have hr8 : r ^ 8 = (N : ℝ) := by rw [hpow]; norm_num
  have hroot : 64 / η ≤ r :=
    le_of_pow_le_pow_left₀ (by decide : (8 : ℕ) ≠ 0) hr₀ (hN.trans_eq hr8.symm)
  have hηr : 64 ≤ η * r := by simpa only [mul_comm r η] using (div_le_iff₀ hη).mp hroot
  have hr₁ : 1 ≤ r := calc
    (1 : ℝ) ≤ 64 / η := (le_div_iff₀ hη).mpr (by linarith only [hη_le])
    _ ≤ r := hroot
  have hN₁ : (1 : ℝ) ≤ N := hr8 ▸ one_le_pow₀ hr₁

  let B := ⌊r ^ 4⌋₊
  let J := ⌊r ^ 2⌋₊
  have hfloor (s : ℝ) (hs : 1 ≤ s) :
      0 < ⌊s⌋₊ ∧ s / 2 ≤ (⌊s⌋₊ : ℝ) ∧ (⌊s⌋₊ : ℝ) ≤ s :=
    ⟨Nat.floor_pos.mpr hs, (Nat.div_two_lt_floor hs).le, Nat.floor_le (by linarith)⟩
  obtain ⟨hBpos, hBlower, hBupper⟩ := hfloor (r ^ 4) (one_le_pow₀ hr₁)
  obtain ⟨hJpos, hJlower, hJupper⟩ := hfloor (r ^ 2) (one_le_pow₀ hr₁)
  refine ⟨⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊, ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊, ?_⟩
  rw [← hhalf, ← hquarter]
  refine ⟨hBpos, hJpos, ?_, ?_⟩
  · apply (div_le_iff₀ (Nat.cast_pos.mpr hBpos : 0 < (B : ℝ))).mpr
    have hr₂ : r ≤ r ^ 2 := by
      simpa only [pow_one] using pow_le_pow_right₀ hr₁ (by decide : 1 ≤ 2)
    have hηr₂ : 16 ≤ η * r ^ 2 := calc
      (16 : ℝ) ≤ 64 := by norm_num
      _ ≤ η * r := hηr
      _ ≤ η * r ^ 2 := mul_le_mul_of_nonneg_left hr₂ hη.le
    calc
      2 * Real.pi * (J : ℝ) ≤ 8 * (J : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_four]) (Nat.cast_nonneg J)
      _ ≤ 8 * r ^ 2 := mul_le_mul_of_nonneg_left hJupper (by norm_num)
      _ ≤ η * (r ^ 4 / 2) := by
        nlinarith only [mul_le_mul_of_nonneg_right hηr₂ (sq_nonneg r)]
      _ ≤ η * (B : ℝ) := mul_le_mul_of_nonneg_left hBlower hη.le
  · have hquot : (N : ℝ) / J ≤ 2 * r ^ 6 := by
      apply (div_le_iff₀ (Nat.cast_pos.mpr hJpos : 0 < (J : ℝ))).mpr
      calc
        (N : ℝ) = (2 * r ^ 6) * (r ^ 2 / 2) := by rw [← hr8]; ring
        _ ≤ (2 * r ^ 6) * (J : ℝ) := mul_le_mul_of_nonneg_left hJlower (by positivity)
    have hsize : (B : ℝ) + (N : ℝ) / J ≤ 3 * r ^ 6 := by
      have hB : (B : ℝ) ≤ r ^ 6 := hBupper.trans (pow_le_pow_right₀ hr₁ (by decide : 4 ≤ 6))
      linarith only [hB, hquot]
    have hsmall : (N : ℝ) ^ η ≤ r :=
      Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hη_le])
    have hfactor : (N : ℝ) ^ η + 1 ≤ 2 * r := by linarith only [hsmall, hr₁]
    calc
      ((B : ℝ) + (N : ℝ) / J) * ((N : ℝ) ^ η + 1) ≤ (3 * r ^ 6) * (2 * r) :=
        mul_le_mul hsize hfactor (by positivity) (by positivity)
      _ = 6 * r ^ 7 := by ring
      _ ≤ (η * r) * r ^ 7 :=
        mul_le_mul_of_nonneg_right (by linarith only [hηr]) (by positivity)
      _ = η * (N : ℝ) := by rw [← hr8]; ring

end

section

variable {P : ℕ} [NeZero P]

/-- An integer displacement of `t` changes the phase by at most `2π |t / P|`. -/
private theorem stdAddChar_add_int_sub_le (a : ZMod P) (t : ℤ) :
    ‖ZMod.stdAddChar (a + (t : ZMod P)) - ZMod.stdAddChar a‖ ≤
      2 * Real.pi * |(t : ℝ) / (P : ℝ)| := by
  have hfactor : ZMod.stdAddChar (a + (t : ZMod P)) - ZMod.stdAddChar a =
      ZMod.stdAddChar a * (ZMod.stdAddChar (t : ZMod P) - 1) := by
    rw [AddChar.map_add_eq_mul, mul_sub, mul_one]
  rw [hfactor, norm_mul, AddChar.norm_apply, one_mul, ZMod.stdAddChar_coe]
  have hangle : 2 * (Real.pi : ℂ) * Complex.I * t / P =
      Complex.I * ((2 * Real.pi * ((t : ℝ) / P) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hangle]
  calc
    _ ≤ ‖2 * Real.pi * ((t : ℝ) / P)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]

/-- There is a positive step at most `B` along which the negative Fourier character varies by
at most `2π j / B` after `j` steps, uniformly in the starting point. -/
theorem exists_step_stdAddChar_oscillation (ξ : ZMod P) {B : ℕ} (hB : 0 < B) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ B ∧ ∀ a j : ℕ,
      ‖ZMod.stdAddChar (-(((a + j * q : ℕ) : ZMod P) * ξ)) -
        ZMod.stdAddChar (-((a : ZMod P) * ξ))‖ ≤ 2 * Real.pi * (j : ℝ) / (B : ℝ) := by
  obtain ⟨r, hr⟩ := ZMod.intCast_surjective (-ξ)
  let α : ℝ := (r : ℝ) / P
  obtain ⟨q, hq, hqB, happrox⟩ := Real.exists_nat_abs_mul_sub_round_le α hB
  let m : ℤ := round ((q : ℝ) * α)
  -- Subtracting the nearest multiple of P gives a short lift of the step's phase.
  let t : ℤ := (q : ℤ) * r - m * P
  have ht : (t : ZMod P) = (q : ZMod P) * (-ξ) := by
    simp only [t, Int.cast_sub, Int.cast_mul, Int.cast_natCast, hr, ZMod.natCast_self,
      mul_zero, sub_zero]
  have hsmall : |(t : ℝ) / P| ≤ 1 / (B : ℝ) := by
    have hratio : (t : ℝ) / P = (q : ℝ) * α - m := by
      simp only [t, α, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_div,
        mul_div_cancel_right₀ _ (NeZero.ne (P : ℝ)), mul_div_assoc]
    rw [hratio]
    exact happrox.trans (one_div_le_one_div_of_le (Nat.cast_pos.mpr hB) (by linarith))
  refine ⟨q, hq, hqB, fun a j ↦ ?_⟩
  have hphase : -(((a + j * q : ℕ) : ZMod P) * ξ) =
      -((a : ZMod P) * ξ) + (((j : ℤ) * t : ℤ) : ZMod P) := by
    simp only [Nat.cast_add, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ht]
    ring
  rw [hphase]
  calc
    _ ≤ 2 * Real.pi * |(((j : ℤ) * t : ℤ) : ℝ) / P| :=
      stdAddChar_add_int_sub_le _ _
    _ = (2 * Real.pi * j) * |(t : ℝ) / P| := by
      simp only [Int.cast_mul, Int.cast_natCast, mul_div_assoc, abs_mul, Nat.abs_cast, mul_assoc]
    _ ≤ (2 * Real.pi * j) * (1 / (B : ℝ)) := mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = _ := by ring

end

section

/-- In each consecutive group of `q * B` integers, take one progression per residue.
The pair consists of the group number and the residue of `x - 1` modulo `q`. -/
def linearBlockStart (q B : ℕ) (p : ℕ × ℕ) : ℕ :=
  1 + (p.2 + p.1 * B * q)

def linearBlockIndices (N q B : ℕ) : Finset (ℕ × ℕ) :=
  ((range (N / q / B + 1)) ×ˢ (range q)).filter fun p => linearBlockStart q B p ≤ N

def linearBlockLen (N q B : ℕ) (p : ℕ × ℕ) : ℕ :=
  min B ((N - linearBlockStart q B p) / q + 1)

/-- A zero-based ordinary AP, definitionally the affine cell used for density extraction. -/
def linearBlockCell (N q B : ℕ) (p : ℕ × ℕ) : Finset ℕ :=
  (range (linearBlockLen N q B p)).image fun t => linearBlockStart q B p + t * q

private def linearBlockKey (q B x : ℕ) : ℕ × ℕ :=
  ((x - 1) / q / B, (x - 1) % q)

private theorem linearBlock_param_lt {N q B t : ℕ} {p : ℕ × ℕ} (hq : 0 < q)
    (hp : linearBlockStart q B p ≤ N) :
    t < linearBlockLen N q B p ↔ t < B ∧ linearBlockStart q B p + t * q ≤ N := by
  rw [linearBlockLen, lt_min_iff, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hq]
  omega

private theorem linearBlock_key_at {q B t : ℕ} {p : ℕ × ℕ} (hq : 0 < q) (hB : 0 < B)
    (hr : p.2 < q) (ht : t < B) :
    linearBlockKey q B (linearBlockStart q B p + t * q) = p := by
  have hid : linearBlockStart q B p + t * q - 1 = p.2 + (t + p.1 * B) * q := by
    dsimp [linearBlockStart]
    rw [Nat.add_mul]
    omega
  apply Prod.ext
  · simp only [linearBlockKey, hid, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hr,
      Nat.zero_add, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt ht]
  · simp only [linearBlockKey, hid, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

private theorem linearBlock_mem_key {N q B x : ℕ} {p : ℕ × ℕ} (hq : 0 < q) (hB : 0 < B)
    (hp : p ∈ linearBlockIndices N q B) (hx : x ∈ linearBlockCell N q B p) :
    x ∈ Icc 1 N ∧ linearBlockKey q B x = p := by
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
  obtain ⟨hbox, hstart⟩ := mem_filter.mp hp
  have hr := mem_range.mp (mem_product.mp hbox).2
  obtain ⟨htB, htN⟩ := (linearBlock_param_lt hq hstart).mp (mem_range.mp ht)
  exact ⟨mem_Icc.mpr ⟨by dsimp [linearBlockStart]; omega, htN⟩,
    linearBlock_key_at hq hB hr htB⟩

/-- The nonempty residue blocks cover `[1,N]` disjointly. Each has length at most `B`,
and the number of blocks is at most `q + ⌊N / B⌋`, including the truncated final blocks. -/
theorem linearBlockPartition (N : ℕ) {q B : ℕ} (hq : 0 < q) (hB : 0 < B) :
    (∀ p ∈ linearBlockIndices N q B, 0 < linearBlockLen N q B p ∧ linearBlockLen N q B p ≤ B) ∧
    ((linearBlockIndices N q B : Finset _) : Set (ℕ × ℕ)).PairwiseDisjoint (linearBlockCell N q B) ∧
    (linearBlockIndices N q B).biUnion (linearBlockCell N q B) = Icc 1 N ∧
    (linearBlockIndices N q B).card ≤ q + N / B := by
  refine ⟨fun _ _ => ⟨lt_min hB (Nat.succ_pos _), min_le_left _ _⟩, ?_, ?_, ?_⟩
  · intro p hp p' hp' hne
    refine Finset.disjoint_left.mpr fun x hx hx' => hne ?_
    exact (linearBlock_mem_key hq hB hp hx).2.symm.trans (linearBlock_mem_key hq hB hp' hx').2
  · ext x
    constructor
    · intro hx
      obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp hx
      exact (linearBlock_mem_key hq hB hp hxp).1
    · intro hx
      obtain ⟨hx₁, hxN⟩ := mem_Icc.mp hx
      let p := linearBlockKey q B x
      let t := (x - 1) / q % B
      have hid : linearBlockStart q B p + t * q = x := calc
        _ = 1 + ((x - 1) % q + q * (t + B * ((x - 1) / q / B))) := by
          dsimp [linearBlockStart, p, linearBlockKey]
          ring
        _ = x := by dsimp [t]; rw [Nat.mod_add_div, Nat.mod_add_div]; omega
      have ha : linearBlockStart q B p ≤ N := by omega
      have hp : p ∈ linearBlockIndices N q B := by
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr (Nat.mod_lt _ hq)⟩, ha⟩
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.div_le_div_right (by omega : x - 1 ≤ N)))
      exact mem_biUnion.mpr ⟨p, hp, mem_image.mpr ⟨t, mem_range.mpr
        ((linearBlock_param_lt hq ha).mpr ⟨Nat.mod_lt _ hB, hid ▸ hxN⟩), hid⟩⟩
  · have hprod := (Nat.mul_le_mul_right q (Nat.div_mul_le_self (N / q) B)).trans
        (Nat.div_mul_le_self N q)
    have hquot : N / q / B * q ≤ N / B :=
      (Nat.le_div_iff_mul_le hB).mpr (by simpa only [Nat.mul_right_comm] using hprod)
    calc
      (linearBlockIndices N q B).card ≤ ((range (N / q / B + 1)) ×ˢ (range q)).card :=
        card_filter_le _ _
      _ = N / q / B * q + q := by simp [Nat.add_mul]
      _ ≤ q + N / B := by omega

private theorem linearTransfer_cell (Q : Finset ℕ) (v : ℕ → ℝ) (χ : ℕ → ℂ) (θ : ℂ) {σ : ℝ}
    (hv : ∀ x ∈ Q, |v x| ≤ 1) (hθ : ‖θ‖ = 1) (hosc : ∀ x ∈ Q, ‖χ x - θ‖ ≤ σ) :
    ‖∑ x ∈ Q, χ x * (v x : ℂ)‖ ≤ |∑ x ∈ Q, v x| + (Q.card : ℝ) * σ := by
  have hsplit : (∑ x ∈ Q, χ x * (v x : ℂ)) =
      θ * ((∑ x ∈ Q, v x : ℝ) : ℂ) + ∑ x ∈ Q, (χ x - θ) * (v x : ℂ) := by
    rw [Complex.ofReal_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  have herr : ‖∑ x ∈ Q, (χ x - θ) * (v x : ℂ)‖ ≤ (Q.card : ℝ) * σ := calc
    _ ≤ ∑ x ∈ Q, ‖(χ x - θ) * (v x : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ Q, σ := sum_le_sum fun x hx => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hv x hx)).trans (hosc x hx)
    _ = _ := by simp
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  simpa only [norm_mul, hθ, one_mul, Complex.norm_real, Real.norm_eq_abs] using
    add_le_add (le_refl ‖θ * ((∑ x ∈ Q, v x : ℝ) : ℂ)‖) herr

private theorem linearTransfer_supported_sum {P N : ℕ} [NeZero P] (hNP : N < P)
    (F : ZMod P → ℂ) (hsupp : ∀ x : ZMod P, x.val ∉ Icc 1 N → F x = 0) :
    (∑ x : ZMod P, F x) = ∑ n ∈ Icc 1 N, F (n : ZMod P) := by
  classical
  let S := (Icc 1 N).image (fun n : ℕ => (n : ZMod P))
  calc
    _ = ∑ x ∈ S, F x := (sum_subset (subset_univ S) fun x _ hx => hsupp x fun hv =>
      hx (mem_image.mpr ⟨x.val, hv, ZMod.natCast_zmod_val x⟩)).symm
    _ = _ := by
      apply sum_image
      intro n hn m hm he
      have hv := congrArg ZMod.val he
      simpa only [ZMod.val_natCast_of_lt ((mem_Icc.mp hn).2.trans_lt hNP),
        ZMod.val_natCast_of_lt ((mem_Icc.mp hm).2.trans_lt hNP)] using hv

/-- A normalized Fourier coefficient of a supported real function transfers to absolute
unweighted sums over any disjoint interval partition. Replacing the character by a unit
constant on each cell costs at most `σ * N` in the unnormalized sum. -/
theorem linearFourierTransfer {P N : ℕ} [NeZero P] (hNP : N < P) (f : ZMod P → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hsupp : ∀ x : ZMod P, x.val ∉ Icc 1 N → f x = 0)
    (ξ : ZMod P) {ι : Type*} (s : Finset ι) (Q : ι → Finset ℕ)
    (hdis : (s : Set ι).PairwiseDisjoint Q) (hcover : s.biUnion Q = Icc 1 N)
    (θ : ι → ℂ) {σ : ℝ} (hθ : ∀ i ∈ s, ‖θ i‖ = 1)
    (hosc : ∀ i ∈ s, ∀ x ∈ Q i, ‖ZMod.stdAddChar (-((x : ZMod P) * ξ)) - θ i‖ ≤ σ) :
    (P : ℝ) * ‖ZMod.dft (fun x => (f x : ℂ)) ξ / (P : ℂ)‖ - σ * N ≤
      ∑ i ∈ s, |∑ x ∈ Q i, f (x : ZMod P)| := by
  classical
  let χ (n : ℕ) := ZMod.stdAddChar (-((n : ZMod P) * ξ))
  let F (x : ZMod P) := ZMod.stdAddChar (-(x * ξ)) * (f x : ℂ)
  have hsum := linearTransfer_supported_sum hNP F (fun x hx => by simp [F, hsupp x hx])
  have hdft : ZMod.dft (fun x => (f x : ℂ)) ξ =
      ∑ i ∈ s, ∑ n ∈ Q i, χ n * (f (n : ZMod P) : ℂ) := by
    change (∑ x : ZMod P, F x) = _
    rw [hsum, ← hcover, sum_biUnion hdis]
  have hcard : (∑ i ∈ s, ((Q i).card : ℝ)) = N := by
    exact_mod_cast (show (∑ i ∈ s, (Q i).card) = N by rw [← card_biUnion hdis, hcover]; simp)
  rw [norm_div, Complex.norm_natCast, mul_div_cancel₀ _ (NeZero.ne (P : ℝ)), hdft]
  apply sub_le_iff_le_add.mpr
  calc
    _ ≤ ∑ i ∈ s, ‖∑ n ∈ Q i, χ n * (f (n : ZMod P) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, (|∑ n ∈ Q i, f (n : ZMod P)| + ((Q i).card : ℝ) * σ) :=
      sum_le_sum fun i hi => linearTransfer_cell (Q i) _ χ (θ i) (fun x _ => hf _) (hθ i hi) (hosc i hi)
    _ = _ := by rw [sum_add_distrib, ← sum_mul, hcard, mul_comm (N : ℝ)]

/-- Apply the character rotation estimate at step `q` to the explicit residue blocks.
Here `D` is the Dirichlet denominator bound and `B` is the chosen block length. -/
theorem linearBlockFourierTransfer {P N q B D : ℕ} [NeZero P] (hNP : N < P)
    (hq : 0 < q) (hB : 0 < B) (f : ZMod P → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hsupp : ∀ x : ZMod P, x.val ∉ Icc 1 N → f x = 0) (ξ : ZMod P)
    (hrot : ∀ a j : ℕ, ‖ZMod.stdAddChar (-(((a + j * q : ℕ) : ZMod P) * ξ)) -
      ZMod.stdAddChar (-((a : ZMod P) * ξ))‖ ≤ 2 * Real.pi * j / D) :
    (P : ℝ) * ‖ZMod.dft (fun x => (f x : ℂ)) ξ / (P : ℂ)‖ - (2 * Real.pi * B / D) * N ≤
      ∑ p ∈ linearBlockIndices N q B, |∑ x ∈ linearBlockCell N q B p, f (x : ZMod P)| := by
  obtain ⟨hlens, hdis, hcover, _⟩ := linearBlockPartition N hq hB
  apply linearFourierTransfer hNP f hf hsupp ξ _ _ hdis hcover
    (fun p => ZMod.stdAddChar (-((linearBlockStart q B p : ZMod P) * ξ)))
  · intro p _
    exact Circle.norm_coe _
  · intro p hp x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    apply (hrot _ t).trans
    have htB : (t : ℝ) ≤ B := by exact_mod_cast (mem_range.mp ht).le.trans (hlens p hp).2
    gcongr

end

end Erdos138Linear

open Erdos138Linear

theorem OMA.solution : OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2.H2 := by
  intro N P _ η hN hNP hη hη₁ hscale A hA δ f hcert
  classical
  change (∃ ξ : ZMod P, 4*η ≤ ‖ZMod.dft (fun x => (f x : ℂ)) ξ / (P : ℂ)‖) at hcert
  obtain ⟨ξ, hξ⟩ := hcert
  obtain ⟨B,J,hB,hJ,herror,hnumber⟩ := k3_scales N η hη (by linarith) hscale
  obtain ⟨q,hq,hqB,hrot⟩ := exists_step_stdAddChar_oscillation ξ hB
  let s := linearBlockIndices N q J
  let Q := linearBlockCell N q J
  let L := linearBlockLen N q J
  obtain ⟨_,hdis,hcover,hcount⟩ := linearBlockPartition N hq hJ
  have hδ₀ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := by
    apply (div_le_one (by exact_mod_cast hN : (0:ℝ) < N)).mpr
    exact_mod_cast (show A.card ≤ N by simpa using card_le_card hA)
  have hbdd (x : ZMod P) : |f x| ≤ 1 := by
    by_cases h : x.val ∈ A
    · simp only [f, if_pos h, if_pos (hA h), mul_one, abs_le]; constructor <;> linarith
    · by_cases hI : x.val ∈ Icc 1 N
      · simpa only [f, if_neg h, if_pos hI, mul_one, zero_sub, abs_neg, abs_of_nonneg hδ₀] using hδ₁
      · simp only [f, if_neg h, if_neg hI, mul_zero, sub_zero, abs_zero, zero_le_one]
  have hsupp (x : ZMod P) (h : x.val ∉ Icc 1 N) : f x = 0 := by
    simp only [f, if_neg (fun hx => h (hA hx)), if_neg h, mul_zero, sub_zero]
  have htransfer := linearBlockFourierTransfer (N := N) (P := P) (D := B) (by omega) hq hJ
    f hbdd hsupp ξ hrot
  have hn : N < P := by omega
  have hcountR : (s.card : ℝ) ≤ (q : ℝ) + ((N / J : ℕ) : ℝ) := by exact_mod_cast hcount
  have hdiv : ((N / J : ℕ) : ℝ) ≤ (N : ℝ) / J := by
    apply (le_div_iff₀ (by exact_mod_cast hJ : (0:ℝ)<J)).mpr
    exact_mod_cast Nat.div_mul_le_self N J
  have hc : (s.card : ℝ) ≤ (B : ℝ) + (N : ℝ) / J := by
    linarith only [hcountR, hdiv, (show (q : ℝ) ≤ B by exact_mod_cast hqB)]
  have hcells : (s.card : ℝ) * ((N : ℝ)^η + 1) ≤ η*N :=
    (mul_le_mul_of_nonneg_right hc (by positivity)).trans hnumber
  have hmass : (2*(N : ℝ))*(4*η) ≤ (P : ℝ)*‖ZMod.dft (fun x => (f x : ℂ)) ξ / (P : ℂ)‖ :=
    mul_le_mul (by exact_mod_cast hNP.le) hξ (by positivity) (by positivity)
  have hcost : (2*Real.pi*(J:ℝ)/(B:ℝ))*(N:ℝ) ≤ η*N :=
    mul_le_mul_of_nonneg_right herror (Nat.cast_nonneg _)
  have hlocal (i) (hi : i ∈ s) : (∑ x ∈ Q i, f (x : ZMod P)) =
      ((A ∩ Q i).card : ℝ) - δ*(L i : ℝ) := by
    have hsub : Q i ⊆ Icc 1 N := hcover ▸ subset_biUnion_of_mem Q hi
    have hcard : (Q i).card = L i := card_affineAPCell _ _ hq
    calc
      _ = ∑ x ∈ Q i, ((if x ∈ A then (1:ℝ) else 0) - δ) := by
        apply sum_congr rfl
        intro x hx
        have hii := hsub hx
        have hxP := (mem_Icc.mp hii).2.trans_lt hn
        simp only [f, ZMod.val_natCast_of_lt hxP, if_pos hii, mul_one]
      _ = _ := by simp only [sum_sub_distrib, sum_boole, filter_mem_eq_inter, sum_const,
          nsmul_eq_mul, hcard, inter_comm, mul_comm]
  have hsum : (∑ i ∈ s, |∑ x ∈ Q i, f (x : ZMod P)|) =
      ∑ i ∈ s, |((A ∩ Q i).card : ℝ) - δ*(L i : ℝ)| :=
    sum_congr rfl fun i hi => congrArg abs (hlocal i hi)
  change (P : ℝ)*‖ZMod.dft (fun x => (f x : ℂ)) ξ / (P : ℂ)‖ -
    (2*Real.pi*(J:ℝ)/(B:ℝ))*(N:ℝ) ≤ ∑ i ∈ s, |∑ x ∈ Q i, f (x : ZMod P)| at htransfer
  rw [hsum] at htransfer
  apply h2_of_affineAPPartition s (linearBlockStart q J) (fun _ => q) L A hN hA rfl hη.le
    (fun _ _ => hq) hdis hcover
  change 2*(η*(N:ℝ) + (s.card:ℝ)*((N:ℝ)^η + 1)) ≤
    ∑ i ∈ s, |((A ∩ Q i).card : ℝ) - δ*(L i : ℝ)|
  linarith only [hmass, hcost, htransfer, hcells, mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) N)]
