import Erdos138.PolynomialDropLocalization
import Erdos138.PolynomialDropShapes

open Finset
open scoped BigOperators Classical

namespace E138.PolynomialDrop

/-- Centered directions of a box of odd side length `2*l+1` and common step `d`. -/
noncomputable def centeredBox {P : ℕ} [NeZero P] (k : ℕ) (d : (ZMod P)ˣ) (l : ℕ) :
    Finset (Fin k → ZMod P) :=
  univ.filter fun a => ∃ b : Fin k → ℤ, ∀ j, a j = d * (b j : ZMod P) ∧ |b j| ≤ l

/-- Balanced half-open intervals on the circle have widths between ℓ and ℓ+1. -/
theorem grid_parameters {k m P : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hsmall : m*m ≤ P) :
    ∃ ℓ M : ℕ, 0 < ℓ ∧ 0 < M ∧ ℓ ≤ m ∧ m ≤ 3*k*ℓ ∧ M*ℓ ≤ P ∧ P ≤ M*(ℓ+1) ∧
      P ≤ M*m := by
  let ℓ := m ⌈/⌉ (3*k)
  have h3 : 0 < 3*k := by omega
  have hlen : m ≤ 3*k*ℓ := (ceilDiv_le_iff_le_mul h3).mp (le_refl ℓ)
  have hp : 0 < ℓ := by
    by_contra! h
    have he : ℓ = 0 := by omega
    rw [he, Nat.mul_zero] at hlen
    omega
  have hle : ℓ ≤ m := (ceilDiv_le_iff_le_mul h3).mpr (Nat.le_mul_of_pos_left m h3)
  let M := P/ℓ
  have hM : ℓ ≤ M := (Nat.le_div_iff_mul_le hp).mpr ((Nat.mul_le_mul hle hle).trans hsmall)
  have hd : P%ℓ + ℓ*M = P := Nat.mod_add_div P ℓ
  have hi : P ≤ M*(ℓ+1) := by nlinarith only [hd, Nat.mod_lt P hp, hM]
  refine ⟨ℓ, M, hp, hp.trans_le hM, hle, hlen, Nat.div_mul_le_self P ℓ, hi, ?_⟩
  by_cases h : m = 1
  · have he : ℓ = 1 := by omega
    simp [M, he, h]
  · have h0 : 2 ≤ m := by omega
    have he : ℓ ≤ m-1 := (ceilDiv_le_iff_le_mul h3).mpr <|
      (show m ≤ 3*(m-1) by omega).trans (Nat.mul_le_mul_right _ (by omega))
    exact hi.trans (Nat.mul_le_mul_left M (by omega))

private noncomputable def width (P M : ℕ) : ℝ := P / (M : ℝ)

private theorem width_pos (P M : ℕ) [NeZero P] [NeZero M] : 0 < width P M :=
  div_pos (Nat.cast_pos.mpr (NeZero.pos P)) (Nat.cast_pos.mpr (NeZero.pos M))

private theorem width_mul (P M : ℕ) [NeZero M] : (M : ℝ) * width P M = P := by
  dsimp [width]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne M)]

private noncomputable def label {P : ℕ} (M : ℕ) (x : ZMod P) : ZMod M :=
  (⌊(x.val : ℝ) / width P M⌋₊ : ℕ)

private theorem label_int {P M : ℕ} [NeZero P] [NeZero M] (z : ℤ) :
    label M (z : ZMod P) = (⌊(z : ℝ) / width P M⌋ : ZMod M) := by
  let n := (z : ZMod P).val
  have hc : ((n : ℤ) : ZMod P) = (z : ZMod P) := by simp [n]
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (n : ℤ) z P).mp hc
  have hz : (z : ℝ) = n + (P : ℝ) * q := by
    have hh : (z : ℝ) - n = (P : ℝ) * q := by exact_mod_cast hq
    linarith
  have hper : (z : ℝ) / width P M = (n : ℝ) / width P M + ((q * (M : ℤ) : ℤ) : ℝ) := by
    rw [hz, add_div, Int.cast_mul, Int.cast_natCast]
    congr 1
    apply (div_eq_iff (width_pos P M).ne').mpr
    rw [mul_assoc, width_mul, mul_comm]
  rw [hper, Int.floor_add_intCast, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, mul_zero, add_zero]
  change (⌊(n : ℝ) / width P M⌋₊ : ZMod M) = _
  rw [← Int.natCast_floor_eq_floor (div_nonneg (Nat.cast_nonneg n) (width_pos P M).le),
    Int.cast_natCast]

private noncomputable def startAt (P M i : ℕ) : ℕ := ⌈(i : ℝ) * width P M⌉₊

private theorem label_iff {P M : ℕ} [NeZero P] [NeZero M] (x : ZMod P) (t : ZMod M) :
    label M x = t ↔ startAt P M t.val ≤ x.val ∧ x.val < startAt P M (t.val+1) := by
  have hw := width_pos P M
  have hn : 0 ≤ (x.val : ℝ) / width P M := by positivity
  have hlt : ⌊(x.val : ℝ) / width P M⌋₊ < M := (Nat.floor_lt hn).mpr <|
    (div_lt_iff₀ hw).mpr <| by rw [width_mul]; exact_mod_cast x.val_lt
  rw [← (ZMod.val_injective M).eq_iff]
  simp only [label, ZMod.val_natCast_of_lt hlt, Nat.floor_eq_iff hn, startAt,
    Nat.ceil_le, Nat.lt_ceil, Nat.cast_add_one, le_div_iff₀ hw, div_lt_iff₀ hw]

/-- The grid is first expressed in units of the common progression step. -/
noncomputable def cellLabel {P : ℕ} (M : ℕ) (d : (ZMod P)ˣ) (x : ZMod P) : ZMod M :=
  label M ((↑d⁻¹ : ZMod P) * x)

/-- A cell after undoing the selected vertex translation. -/
noncomputable def cellSet {P M : ℕ} [NeZero P] [NeZero M] (d : (ZMod P)ˣ) (z : ZMod P) (i : Fin M) :
    Finset (ZMod P) :=
  univ.filter fun x => cellLabel M d (x+z) = (ZMod.finEquiv M) i

theorem cellSet_partition {P M : ℕ} [NeZero P] [NeZero M] (d : (ZMod P)ˣ) (z : ZMod P) (x : ZMod P) :
    ∃! i : Fin M, x ∈ cellSet d z i := by
  let e := ZMod.finEquiv M
  refine ⟨e.symm (cellLabel M d (x+z)), by simp [cellSet, e], fun i hi => ?_⟩
  apply e.injective
  simpa [cellSet, e] using (show cellLabel M d (x+z) = e i by simpa [cellSet, e] using hi).symm

private theorem width_bounds {P M ℓ : ℕ} [NeZero M] (lo : M*ℓ ≤ P) (hi : P ≤ M*(ℓ+1)) :
    (ℓ : ℝ) ≤ width P M ∧ width P M ≤ (ℓ : ℝ)+1 := by
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  constructor
  · apply (le_div_iff₀ hm).mpr
    rw [mul_comm]
    exact_mod_cast lo
  · apply (div_le_iff₀ hm).mpr
    rw [mul_comm]
    exact_mod_cast hi

theorem cellSet_progression {P M ℓ : ℕ} [NeZero P] [NeZero M]
    (lo : M*ℓ ≤ P) (hi : P ≤ M*(ℓ+1)) (d : (ZMod P)ˣ) (z : ZMod P) (i : Fin M) :
    ℓ ≤ (cellSet d z i).card ∧ (cellSet d z i).card ≤ ℓ+1 ∧
      (∀ m : ℕ, P ≤ M*m → (cellSet d z i).card ≤ m) ∧
      ∃ b : ZMod P, cellSet d z i =
        (range (cellSet d z i).card).image (fun j : ℕ => b + d * (j : ZMod P)) := by
  let t := ZMod.finEquiv M i
  let A := startAt P M t.val
  let B := startAt P M (t.val+1)
  have hw := width_pos P M
  have h0 : 0 ≤ (t.val : ℝ)*width P M := by positivity
  obtain ⟨hw₁, hw₂⟩ := width_bounds lo hi
  have shift : B = ⌈(t.val : ℝ)*width P M + width P M⌉₊ := by simp [B, startAt, add_mul]
  have h₁ : A+ℓ ≤ B := by
    rw [shift, show A = ⌈(t.val : ℝ)*width P M⌉₊ from rfl, ← Nat.ceil_add_natCast h0]
    exact Nat.ceil_mono (by linarith)
  have h₂ : B ≤ A+(ℓ+1) := by
    rw [shift, show A = ⌈(t.val : ℝ)*width P M⌉₊ from rfl, ← Nat.ceil_add_natCast h0]
    apply Nat.ceil_mono
    push_cast
    linarith
  have hB : B ≤ P := by
    apply Nat.ceil_le.mpr
    have ht : ((t.val+1 : ℕ) : ℝ) ≤ M := by exact_mod_cast t.val_lt
    exact (mul_le_mul_of_nonneg_right ht hw.le).trans_eq (width_mul P M)
  let encode (j : ℕ) : ZMod P := d * ((A+j : ℕ) : ZMod P) - z
  have hset : cellSet d z i = (range (B-A)).image encode := by
    ext x
    have hx : x ∈ cellSet d z i ↔ cellLabel M d (x+z) = t := by simp [cellSet, t]
    rw [hx, mem_image]
    simp only [cellLabel, label_iff, mem_range]
    let y := (↑d⁻¹ : ZMod P) * (x+z)
    change A ≤ y.val ∧ y.val < B ↔ _
    constructor
    · rintro ⟨hy, hy'⟩
      refine ⟨y.val-A, by omega, ?_⟩
      change ↑d * ((A+(y.val-A) : ℕ) : ZMod P) - z = x
      rw [show A+(y.val-A) = y.val by omega, ZMod.natCast_zmod_val]
      simp [y, ← mul_assoc]
    · rintro ⟨j, hj, rfl⟩
      have hj' : A+j < P := by omega
      have he : ((↑d⁻¹ : ZMod P) * (encode j+z)).val = A+j := by
        simp only [encode, sub_add_cancel, ← mul_assoc, Units.inv_mul, one_mul,
          ZMod.val_natCast_of_lt hj']
      change A ≤ ((↑d⁻¹ : ZMod P) * (encode j+z)).val ∧ _
      rw [he]
      omega
  have hinj : Set.InjOn encode (range (B-A) : Finset ℕ) := by
    intro j hj j' hj' he
    simp only [mem_coe, mem_range] at hj hj'
    have hl : A+j < P := by omega
    have hr : A+j' < P := by omega
    have he' := congrArg (fun x : ZMod P => ((↑d⁻¹ : ZMod P) * (x+z)).val) he
    simp only [encode, sub_add_cancel, ← mul_assoc, Units.inv_mul, one_mul,
      ZMod.val_natCast_of_lt hl, ZMod.val_natCast_of_lt hr] at he'
    omega
  have hcard : (cellSet d z i).card = B-A := by rw [hset, card_image_of_injOn hinj, card_range]
  have hcap (m : ℕ) (hm : P ≤ M*m) : (cellSet d z i).card ≤ m := by
    have hw' : width P M ≤ (m : ℝ) := (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos M))).mpr
      (by rw [mul_comm]; exact_mod_cast hm)
    have hb : B ≤ A+m := by
      rw [shift, show A = ⌈(t.val : ℝ)*width P M⌉₊ from rfl, ← Nat.ceil_add_natCast h0]
      exact Nat.ceil_mono (add_le_add_right hw' _)
    omega
  refine ⟨by omega, by omega, hcap, d * (A : ZMod P) - z, ?_⟩
  rw [hcard, hset]
  apply image_congr
  intro j _
  simp only [encode, Nat.cast_add, mul_add]
  abel

/-- The finite floor-pattern cover includes cubes crossing the cut at residue zero. -/
theorem grid_shape_cover {P M ℓ k l : ℕ} [NeZero P] [NeZero M] (hk : 1 ≤ k)
    (lo : M*ℓ ≤ P) (hlen : 2*l+1 ≤ 3*k*ℓ) (d : (ZMod P)ˣ) :
    ∃ C : Finset (Finset (Fin k) → ZMod M), 3*k*C.card ≤ 2^((k+1)^3) ∧
      (∀ p ∈ C, p ∅ = 0) ∧ ∀ a ∈ centeredBox k d l, ∀ x, shape (cellLabel M d) a x ∈ C := by
  obtain ⟨C,hC,hzero,hcover⟩ := affine_shape_cover k M hk
  refine ⟨C,hC,hzero,fun a ha x => ?_⟩
  obtain ⟨b,hb⟩ := (mem_filter.mp ha).2
  let n := ((↑d⁻¹ : ZMod P)*x).val
  let w := width P M
  have hw : 0 < w := width_pos P M
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hℓ : (ℓ : ℝ) ≤ w := (le_div_iff₀ hm).mpr (by rw [mul_comm]; exact_mod_cast lo)
  have hlen' : 2*(l:ℝ)+1 ≤ 3*k*ℓ := by exact_mod_cast hlen
  have hb' (j) : |-(b j : ℝ)/w| ≤ 2*(k:ℝ) := by
    rw [abs_div, abs_neg, abs_of_pos hw, div_le_iff₀ hw]
    have hbl : |(b j : ℝ)| ≤ l := by exact_mod_cast (hb j).2
    nlinarith only [hlen', hbl, mul_le_mul_of_nonneg_left hℓ (Nat.cast_nonneg (α := ℝ) k),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) ℓ)]
  convert hcover ((n:ℝ)/w) (fun j => -(b j:ℝ)/w) hb' using 1
  funext T
  let v : ℤ := (n : ℤ) - ∑ j ∈ T, b j
  have hid : (↑d⁻¹ : ZMod P)*(x - ∑ j ∈ T, a j) = (v : ZMod P) := by
    simp only [v, Int.cast_sub, Int.cast_natCast, Int.cast_sum, n, ZMod.natCast_zmod_val,
      mul_sub, mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => by rw [(hb j).1, ← mul_assoc, Units.inv_mul, one_mul]
  have hn : (↑d⁻¹ : ZMod P)*x = ((n : ℤ) : ZMod P) := by simp [n]
  have hv : (v : ℝ)/w = (n : ℝ)/w + ∑ j ∈ T, -(b j : ℝ)/w := by
    rw [show (v : ℝ) = (n : ℝ) - ∑ j ∈ T, (b j : ℝ) by simp [v], sub_div, sum_div]
    simp only [neg_div, sum_neg_distrib, sub_eq_add_neg]
  simp only [shape, cellLabel, hid, hn, label_int]
  simp only [Int.cast_natCast]
  change (⌊(v : ℝ)/w⌋ : ZMod M) - (⌊(n : ℝ)/w⌋ : ZMod M) = _
  rw [hv]


end E138.PolynomialDrop
