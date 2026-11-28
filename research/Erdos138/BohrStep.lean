import Erdos138.BohrVolume

/-! Quantitative choice of a common difference in the local affine model.
If the desired power of the interval length exceeds two, its logarithmic
budget absorbs both the radius and the number of simultaneous frequencies. -/

open Finset Erdos138Bohr
open scoped BigOperators Classical

namespace Erdos138BohrStep

variable {P : ℕ} [NeZero P]

theorem negate_mem {K : Finset (ZMod P)} {δ : ℝ} {x : ZMod P} (h : x∈bohr K δ) :
    -x ∈ bohr K δ := by
  apply mem_bohr.mpr
  intro r hr
  have h' : |(-(r*x)).valMinAbs| = |(r*x).valMinAbs| := by
    simp only [Int.abs_eq_natAbs,ZMod.natAbs_valMinAbs_neg]
  have hR : |((-(r*x)).valMinAbs:ℝ)| = |((r*x).valMinAbs:ℝ)| := by exact_mod_cast h'
  simpa only [mul_neg,hR] using mem_bohr.mp h r hr

theorem positive_representative (K : Finset (ZMod P)) {δ : ℝ} (h1 : 1∈K)
    {x : ZMod P} (hx : x∈bohr K δ) (hx0 : x≠0) :
    ∃ t : ℕ, 0 < t ∧ t < P ∧ (t:ZMod P)∈bohr K δ ∧ (t:ℝ) ≤ δ*P := by
  let t := x.valMinAbs.natAbs
  have ht : 0 < t := Int.natAbs_pos.mpr (fun he => hx0 ((ZMod.valMinAbs_eq_zero _).mp he))
  have htP : t < P := x.natAbs_valMinAbs_le.trans_lt (Nat.div_lt_self (NeZero.pos P) (by decide))
  have hem : (t:ZMod P)∈bohr K δ := by
    rw [show (t:ZMod P) = if x.val ≤ P/2 then x else -x from ZMod.natCast_natAbs_valMinAbs x]
    split_ifs <;> first | exact hx | exact negate_mem hx
  have hcast : (t:ℝ)=|(x.valMinAbs:ℝ)| := by
    have h : (t:ℤ)=|x.valMinAbs| := Int.natCast_natAbs _
    exact_mod_cast h
  exact ⟨t,ht,htP,hem,hcast ▸ (by simpa only [one_mul] using mem_bohr.mp hx 1 h1)⟩

/-- A growth comparison with no suppressed constants. The last hypothesis is
the budget actually needed for the given rank. -/
theorem radius_budget (N : ℝ) (hN : 1 < N) (s β : ℝ) (hβ : 0 < β)
    (M r : ℕ) (hM : 0 < M) (hwide : 2 ≤ N^s) (hMwide : (M:ℝ) ≤ 2*N^s)
    (hbudget : s*((20+⌈β⁻¹⌉₊:ℕ)*r:ℕ) < 1) :
    let δ := β/(32768*(M:ℝ)^2)
    1 < (δ/2)^r*N := by
  intro δ
  let Y := N^s
  let v := ⌈β⁻¹⌉₊
  let j := 20+v
  have hN0 := zero_lt_one.trans hN
  have hb : β⁻¹ ≤ (v:ℝ) := Nat.le_ceil _
  have hv : (v:ℝ) ≤ (2:ℝ)^v := by exact_mod_cast (Nat.lt_two_pow_self (n:=v)).le
  have hY : 2 ≤ Y := hwide
  have hδ : 0 < δ := div_pos hβ (by positivity)
  have hM0 : 0 < (M:ℝ) := by exact_mod_cast hM
  have hconst : (2:ℝ)^18*β⁻¹ ≤ Y^(18+v) := calc
    _ ≤ (2:ℝ)^18*2^v := mul_le_mul_of_nonneg_left (hb.trans hv) (by positivity)
    _ = (2:ℝ)^(18+v) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) hY _
  have hstep : 2/δ ≤ Y^j := calc
    _ = 65536*β⁻¹*(M:ℝ)^2 := by dsimp [δ]; field_simp; ring
    _ ≤ 65536*β⁻¹*(2*Y)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM0.le hMwide 2) (by positivity)
    _ = ((2:ℝ)^18*β⁻¹)*Y^2 := by ring
    _ ≤ Y^(18+v)*Y^2 := mul_le_mul_of_nonneg_right hconst (sq_nonneg _)
    _ = Y^j := by rw [← pow_add]; congr 1; dsimp [j]; omega
  have hpow : (2/δ)^r < N := calc
    _ ≤ (Y^j)^r := pow_le_pow_left₀ (by positivity) hstep _
    _ = N^(s*((j*r:ℕ):ℝ)) := by rw [← pow_mul,Real.rpow_mul hN0.le,Real.rpow_natCast]
    _ < N^((1:ℝ)) := Real.rpow_lt_rpow_of_exponent_lt hN hbudget
    _ = N := Real.rpow_one _
  have hid : (δ/2)^r=( (2/δ)^r )⁻¹ := by rw [← inv_pow,inv_div]
  rw [hid,mul_comm,← div_eq_mul_inv]
  exact (one_lt_div (by positivity)).mpr hpow

/-- A density-only sufficient bound on the width exponent for at most
8192 q / β² frequencies. -/
theorem rank_budget {β s : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) 
    (q r : ℕ) (hq : 0 < q) (hr : (r:ℝ) ≤ 8192*q/β^2)
    (hcap : s ≤ β^4/(33554432*q)) : s*((20+⌈β⁻¹⌉₊:ℕ)*r:ℕ) < 1 := by
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hv : (⌈β⁻¹⌉₊:ℝ) ≤ β⁻¹+1 := (Nat.ceil_lt_add_one (inv_nonneg.mpr hβ.le)).le
  have hfactor : 20+(⌈β⁻¹⌉₊:ℝ) ≤ 22/β := by
    apply (le_div_iff₀ hβ).mpr
    have h := mul_le_mul_of_nonneg_right hv hβ.le
    rw [add_mul,inv_mul_cancel₀ hβ.ne',one_mul] at h
    nlinarith
  push_cast
  calc
    _ ≤ (β^4/(33554432*(q:ℝ)))*((22/β)*(8192*q/β^2)) := by gcongr
    _ = (11/2048)*β := by field_simp; ring
    _ < _ := by linarith

theorem exists_step (K : Finset (ZMod P)) (h1 : 1∈K) {s β : ℝ}
    (hP : 1 < (P:ℝ)) (hβ : 0 < β) (hβ1 : β ≤ 1) (M : ℕ) (hM : 0 < M)
    (hwide : 2 ≤ (P:ℝ)^s) (hMwide : (M:ℝ) ≤ 2*(P:ℝ)^s)
    (hbudget : s*((20+⌈β⁻¹⌉₊:ℕ)*K.card:ℕ) < 1) :
    let δ := β/(32768*(M:ℝ)^2)
    ∃ t : ℕ, 0 < t ∧ t < P ∧ (t:ZMod P)∈bohr K δ ∧ (t:ℝ) ≤ δ*P := by
  intro δ
  have hm1 : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hδ : 0 < δ := div_pos hβ (by positivity)
  have hδ1 : δ ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    nlinarith [(one_le_pow₀ hm1 : (1:ℝ) ≤ (M:ℝ)^2)]
  obtain ⟨d,hd,hd0⟩ := exists_nonzero K hδ hδ1 (radius_budget P hP s β hβ M K.card hM hwide hMwide hbudget)
  exact positive_representative K h1 hd hd0

end Erdos138BohrStep

