import Mathlib

/-! Constants for selecting a single dense graph from the proof of Gowers's
Theorem 16.2. Taking the first extracted graph allows us to use the local
cover with multiplicity parameter one. -/

namespace Erdos138DensePieceScales

def exponent (j : ℕ) : ℕ := 2^(2^j)

theorem exponent_succ (j : ℕ) : exponent (j+1) = exponent j ^ 2 := by
  unfold exponent
  rw [← pow_mul, pow_succ]

theorem exponent_slack (n : ℕ) :
    4*exponent (n+6)+1 + (4*exponent (n+6)+2)*exponent (n+8) ≤ exponent (n+9) := by
  let S := exponent (n+6)
  let L := exponent (n+8)
  have hS : 2 ≤ S := by
    dsimp [S,exponent]
    exact Nat.le_of_lt_succ (by have hh := Nat.one_lt_two_pow (n := 2^(n+6)) (by positivity); omega)
  have hL : L = S^4 := by
    change exponent ((n+6+1)+1) = _
    rw [exponent_succ,exponent_succ]
    ring
  have hD : exponent (n+9) = L^2 := exponent_succ (n+8)
  have hsmall : 4*S+3 ≤ L := calc
    _ ≤ 8*S := by omega
    _ ≤ S^3*S := Nat.mul_le_mul_right S (Nat.pow_le_pow_left hS 3)
    _ = L := by rw [hL]; ring
  change (4*S+1) + (4*S+2)*L ≤ _
  calc
    _ ≤ L+(4*S+2)*L := Nat.add_le_add_right (by omega) _
    _ = (4*S+3)*L := by ring
    _ ≤ L*L := Nat.mul_le_mul_right L hsmall
    _ = _ := by rw [hD, sq]

/-- The actual density and reciprocal model-count budget from a single
piece suffice simultaneously for the target width and agreement density. -/
theorem single_piece_scales (n : ℕ) {b : ℝ} (hb : 0 < b) (hb2 : b ≤ 1/2) :
    let ρ := b^(4*exponent (n+6))
    let c := (b*(ρ/2))^exponent (n+8)
    let d := b^exponent (n+9)
    0 < ρ ∧ ρ ≤ 1 ∧ 0 < c ∧ d ≤ c ∧ d*c⁻¹ ≤ ρ/2 := by
  intro ρ c d
  have hb1 : b≤1 := by linarith
  have hρ : 0 < ρ := pow_pos hb _
  have hρ1 : ρ ≤ 1 := pow_le_one₀ hb.le hb1
  have hc : 0 < c := pow_pos (mul_pos hb (half_pos hρ)) _
  have hρb : ρ*b ≤ ρ/2 := by nlinarith [mul_le_mul_of_nonneg_left hb2 hρ.le]
  have hbase : b^(4*exponent (n+6)+2) ≤ b*(ρ/2) := by
    rw [pow_add]
    change ρ*b^2 ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hρb hb.le]
  have hcp : b^((4*exponent (n+6)+2)*exponent (n+8)) ≤ c := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hbase _
  have hρp : b^(4*exponent (n+6)+1) ≤ ρ/2 := by
    rw [pow_succ]
    exact hρb
  have hdc : d ≤ (ρ/2)*c := calc
    _ ≤ b^(4*exponent (n+6)+1+(4*exponent (n+6)+2)*exponent (n+8)) :=
      pow_le_pow_of_le_one hb.le hb1 (exponent_slack n)
    _ ≤ _ := by rw [pow_add]; exact mul_le_mul hρp hcp (by positivity) (by positivity)
  refine ⟨hρ,hρ1,hc,hdc.trans ?_,?_⟩
  · exact mul_le_of_le_one_left hc.le (by linarith)
  · rwa [← div_eq_mul_inv, div_le_iff₀ hc]

/-- The first large single-valued graph in the peeling proof has density
at least (1/s), with s computed using θ=b/2 and γ=b. -/
theorem first_piece_budget (n : ℕ) {b : ℝ} (hb : 0 < b) (hb2 : b ≤ 1/2) :
    b^(4*exponent (n+6)) ≤ (b*(b/2)/2)^exponent (n+6) := by
  have h : b^4 ≤ b*(b/2)/2 := by
    have hbSq : b^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ hb.le hb2 2
    nlinarith [mul_le_mul_of_nonneg_left hbSq (sq_nonneg b)]
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) h _

end Erdos138DensePieceScales

