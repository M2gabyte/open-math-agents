import Mathlib

namespace E138

private theorem setInverse_degree_costs (k : ℕ) :
    let F := 2 ^ (2 ^ (k+8))
    64 ≤ F ∧ 2*(k+4)^3 + (k+1) + 5 ≤ F ∧
    k.factorial^2 * 2^((k+1)^2) ≤ F ∧ 2^(40*k^2) ≤ F ∧ 12*k ≤ F := by
  intro F
  have poly (j : ℕ) : 40*j^2 + 80*j + 128 ≤ 2^(j+8) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [Nat.succ_add, pow_succ 2 (j+8)]
      nlinarith only [ih, Nat.zero_le (j^2)]
  have h := poly k
  have hpow {a : ℕ} (ha : a ≤ 2^(k+8)) : 2^a ≤ F := Nat.pow_le_pow_right (by decide) ha
  have hfac : k.factorial ≤ 2^(k*k) := by
    rw [pow_mul]
    exact k.factorial_le_pow.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  refine ⟨hpow (a := 6) (by omega), ?_, ?_, hpow (by omega), ?_⟩
  · calc
      2*(k+4)^3+(k+1)+5 ≤ 4*(k+4)^3 := by nlinarith
      _ ≤ 4*(2^(k+4))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = 2^((k+4)*3+2) := by rw [pow_add 2 ((k+4)*3) 2, pow_mul 2 (k+4) 3]; ring
      _ ≤ F := hpow (by omega)
  · calc
      _ ≤ (2^(k*k))^2 * 2^((k+1)^2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hfac _)
      _ = 2^((k*k)*2 + (k+1)^2) := by rw [pow_add 2 ((k*k)*2) _, pow_mul 2 (k*k) 2]
      _ ≤ F := hpow (by nlinarith only [h, Nat.zero_le (k^2)])
  · exact (show 12*k ≤ 2^(k+8) by omega).trans Nat.lt_two_pow_self.le

/-- The three tower exponents in the degree-k step. The common lower bound e
also pays for the explicit size threshold and degree loss in Corollary 5.6. -/
theorem setInverse_induction_exponents {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα : 0 < α) (hhalf : α ≤ 1/2) :
    let F : ℕ := 2^(2^(k+8))
    let B : ℕ := 2^(2^(k+9))
    let D : ℕ := 2^(2^(k+10))
    let w := (α/2)^F
    let β := α^2/8 * w
    let ρ := β/(2:ℝ)^(2*(k+4)^3)
    let τ := ρ/(2*(k:ℝ))
    let s := τ^B
    let e := α^(8*F^3)
    let K : ℕ := k.factorial^2 * 2^((k+1)^2)
    B = F^2 ∧ D = B^2 ∧ 0 < e ∧ e ≤ 1/64 ∧ 0 < τ ∧ τ ≤ 1/2 ∧ s ≤ 1 ∧
      e ≤ w ∧ e ≤ s ∧ e ≤ ρ*s/2 ∧ α^D ≤ e^8 ∧
      e*(12*k) ≤ 1 ∧ e*K ≤ 1 ∧ e*(2:ℝ)^(2^(40*k^2) : ℕ) ≤ 1 := by
  intro F B D w β ρ τ s e K
  have hB : B = F^2 := by
    dsimp only [F,B]
    rw [← pow_mul, show k+9 = (k+8)+1 by omega, pow_succ]
  have hD : D = B^2 := by
    dsimp only [B,D]
    rw [← pow_mul, show k+10 = (k+9)+1 by omega, pow_succ]
  obtain ⟨hF, hpoly, hK, hT, h12⟩ := setInverse_degree_costs k
  change 64 ≤ F at hF
  change _ ≤ F at hpoly hT h12
  change K ≤ F at hK
  have hα1 : α ≤ 1 := by linarith
  have small {n : ℕ} : α^n ≤ (2^n : ℝ)⁻¹ := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ hα.le (by linarith : α ≤ (2:ℝ)⁻¹) _
  have anti {m n : ℕ} (h : m ≤ n) : α^n ≤ α^m := pow_le_pow_of_le_one hα.le hα1 h
  have hw : α^(2*F) ≤ w := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_left hhalf hα.le]) _
  have hβ : α^(2*F+5) ≤ β := by
    have h3 := small (n := 3)
    norm_num at h3
    calc
      _ = (α^2 * α^3)*α^(2*F) := by rw [pow_add]; ring
      _ ≤ (α^2 * (1/8))*w :=
        mul_le_mul (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)) hw (by positivity) (by positivity)
      _ = β := by dsimp only [β]; ring
  have hkR : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpow : 2*(k:ℝ) ≤ (2:ℝ)^(k+1) := by
    rw [pow_succ]
    have : (k : ℝ) ≤ (2:ℝ)^k := by exact_mod_cast (Nat.lt_two_pow_self.le : k ≤ 2^k)
    linarith
  have hτ : α^(3*F) ≤ τ := calc
    _ ≤ α^(2*F+5 + 2*(k+4)^3 + (k+1)) := anti (by omega)
    _ ≤ (β * ((2:ℝ)^(2*(k+4)^3))⁻¹) * ((2:ℝ)^(k+1))⁻¹ := by
      rw [pow_add, pow_add]
      gcongr <;> first | exact hβ | exact small
    _ ≤ τ := by
      dsimp only [τ,ρ]
      simp only [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by dsimp only [β,w]; positivity) (by positivity) hkpow
  have hτpos : 0 < τ := (pow_pos hα _).trans_le hτ
  have hρ0 : 0 ≤ ρ := by dsimp only [ρ,β,w]; positivity
  have hτρ : τ ≤ ρ := div_le_self hρ0 (by linarith)
  have hw1 : w ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  have hτhalf : τ ≤ 1/2 := by
    have hρβ : ρ ≤ β := div_le_self (by dsimp only [β,w]; positivity) (one_le_pow₀ (by norm_num))
    have hb : β ≤ α^2/8 := mul_le_of_le_one_right (by positivity) hw1
    have h2 := pow_le_one₀ hα.le hα1 (n := 2)
    linarith only [hτρ, hρβ, hb, h2]
  have hs : α^(3*F*B) ≤ s := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hτ _
  have hF3 : F ≤ F^3 := Nat.le_self_pow (by decide : 3 ≠ 0) F
  have hFB : 3*F*B+3*F+1 ≤ 8*F^3 := by rw [hB]; nlinarith only [hF3,hF]
  have heF : e ≤ α^F := anti (by omega)
  have hep : 0 < e := pow_pos hα _
  have he64 : e ≤ 1/64 := calc
    _ ≤ α^6 := heF.trans (anti (by omega))
    _ ≤ _ := by convert small (n := 6) using 1; norm_num
  have he2 : e * (2:ℝ)^F ≤ 1 := (le_div_iff₀ (by positivity)).mp (by
    simpa only [one_div] using heF.trans (small (n := F)))
  have hFR : (F : ℝ) ≤ (2:ℝ)^F := by exact_mod_cast (Nat.lt_two_pow_self.le : F ≤ 2^F)
  refine ⟨hB,hD,hep,he64,hτpos,hτhalf,pow_le_one₀ hτpos.le (by linarith),?_,?_,?_,?_,?_,?_,?_⟩
  · exact (anti (by omega : 2*F ≤ 8*F^3)).trans hw
  · exact (anti (by omega : 3*F*B ≤ 8*F^3)).trans hs
  · calc
      _ ≤ α^(3*F*B+3*F+1) := anti hFB
      _ = (α^(3*F)*α^(3*F*B))*α := by rw [pow_succ, pow_add]; ring
      _ ≤ (ρ*s)*(1/2) := by gcongr; exact hτ.trans hτρ
      _ = _ := by ring
  · change α^D ≤ (α^(8*F^3))^8
    rw [← pow_mul]
    apply anti
    rw [hD,hB]
    nlinarith only [Nat.mul_le_mul_right (F^3) hF]
  · exact (mul_le_mul_of_nonneg_left ((by exact_mod_cast h12 : 12*(k:ℝ) ≤ F).trans hFR) hep.le).trans he2
  · exact (mul_le_mul_of_nonneg_left ((by exact_mod_cast hK : (K:ℝ) ≤ F).trans hFR) hep.le).trans he2
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hT) hep.le).trans he2

/-- In the large-size branch, X separates short cells (which may be split into
singletons) from cells where Corollary 5.6 applies. Z is the saving in the
number of long pieces. All finite-size costs are explicit. -/
theorem setInverse_length_budget {N p k K T e u w s : ℝ}
    (hN : 1 ≤ N) (hp : 1 ≤ p) (hk : 0 < k) (hK : 1 ≤ K)
    (he : 0 < e) (h64 : e ≤ 1/64) (hu : u ≤ e^8) (hw : e ≤ w) (hs : e ≤ s)
    (hkcost : e*(12*k) ≤ 1) (hKcost : e*K ≤ 1) (hTcost : e*T ≤ 1)
    (hwidth : N^w ≤ 12*k*p) (hlarge : 2 < N^u) :
    let X := N^(e^4)
    let Z := N^(3*u)
    2 < p^s ∧ T ≤ X ∧ Z ≤ X^(1/K) ∧ 2*Real.pi ≤ e*X^(1/K) ∧
      3*Real.sqrt ((2*k*N/p^s)*N)*X ≤ N/Z := by
  intro X Z
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hZ : 0 < Z := Real.rpow_pos_of_pos hN0 _
  have hps : 0 < p^s := Real.rpow_pos_of_pos hp0 _
  have step (n : ℕ) : 64*e^(n+1) ≤ e^n := by
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left h64 (pow_nonneg he.le n)]
  have step1 : 64*e^2 ≤ e := by simpa only [Nat.reduceAdd, pow_one] using step 1
  have step2 : 64*e^3 ≤ e^2 := by simpa only [Nat.reduceAdd, pow_one] using step 2
  have step3 : 64*e^4 ≤ e^3 := by simpa only [Nat.reduceAdd, pow_one] using step 3
  have step4 : 64*e^5 ≤ e^4 := by simpa only [Nat.reduceAdd, pow_one] using step 4
  have step5 : 64*e^6 ≤ e^5 := by simpa only [Nat.reduceAdd, pow_one] using step 5
  have step6 : 64*e^7 ≤ e^6 := by simpa only [Nat.reduceAdd, pow_one] using step 6
  have step7 : 64*e^8 ≤ e^7 := by simpa only [Nat.reduceAdd, pow_one] using step 7
  have hlog : 1/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hboost : 1/e^2 ≤ N^(e^5) := calc
    _ ≤ (2:ℝ)^(2/e^2) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      have hl := mul_le_mul_of_nonneg_right hlog (by positivity : 0 ≤ 2/e^2)
      calc
        _ = (1/2)*(2/e^2) := by ring
        _ ≤ _ := hl
        _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    _ ≤ (N^u)^(2/e^2) := Real.rpow_le_rpow (by norm_num) hlarge.le (by positivity)
    _ = N^(u*(2/e^2)) := (Real.rpow_mul hN0.le ..).symm
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le hN
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith only [hu, step7, pow_nonneg he.le 7]
  have hunit : 1/e ≤ 1/e^2 := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [step1, sq_nonneg e]
  have hc12 : 12*k ≤ 1/e := (le_div_iff₀ he).mpr (by linarith only [hkcost])
  have hc18 : 9*(2*k) ≤ 1/e^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hkcost he.le, h64, mul_nonneg hk.le (sq_nonneg e)]
  have hx5 : N^(e^5) ≤ X := Real.rpow_le_rpow_of_exponent_le hN
    (by nlinarith only [step4, pow_nonneg he.le 5])
  have hxK : N^(e^5) ≤ X^(1/K) := by
    dsimp only [X]; rw [← Real.rpow_mul hN0.le]
    apply Real.rpow_le_rpow_of_exponent_le hN
    have hi : e ≤ 1/K := (le_div_iff₀ hK0).mpr hKcost
    simpa only [pow_succ e 4] using mul_le_mul_of_nonneg_left hi (pow_nonneg he.le 4)
  have hpwidth : N^(e/2) ≤ p := by
    apply (mul_le_mul_iff_of_pos_right (show 0 < 12*k by positivity)).mp
    calc
      _ ≤ N^(e/2) * N^(e^5) :=
        mul_le_mul_of_nonneg_left (hc12.trans (hunit.trans hboost)) (Real.rpow_nonneg hN0.le _)
      _ = N^(e/2 + e^5) := (Real.rpow_add hN0 ..).symm
      _ ≤ N^w := Real.rpow_le_rpow_of_exponent_le hN
        (by linarith only [step1, step2, step3, step4, hw, pow_nonneg he.le 5])
      _ ≤ p*(12*k) := hwidth.trans_eq (mul_comm ..)
  have hpow : N^(e^2/2) ≤ p^s := calc
    _ = (N^(e/2))^e := by rw [← Real.rpow_mul hN0.le]; congr 1; ring
    _ ≤ p^e := Real.rpow_le_rpow (Real.rpow_nonneg hN0.le _) hpwidth he.le
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hp hs
  have hgap : e^5 + 2*(e^4+3*u) ≤ e^2/2 := by
    linarith only [step2,step3,step4,step5,step6,step7,hu,pow_nonneg he.le 8]
  have h9 : 9*(2*k)*(X*Z)^2 ≤ p^s := calc
    _ ≤ N^(e^5)*(X*Z)^2 := mul_le_mul_of_nonneg_right (hc18.trans hboost) (sq_nonneg _)
    _ = N^(e^5 + (e^4+3*u)*2) := by
      dsimp only [X,Z]
      rw [← Real.rpow_add hN0 (e^4) (3*u), ← Real.rpow_two, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
    _ ≤ N^(e^2/2) := Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hgap])
    _ ≤ _ := hpow
  refine ⟨hlarge.trans_le ((Real.rpow_le_rpow_of_exponent_le hN ?_).trans hpow), ?_, ?_, ?_, ?_⟩
  · linarith only [hu, step2,step3,step4,step5,step6,step7,pow_nonneg he.le 8]
  · exact ((le_div_iff₀ he).mpr (by linarith only [hTcost])).trans (hunit.trans (hboost.trans hx5))
  · exact (Real.rpow_le_rpow_of_exponent_le hN (by
      linarith only [hu, step5,step6,step7,pow_nonneg he.le 8] : 3*u ≤ e^5)).trans hxK
  · have hπ : 2*Real.pi ≤ e*(1/e^2) := by
      rw [show e*(1/e^2) = 1/e by field_simp]
      apply (le_div_iff₀ he).mpr
      nlinarith only [mul_le_mul_of_nonneg_right Real.pi_lt_four.le he.le,h64]
    exact hπ.trans (mul_le_mul_of_nonneg_left (hboost.trans hxK) he.le)
  · apply (le_div_iff₀ hZ).mpr
    apply (sq_le_sq₀ (by dsimp only [X,Z]; positivity) hN0.le).mp
    calc
      _ = (9*(2*k)*(X*Z)^2)*N^2/p^s := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        ring
      _ ≤ N^2 := (div_le_iff₀ hps).mpr (by
        linarith only [mul_le_mul_of_nonneg_right h9 (sq_nonneg N)])

/-- Spending three copies of N/N^(3u) stays inside the required cell count. -/
theorem setInverse_partition_count {N u : ℝ} (hN : 0 < N) (hu : 2 < N^u) :
    3*N/N^(3*u) ≤ N^(1-u) := by
  have hZ : N^(3*u) = (N^u)^3 := by rw [mul_comm]; exact Real.rpow_mul_natCast hN.le u 3
  rw [Real.rpow_sub hN, Real.rpow_one, hZ]
  apply (div_le_div_iff₀ (pow_pos (Real.rpow_pos_of_pos hN _) _) (Real.rpow_pos_of_pos hN _)).mpr
  have hc : 3*N^u ≤ (N^u)^3 := by
    rw [pow_succ _ 2]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (3:ℝ) ≤ 2^2).trans
      (pow_le_pow_left₀ (by norm_num) hu.le 2)) (Real.rpow_nonneg hN.le u)
  linarith only [mul_le_mul_of_nonneg_left hc hN.le]

end E138
