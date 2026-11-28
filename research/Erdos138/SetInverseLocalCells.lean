import Mathlib

namespace E138

open Finset
open scoped BigOperators Classical

/- A supported cube is determined by its base point and its k adjacent vertices.
This bounds its total contribution even for complex functions and modular cells. -/
private lemma setInverse_cube_cap {G : Type*} [Fintype G] [AddCommGroup G]
    (k : ℕ) (Q : Finset G) (F : G → (Fin k → G) → ℂ)
    (hone : ∀ x h, (F x h).re ≤ 1)
    (hsupp : ∀ x h, F x h ≠ 0 → x ∈ Q ∧ ∀ j, x - h j ∈ Q) :
    (∑ x, ∑ h, (F x h).re) ≤ (Q.card : ℝ) ^ (k + 1) := by
  classical
  let V := Fintype.piFinset (fun _ : Fin k => Q)
  have row (x : G) : (∑ h, (F x h).re) ≤ if x ∈ Q then (Q.card : ℝ) ^ k else 0 := by
    let e : (Fin k → G) ≃ (Fin k → G) :=
      ⟨fun h j => x - h j, fun y j => x - y j,
        fun h => funext fun j => sub_sub_cancel x (h j),
        fun y => funext fun j => sub_sub_cancel x (y j)⟩
    rw [← e.sum_comp (fun h => (F x h).re)]
    by_cases hx : x ∈ Q
    · rw [if_pos hx]
      calc
        _ ≤ ∑ y, if y ∈ V then (1 : ℝ) else 0 := by
          apply sum_le_sum
          intro y _
          by_cases hy : y ∈ V
          · simpa only [if_pos hy] using hone x (e y)
          · have hz : F x (e y) = 0 := by
              by_contra hn
              apply hy
              apply Fintype.mem_piFinset.mpr
              intro j
              have h := (hsupp x (e y) hn).2 j
              change x - (x - y j) ∈ Q at h
              simpa using h
            simp [hz, hy]
        _ = (Q.card : ℝ) ^ k := by
          rw [sum_boole, filter_mem_eq_inter, univ_inter,
            show V.card = Q.card ^ k from Fintype.card_piFinset_const Q k, Nat.cast_pow]
    · have hz (y : Fin k → G) : F x (e y) = 0 := by
        by_contra hn
        exact hx (hsupp x (e y) hn).1
      simp [hz, hx]
  calc
    _ ≤ ∑ x, if x ∈ Q then (Q.card : ℝ) ^ k else 0 := sum_le_sum fun x _ => row x
    _ = (Q.card : ℝ) ^ (k + 1) := by simp [pow_succ, mul_comm]

private lemma setInverse_copy_threshold {k : ℕ} {ρ ℓ p S : ℝ} (hk : 1 ≤ k) (hρ : 0 ≤ ρ)
    (hℓ : 0 < ℓ) (hp : 0 < p) (hpℓ : p ≤ 2 * (k : ℝ) * ℓ)
    (hcut : (2 * (k : ℝ)) ^ k * ρ < S / ℓ ^ (k + 1)) :
    ρ / (2 * (k : ℝ)) < S / p ^ (k + 1) := by
  have hc : 0 < 2 * (k : ℝ) := by positivity
  apply (lt_div_iff₀ (pow_pos hp _)).mpr
  calc
    _ ≤ (ρ / (2 * (k : ℝ))) * (2 * (k : ℝ) * ℓ) ^ (k + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hpℓ _) (by positivity)
    _ = ((2 * (k : ℝ)) ^ k * ρ) * ℓ ^ (k + 1) := by
      rw [mul_pow, pow_succ (2 * (k : ℝ))]; field_simp [hc.ne']
    _ < S := (lt_div_iff₀ (pow_pos hℓ _)).mp hcut

/-- The cell extraction on Gowers p. 584, with the actual conjugated complex cube sums.
The stronger cutoff (2k)^k ρ pays for changing the normalizing denominator to p^(k+1).
The selected cells also have the required count and total length. -/
theorem setInverse_many_local_cubes {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    {k M ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (Q : Fin M → Finset G)
    (hsize : ∀ i, ℓ ≤ (Q i).card ∧ (Q i).card ≤ ℓ + 1)
    (g : G → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) {β : ℝ} (hβ : 0 ≤ β) :
    let f (i : Fin M) (x : G) := if x ∈ Q i then g x else 0
    let vertex (i : Fin M) (x : G) (h : Fin k → G) (w : Finset (Fin k)) :=
      let z := f i (x - ∑ j ∈ w, h j)
      if Even w.card then z else star z
    let S (i : Fin M) := ∑ x, ∑ h, (∏ w, vertex i x h w).re
    let U := (ℓ : ℝ) ^ (k + 1)
    let ρ := β / (2 : ℝ) ^ (2 * (k + 4) ^ 3)
    let H := (2 * (k : ℝ)) ^ k
    let I := univ.filter fun i => H * ρ < S i / U
    (β / (2 : ℝ) ^ (2 * (k + 3) ^ 3 + 1)) * M * U ≤ ∑ i, S i →
      2 * ρ * M ≤ (I.card : ℝ) ∧
      ρ * (∑ i, ((Q i).card : ℝ)) ≤ ∑ i ∈ I, ((Q i).card : ℝ) ∧
      ∀ i ∈ I, ∀ p : ℝ, 0 < p → p ≤ 2 * (k : ℝ) * ℓ →
        ρ / (2 * (k : ℝ)) < S i / p ^ (k + 1) := by
  intro f vertex S U ρ H I havg
  have hU : 0 < U := by dsimp [U]; positivity
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  let C := (2 : ℝ) ^ (k + 1)
  have hC : 1 ≤ C := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have cap (i : Fin M) : S i ≤ ((Q i).card : ℝ) ^ (k + 1) := by
    apply setInverse_cube_cap k (Q i) (fun x h => ∏ w, vertex i x h w)
    · intro x h
      apply (Complex.re_le_norm _).trans
      rw [norm_prod]
      apply prod_le_one (fun _ _ => norm_nonneg _)
      intro w _
      have hf (y : G) : ‖f i y‖ ≤ 1 := by
        dsimp only [f]
        split
        · exact hg y
        · simp
      dsimp only [vertex]
      split
      · exact hf _
      · simpa using hf (x - ∑ j ∈ w, h j)
    · intro x h hn
      have hv (w : Finset (Fin k)) : x - ∑ j ∈ w, h j ∈ Q i := by
        by_contra hbad
        apply hn
        apply prod_eq_zero (mem_univ w)
        simp [vertex, f, hbad]
      exact ⟨by simpa using hv ∅, fun j => by simpa using hv {j}⟩
  have hu (i : Fin M) : S i / U ≤ C := by
    apply (div_le_iff₀ hU).mpr
    have hcard : ((Q i).card : ℝ) ≤ 2 * (ℓ : ℝ) := by
      exact_mod_cast (show (Q i).card ≤ 2 * ℓ by have := (hsize i).2; omega)
    exact (cap i).trans ((pow_le_pow_left₀ (by positivity) hcard _).trans_eq (mul_pow ..))

  let A := β / (2 : ℝ) ^ (2 * (k + 3) ^ 3 + 1)
  let W := (2 : ℝ) ^ ((k + 1) * k)
  have hW : 1 ≤ W := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hH : H ≤ W := by
    have hnat : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self.le : k ≤ 2 ^ k)
    have hbase : 2 * (k : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; linarith only [hnat]
    exact (pow_le_pow_left₀ (by positivity) hbase k).trans_eq (pow_mul _ _ _).symm
  have hHρ : 0 ≤ H * ρ := mul_nonneg (by dsimp [H]; positivity) hρ
  have hgap : (H + 2 * C) * ρ ≤ A := by
    have hexp : 2 * (k + 3) ^ 3 + 1 + (k + 1) + (k + 1) * k + 2 ≤ 2 * (k + 4) ^ 3 := by
      nlinarith [Nat.zero_le (k ^ 2)]
    have hpow : 4 * C * W * (2 : ℝ) ^ (2 * (k + 3) ^ 3 + 1) ≤ (2 : ℝ) ^ (2 * (k + 4) ^ 3) := calc
      _ = (2 : ℝ) ^ (2 * (k + 3) ^ 3 + 1 + (k + 1) + (k + 1) * k + 2) := by
        dsimp only [C, W]
        rw [pow_add (2 : ℝ) (2 * (k + 3) ^ 3 + 1 + (k + 1) + (k + 1) * k) 2,
          pow_add (2 : ℝ) (2 * (k + 3) ^ 3 + 1 + (k + 1)) ((k + 1) * k),
          pow_add (2 : ℝ) (2 * (k + 3) ^ 3 + 1) (k + 1)]
        ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hexp
    calc
      _ ≤ (4 * C * W) * ρ := by
        apply mul_le_mul_of_nonneg_right _ hρ
        linarith only [hH, hC, le_mul_of_one_le_left (zero_le_one.trans hW) hC,
          le_mul_of_one_le_right (zero_le_one.trans hC) hW]
      _ ≤ A := by
        dsimp only [A, ρ]
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_left hpow hβ]
  have havg' : A * M ≤ ∑ i, S i / U := by
    rw [← sum_div]
    exact (le_div_iff₀ hU).mpr havg
  have hsum : (∑ i, S i / U) ≤ (H * ρ) * M + C * I.card := calc
    _ ≤ ∑ i : Fin M, (H * ρ + if i ∈ I then C else 0) := by
      apply sum_le_sum
      intro i _
      by_cases hi : i ∈ I
      · rw [if_pos hi]
        linarith only [hu i, hHρ]
      · rw [if_neg hi, add_zero]
        exact le_of_not_gt (fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩))
    _ = _ := by simp [sum_add_distrib, nsmul_eq_mul, mul_comm]
  have hcount : 2 * ρ * M ≤ (I.card : ℝ) := by
    apply (mul_le_mul_iff_of_pos_left (zero_lt_one.trans_le hC)).mp
    linarith only [havg', hsum, mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg (α := ℝ) M)]
  refine ⟨hcount, ?_, fun i hi p hp hpℓ =>
    setInverse_copy_threshold hk hρ (by positivity) hp hpℓ (mem_filter.mp hi).2⟩
  have htotal : (∑ i, ((Q i).card : ℝ)) ≤ (M : ℝ) * (2 * ℓ) := calc
    _ ≤ ∑ _ : Fin M, (2 * (ℓ : ℝ)) := sum_le_sum fun i _ => by
      exact_mod_cast (show (Q i).card ≤ 2 * ℓ by have := (hsize i).2; omega)
    _ = _ := by simp
  calc
    _ ≤ ρ * ((M : ℝ) * (2 * ℓ)) := mul_le_mul_of_nonneg_left htotal hρ
    _ = (2 * ρ * M) * ℓ := by ring
    _ ≤ (I.card : ℝ) * ℓ := mul_le_mul_of_nonneg_right hcount (Nat.cast_nonneg _)
    _ = ∑ _ ∈ I, (ℓ : ℝ) := by simp
    _ ≤ _ := sum_le_sum fun i _ => by exact_mod_cast (hsize i).1

/-- If copying a cell preserves its unnormalized cube sum, the change of ambient
size has one factor of ℓ/p for each of the k directions and the base point. -/
theorem setInverse_copy_scale {S β ℓ p : ℝ} (k : ℕ) (hS : S = β * ℓ ^ (k + 1)) :
    S / p ^ (k + 1) = β * (ℓ / p) ^ (k + 1) := by rw [hS, div_pow]; ring

/-- The uniformity parameter guaranteed by the copy when p ≤ 2kℓ. -/
theorem setInverse_copy_lower {S β ℓ p : ℝ} {k : ℕ} (hk : 0 < k) (hp : 0 < p)
    (hβ : 0 ≤ β) (hsize : p ≤ 2 * (k : ℝ) * ℓ) (hS : S = β * ℓ ^ (k + 1)) :
    β / (2 * (k : ℝ)) ^ (k + 1) ≤ S / p ^ (k + 1) := by
  have hk' : 0 < 2 * (k : ℝ) := by positivity
  have hr : (2 * (k : ℝ))⁻¹ ≤ ℓ / p := by
    rw [← one_div, div_le_div_iff₀ hk' hp]
    linarith only [hsize]
  rw [setInverse_copy_scale k hS, div_eq_mul_inv, ← inv_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hk'.le) hr _) hβ

/-- Failure at degree zero already gives the stated discrepancy on the entire ambient cell. -/
theorem setInverse_degree_zero {G : Type*} [Fintype G] (f : G → ℂ) {α : ℝ}
    (hα : 0 ≤ α) (hfail : α * (Fintype.card G : ℝ) ^ 2 < ‖∑ x, f x‖ ^ 2) :
    Real.sqrt α * (Fintype.card G : ℝ) < ‖∑ x, f x‖ := by
  by_contra! h
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, Real.sq_sqrt hα] at hh
  exact hfail.not_ge hh

end E138
