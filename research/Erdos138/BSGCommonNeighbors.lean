import Mathlib

/-! # Common neighborhoods from average pair intersections (Gowers, Lemma 7.4) -/

open Finset
open scoped BigOperators Classical

namespace E138.BSG

variable {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]

private def neighborhood (A : ι → Finset V) (v : Fin 5 → V) : Finset ι :=
  univ.filter fun i => ∀ j, v j ∈ A i

omit [Fintype ι] in
/-- Count tuples and pairs in the two possible orders. -/
private lemma sum_common_tuple_counts (A : ι → Finset V) (S : Finset (ι × ι)) :
    (∑ v : Fin 5 → V, (S.filter fun p => ∀ j, v j ∈ A p.1 ∩ A p.2).card) =
      ∑ p ∈ S, (A p.1 ∩ A p.2).card ^ 5 := by
  classical
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← card_filter]
  have he : (univ.filter fun v : Fin 5 → V => ∀ j, v j ∈ A p.1 ∩ A p.2) =
      Fintype.piFinset (fun _ : Fin 5 => A p.1 ∩ A p.2) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  rw [he, Fintype.card_piFinset_const]

/-- A fifth-moment selection gives the paper's size constant and at least 90 percent
good ordered pairs. The index and vertex types can be different. -/
theorem gowers_7_4 [Nonempty ι] [Nonempty V] (A : ι → Finset V) {δ : ℝ} (hδ : 0 < δ)
    (hmean : δ ^ 2 * Fintype.card V * (Fintype.card ι : ℝ) ^ 2 ≤
      ∑ p : ι × ι, ((A p.1 ∩ A p.2).card : ℝ)) :
    ∃ K : Finset ι, δ ^ 5 * Fintype.card ι / Real.sqrt 2 ≤ (K.card : ℝ) ∧
      (9 / 10 : ℝ) * (K.card : ℝ) ^ 2 ≤
        (((K ×ˢ K).filter fun p => δ ^ 2 * Fintype.card V / 2 ≤
          ((A p.1 ∩ A p.2).card : ℝ)).card : ℝ) := by
  classical
  let n : ℝ := Fintype.card ι
  let m : ℝ := Fintype.card V
  let D (p : ι × ι) : ℝ := (A p.1 ∩ A p.2).card
  let bad : Finset (ι × ι) := univ.filter fun p => D p < δ ^ 2 * m / 2
  let X (v : Fin 5 → V) := neighborhood A v ×ˢ neighborhood A v
  let Y (v : Fin 5 → V) := (X v).filter fun p => p ∈ bad
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hD (p : ι × ι) : 0 ≤ D p := Nat.cast_nonneg _
  have hpairs : ((univ : Finset (ι × ι)).card : ℝ) = n ^ 2 := by simp [n, sq]
  have htuples : ((univ : Finset (Fin 5 → V)).card : ℝ) = m ^ 5 := by simp [m]
  have hX (v : Fin 5 → V) : X v = univ.filter fun p : ι × ι => ∀ j, v j ∈ A p.1 ∩ A p.2 := by
    ext p
    simp [X, neighborhood, forall_and]
  have hY (v : Fin 5 → V) : Y v = bad.filter fun p => ∀ j, v j ∈ A p.1 ∩ A p.2 := by
    ext p
    simp [Y, hX, and_comm]
  have hsumX : (∑ v, ((X v).card : ℝ)) = ∑ p, D p ^ 5 := by
    simp_rw [hX]
    dsimp only [D]
    exact_mod_cast sum_common_tuple_counts A univ
  have hsumY : (∑ v, ((Y v).card : ℝ)) = ∑ p ∈ bad, D p ^ 5 := by
    simp_rw [hY]
    dsimp only [D]
    exact_mod_cast sum_common_tuple_counts A bad
  have hJ : (∑ p, D p) ^ 5 ≤ (n ^ 2) ^ 4 * ∑ p, D p ^ 5 := by
    rw [← hpairs]
    exact pow_sum_le_card_mul_sum_pow (fun p _ => hD p) 4
  have htotal : m ^ 5 * (δ ^ 10 * n ^ 2) ≤ ∑ v, ((X v).card : ℝ) := by
    rw [hsumX]
    apply le_of_mul_le_mul_left (a := (n ^ 2) ^ 4) _ (by positivity)
    calc
      _ = (δ ^ 2 * m * n ^ 2) ^ 5 := by ring
      _ ≤ (∑ p, D p) ^ 5 := pow_le_pow_left₀ (by positivity) hmean 5
      _ ≤ _ := hJ
  have hbad : (∑ v, ((Y v).card : ℝ)) ≤ m ^ 5 * (δ ^ 10 * n ^ 2) / 32 := by
    rw [hsumY]
    calc
      _ ≤ ∑ _p ∈ bad, (δ ^ 2 * m / 2) ^ 5 := sum_le_sum fun p hp =>
        pow_le_pow_left₀ (hD p) (mem_filter.mp hp).2.le 5
      _ = (bad.card : ℝ) * (δ ^ 2 * m / 2) ^ 5 := by simp
      _ ≤ n ^ 2 * (δ ^ 2 * m / 2) ^ 5 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [← hpairs]
        exact_mod_cast card_le_card (subset_univ bad)
      _ = _ := by ring
  have havg : (∑ _v : Fin 5 → V, δ ^ 10 * n ^ 2 / 2) ≤
      ∑ v, (((X v).card : ℝ) - 16 * (Y v).card) := by
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, htuples]
    linarith
  obtain ⟨v, _, hv⟩ := exists_le_of_sum_le univ_nonempty havg
  let K := neighborhood A v
  have hXsq : ((X v).card : ℝ) = (K.card : ℝ) ^ 2 := by simp [X, K, sq]
  rw [hXsq] at hv
  refine ⟨K, ?_, ?_⟩
  · apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_pow, ← pow_mul]
    change δ ^ 10 * n ^ 2 / 2 ≤ _
    linarith [show (0 : ℝ) ≤ (Y v).card by positivity]
  · have hbadCount : (((K ×ˢ K).filter fun p => ¬ δ ^ 2 * m / 2 ≤ D p).card : ℝ) = (Y v).card := by
      simp [Y, X, K, bad, not_le]
    have hsplit := card_filter_add_card_filter_not (s := K ×ˢ K) (p := fun p => δ ^ 2 * m / 2 ≤ D p)
    have hr := congrArg (fun q : ℕ => (q : ℝ)) hsplit
    push_cast at hr
    rw [hbadCount, card_product] at hr
    push_cast at hr
    change 9 / 10 * (K.card : ℝ) ^ 2 ≤ (((K ×ˢ K).filter fun p => δ ^ 2 * m / 2 ≤ D p).card : ℝ)
    nlinarith [show 0 ≤ δ ^ 10 * n ^ 2 / 2 by positivity, sq_nonneg (K.card : ℝ)]

/-- A uniform lower bound on neighborhood sizes implies the average-intersection
hypothesis of Lemma 7.4, in unnormalized counting measure. -/
theorem intersections_of_min_degree [Nonempty V] (A : ι → Finset V) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdegree : ∀ i, δ * Fintype.card V ≤ ((A i).card : ℝ)) :
    δ ^ 2 * Fintype.card V * (Fintype.card ι : ℝ) ^ 2 ≤
      ∑ p : ι × ι, ((A p.1 ∩ A p.2).card : ℝ) := by
  classical
  let B (v : V) := univ.filter fun i => v ∈ A i
  have hdegrees : (∑ i, (A i).card) = ∑ v, (B v).card := by
    calc
      _ = ∑ i, ∑ v : V, if v ∈ A i then 1 else 0 := by
        refine sum_congr rfl fun i _ => ?_
        rw [← card_filter]
        simp
      _ = _ := by rw [sum_comm]; simp only [B, card_filter]
  have hcommon : (∑ p : ι × ι, (A p.1 ∩ A p.2).card) = ∑ v, (B v).card ^ 2 := by
    calc
      _ = ∑ p : ι × ι, ∑ v : V, if v ∈ A p.1 ∩ A p.2 then 1 else 0 := by
        refine sum_congr rfl fun p _ => ?_
        rw [← card_filter]
        congr 1
        ext v
        simp
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun v _ => ?_
        rw [← card_filter]
        have he : (univ.filter fun p : ι × ι => v ∈ A p.1 ∩ A p.2) = B v ×ˢ B v := by
          ext p
          simp [B]
        rw [he, card_product, sq]
  let m : ℝ := Fintype.card V
  let n : ℝ := Fintype.card ι
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have htotal : δ * m * n ≤ ∑ v, ((B v).card : ℝ) := by
    calc
      _ = ∑ _i : ι, δ * m := by simp [n, mul_comm]
      _ ≤ ∑ i, ((A i).card : ℝ) := sum_le_sum fun i _ => hdegree i
      _ = _ := by exact_mod_cast hdegrees
  have hcs : (∑ v, ((B v).card : ℝ)) ^ 2 ≤ m * ∑ v, ((B v).card : ℝ) ^ 2 := by
    simpa [m] using pow_sum_le_card_mul_sum_pow (s := (univ : Finset V))
      (f := fun v => ((B v).card : ℝ)) (fun _ _ => Nat.cast_nonneg _) 1
  have hsum : (∑ p : ι × ι, ((A p.1 ∩ A p.2).card : ℝ)) = ∑ v, ((B v).card : ℝ) ^ 2 := by
    exact_mod_cast hcommon
  rw [hsum]
  apply le_of_mul_le_mul_left (a := m) _ hm
  calc
    _ = (δ * m * n) ^ 2 := by dsimp [n, m]; ring
    _ ≤ (∑ v, ((B v).card : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) htotal 2
    _ ≤ _ := hcs

/-- The minimum-degree formulation of Gowers 7.4. -/
theorem gowers_7_4_of_min_degree [Nonempty ι] [Nonempty V] (A : ι → Finset V)
    {δ : ℝ} (hδ : 0 < δ) (hdegree : ∀ i, δ * Fintype.card V ≤ ((A i).card : ℝ)) :
    ∃ K : Finset ι, δ ^ 5 * Fintype.card ι / Real.sqrt 2 ≤ (K.card : ℝ) ∧
      (9 / 10 : ℝ) * (K.card : ℝ) ^ 2 ≤
        (((K ×ˢ K).filter fun p => δ ^ 2 * Fintype.card V / 2 ≤
          ((A p.1 ∩ A p.2).card : ℝ)).card : ℝ) :=
  gowers_7_4 A hδ (intersections_of_min_degree A hδ.le hdegree)

end E138.BSG
