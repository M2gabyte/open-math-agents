import Erdos138.PolynomialDifferenceRegions

open Finset
open scoped BigOperators Classical

namespace E138.PolynomialDrop

/-- Two bounded integer parts differ at one of these `2H` strict thresholds.
Strict comparison makes the coding exact also at integral inputs. -/
private theorem threshold_injective {H : ℕ} {x y : ℝ} (hx : |x| ≤ H) (hy : |y| ≤ H)
    (he : ∀ j : Fin (2*H), x < (j.val : ℝ)-H+1 ↔ y < (j.val : ℝ)-H+1) : ⌊x⌋ = ⌊y⌋ := by
  have nlt (u v : ℝ) (hu : |u| ≤ H) (hv : |v| ≤ H)
      (hs : ∀ j : Fin (2*H), u < (j.val : ℝ)-H+1 → v < (j.val : ℝ)-H+1) : ¬ ⌊u⌋ < ⌊v⌋ := by
    intro h
    have ha : -(H : ℤ) ≤ ⌊u⌋ := Int.le_floor.mpr (by simpa using (abs_le.mp hu).1)
    have hb : ⌊v⌋ ≤ (H : ℤ) := by exact_mod_cast (Int.floor_le v).trans (abs_le.mp hv).2
    let j : Fin (2*H) := ⟨(⌊u⌋ + H).toNat, by omega⟩
    have hj : (j.val : ℤ) = ⌊u⌋ + H := Int.toNat_of_nonneg (by omega)
    have ht : (j.val : ℝ) = (⌊u⌋ : ℝ) + H := by exact_mod_cast hj
    have hh := hs j
    rw [ht, add_sub_cancel_right] at hh
    have hh' : (⌊u⌋ : ℝ)+1 ≤ (⌊v⌋ : ℝ) := by exact_mod_cast h
    exact (hh'.trans (Int.floor_le v)).not_gt (hh (Int.lt_floor_add_one u))
  exact le_antisymm (not_lt.mp (nlt y x hy hx fun j => (he j).mpr))
    (not_lt.mp (nlt x y hx hy fun j => (he j).mp))

private theorem binomial_sum_bound (m d : ℕ) :
    (∑ j ∈ range (d+1), m.choose j) ≤ (m+1)^d := by
  apply le_trans _ (Nat.choose_add_le_add_one_pow m d)
  rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_le_sum fun _ _ => Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.sub_le _ _))

/-- Keep the arrangement bound before the crude power estimate in Corollary 17.5.
This is needed for the cubic exponent in Proposition 17.7. -/
private theorem floor_family {d : ℕ} {V : Type*} [Fintype V]
    (L : V → Module.Dual ℝ (Fin d → ℝ)) (U : Set (Fin d → ℝ)) (H : ℕ)
    (hb : ∀ x ∈ U, ∀ v, |L v x| ≤ H) :
    ∃ F : Finset (V → ℤ), F.card ≤ (2*H*Fintype.card V+1)^d ∧
      F.card ≤ (2*H+1)^(Fintype.card V) ∧ ∀ x ∈ U, (fun v => ⌊L v x⌋) ∈ F := by
  classical
  let I := Fin (2*H) × V
  let e := (Fintype.equivFin I).symm
  let A (i : Fin (Fintype.card I)) := -L (e i).2
  let b (i : Fin (Fintype.card I)) : ℝ := -(((e i).1.val : ℝ)-H+1)
  let G := PolynomialDifference.sidePatterns A b U
  have hex (T : G) : ∃ x ∈ U, ∀ i, i ∈ T.val ↔ b i < A i x := (mem_filter.mp T.prop).2
  choose rep hrep hsign using hex
  let F := univ.image fun t : G => fun v => ⌊L v (rep t)⌋
  refine ⟨F, ?_, ?_, ?_⟩
  · calc
      F.card ≤ (univ : Finset G).card := card_image_le
      _ = G.card := by simp
      _ ≤ _ := PolynomialDifference.gowers17_4_upper A b U
      _ ≤ _ := binomial_sum_bound _ _
      _ = _ := by simp [I]
  · let J := Icc (-(H : ℤ)) (H : ℤ)
    have hs : F ⊆ Fintype.piFinset (fun _ : V => J) := by
      intro f hf
      obtain ⟨t, _, rfl⟩ := mem_image.mp hf
      apply Fintype.mem_piFinset.mpr
      intro v
      obtain ⟨hl, hu⟩ := abs_le.mp (hb _ (hrep t) v)
      exact mem_Icc.mpr ⟨Int.le_floor.mpr (by simpa using hl),
        by exact_mod_cast (Int.floor_le _).trans hu⟩
    apply (card_le_card hs).trans_eq
    have hJ : J.card = 2*H+1 := by simp [J, Int.card_Icc]; omega
    simp [Fintype.card_piFinset, hJ]
  · intro x hx
    let T := univ.filter fun i => b i < A i x
    have hT (i) : i ∈ T ↔ b i < A i x := by simp [T]
    let t : G := ⟨T, mem_filter.mpr ⟨mem_univ _, x, hx, hT⟩⟩
    refine mem_image.mpr ⟨t, mem_univ _, funext fun v => ?_⟩
    apply threshold_injective (hb _ (hrep t) v) (hb _ hx v)
    intro j
    have h := ((hsign t (e.symm (j,v))).symm.trans (hT _))
    simpa only [A, b, Equiv.apply_symm_apply, LinearMap.neg_apply, neg_lt_neg_iff] using h

private theorem quadratic_le_pow (k : ℕ) : 4*k^2+3 ≤ 2^(k+3) := by
  obtain h | ⟨n, rfl⟩ := lt_or_ge k 3 |>.imp_right Nat.exists_eq_add_of_le
  · interval_cases k <;> decide
  · induction n with
    | zero => decide
    | succ n ih =>
      rw [show 3+(n+1)+3 = (3+n+3)+1 by omega, pow_succ 2 (3+n+3)]
      exact (show 4*(3+(n+1))^2+3 ≤ (4*(3+n)^2+3)*2 by
        nlinarith only [Nat.zero_le (n^2), Nat.zero_le n]).trans (Nat.mul_le_mul_right 2 ih)

/-- Normalized cell-label patterns for slopes of absolute value at most `2k`.
The bound includes the factor `3k` needed for the cell length in p. 583. -/
theorem affine_shape_cover (k M : ℕ) (hk : 1 ≤ k) :
    ∃ C : Finset (Finset (Fin k) → ZMod M), 3*k*C.card ≤ 2^((k+1)^3) ∧
      (∀ p ∈ C, p ∅ = 0) ∧ ∀ (x : ℝ) (a : Fin k → ℝ), (∀ i, |a i| ≤ 2*(k:ℝ)) →
        (fun T => (⌊x + ∑ i ∈ T, a i⌋ : ZMod M) - (⌊x⌋ : ZMod M)) ∈ C := by
  classical
  let U : Set (Fin (k+1) → ℝ) := {v | 0 ≤ v 0 ∧ v 0 < 1 ∧ ∀ i : Fin k, |v i.succ| ≤ 2*k}
  let L (T : Finset (Fin k)) : Module.Dual ℝ (Fin (k+1) → ℝ) :=
    LinearMap.proj 0 + ∑ i ∈ T, LinearMap.proj i.succ
  let H := 2*k*k+1
  have hb (v) (hv : v ∈ U) (T : Finset (Fin k)) : |L T v| ≤ H := by
    have hT : (T.card : ℝ) ≤ k := by exact_mod_cast (show T.card ≤ k by simpa using T.card_le_univ)
    have hsum := (abs_sum_le_sum_abs (fun i : Fin k => v i.succ) T).trans
      (sum_le_sum (fun i (_ : i ∈ T) => hv.2.2 i))
    simp only [sum_const, nsmul_eq_mul] at hsum
    simp only [L, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.proj_apply]
    apply (abs_add_le ..).trans
    rw [abs_of_nonneg hv.1]
    dsimp [H]
    push_cast
    nlinarith [hv.2.1, mul_le_mul_of_nonneg_right hT (by positivity : 0 ≤ 2*(k:ℝ))]
  obtain ⟨F, hF, hF', hcov⟩ := floor_family L U H hb
  let C := (F.image (fun f => (fun T => (f T : ZMod M)))).filter fun p => p ∅ = 0
  have hc : C.card ≤ F.card := (card_le_card (filter_subset ..)).trans card_image_le
  refine ⟨C, ?_, fun _ hp => (mem_filter.mp hp).2, fun x a ha => ?_⟩
  · simp only [Fintype.card_finset, Fintype.card_fin] at hF hF'
    by_cases hk1 : k = 1
    · subst k
      norm_num [H] at hF' ⊢
      omega
    have hk2 : 2 ≤ k := by omega
    have hb₁ : 2*H*2^k+1 ≤ 2^(2*k+3) := by
      calc
        _ ≤ (4*k^2+3)*2^k := by dsimp [H]; nlinarith [Nat.one_le_two_pow (n := k)]
        _ ≤ 2^(k+3)*2^k := Nat.mul_le_mul_right _ (quadratic_le_pow k)
        _ = _ := by rw [← pow_add]; congr 1; omega
    have hk₃ : 3*k ≤ 2^(k+2) := by
      rw [pow_add]
      nlinarith [Nat.lt_two_pow_self (n := k)]
    calc
      3*k*C.card ≤ 2^(k+2)*(2^(2*k+3))^(k+1) :=
        Nat.mul_le_mul hk₃ ((hc.trans hF).trans (Nat.pow_le_pow_left hb₁ _))
      _ = 2^((k+2)+(2*k+3)*(k+1)) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
        nlinarith [Nat.mul_le_mul hk2 hk2, Nat.mul_le_mul_right (k^2) hk2,
          Nat.mul_le_mul_right k hk2])
  · let v : Fin (k+1) → ℝ := Fin.cons (Int.fract x) a
    have hv : v ∈ U := ⟨Int.fract_nonneg _, Int.fract_lt_one _, fun i => ha i⟩
    have he (T : Finset (Fin k)) : ⌊x + ∑ i ∈ T, a i⌋ = ⌊x⌋ + ⌊L T v⌋ := by
      simp only [L, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.proj_apply, v,
        Fin.cons_zero, Fin.cons_succ]
      rw [← Int.floor_intCast_add, ← add_assoc, add_comm (⌊x⌋ : ℝ), Int.fract_add_floor]
    refine mem_filter.mpr ⟨mem_image.mpr ⟨_, hcov v hv, funext fun T => ?_⟩, by simp⟩
    rw [he, Int.cast_add, add_sub_cancel_left]


end E138.PolynomialDrop
