import Erdos138.WeylShift
import Erdos138.IntervalFourier

/-! Short-shift Weyl differencing for polynomials on any finite cyclic group.
The inverse conclusion resolves the leading coefficient at scale 1/T. -/

namespace E138.Weyl

open Finset Polynomial Erdos138IntervalFourier
open scoped BigOperators ComplexConjugate

noncomputable def phaseSum {P : ℕ} [NeZero P] (F : (ZMod P)[X]) (u v : ℤ) : ℂ :=
  ∑ x ∈ Ico u v, ZMod.stdAddChar (F.eval (x : ZMod P))

private theorem norm_phaseSum_le {P : ℕ} [NeZero P] (F : (ZMod P)[X]) (u v : ℤ) :
    ‖phaseSum F u v‖ ≤ (Ico u v).card := by
  simpa only [phaseSum, AddChar.norm_apply, sum_const, nsmul_eq_mul, mul_one] using
    norm_sum_le (Ico u v) (fun x : ℤ => ZMod.stdAddChar (F.eval (x : ZMod P)))

private theorem shift_degree {R : Type*} [CommRing R] {F : R[X]} {d : ℕ}
    (hF : F.natDegree ≤ d+1) (h : R) : (F - taylor h F).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_sub]
  by_cases he : j = F.natDegree
  · rw [he, coeff_taylor_natDegree, coeff_natDegree, sub_self]
  · have hlt : F.natDegree < j := by omega
    rw [coeff_eq_zero_of_natDegree_lt hlt, coeff_eq_zero_of_natDegree_lt, sub_zero]
    rwa [natDegree_taylor]

private theorem shift_coeff {R : Type*} [CommRing R] {F : R[X]} {d : ℕ}
    (hF : F.natDegree ≤ d+1) (h : R) :
    (F - taylor h F).coeff d = -((d+1 : ℕ) : R) * h * F.coeff (d+1) := by
  have hle := natDegree_hasseDeriv_le F d
  have hdeg : (hasseDeriv d F).natDegree < 2 := by omega
  rw [coeff_sub, taylor_coeff, eval_eq_sum_range' hdeg]
  simp [sum_range_succ, hasseDeriv_coeff, Nat.add_comm 1 d, Nat.choose_succ_self_right]
  ring

/-- A large sum on an interval of at most T terms yields a lower-degree phase of
bias at least 1/(4 B²) on a subinterval, for a nonzero shift of size < 8 B². -/
theorem short_polynomial_step {P : ℕ} [NeZero P] (F : (ZMod P)[X]) {d B T : ℕ}
    (u v : ℤ) (hF : F.natDegree ≤ d+1) (hB : 0 < B) (hsize : 8*B^3 ≤ T)
    (hlen : (Ico u v).card ≤ T) (hscore : (T:ℝ)/B ≤ ‖phaseSum F u v‖) :
    ∃ (h u' v' : ℤ) (D : (ZMod P)[X]), h ≠ 0 ∧ h.natAbs < 8*B^2 ∧
      (Ico u' v').card ≤ T ∧ D.natDegree ≤ d ∧
      D.coeff d = -((d+1 : ℕ) : ZMod P) * (h : ZMod P) * F.coeff (d+1) ∧
      (T:ℝ)/(4*B^2) ≤ ‖phaseSum D u' v'‖ := by
  let Q := Ico u v
  let f (x : ℤ) : ℂ := if x ∈ Q then ZMod.stdAddChar (F.eval (x : ZMod P)) else 0
  have hBR : (0:ℝ) < B := by exact_mod_cast hB
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hsize
  have hTR : (0:ℝ) < T := by exact_mod_cast hT
  have hL : (T:ℝ)/B ≤ Q.card := hscore.trans (norm_phaseSum_le F u v)
  have hLpos : (0:ℝ) < Q.card := (div_pos hTR hBR).trans_le hL
  have hQ : Q.Nonempty := card_pos.mp (by exact_mod_cast hLpos)
  have hlength : T ≤ Q.card * B := by exact_mod_cast (div_le_iff₀ hBR).mp hL
  have hH : 8*B^2 ≤ Q.card := by
    apply Nat.le_of_mul_le_mul_right _ hB
    simpa only [pow_succ B 2, mul_assoc] using hsize.trans hlength
  let δ := ((T:ℝ)/B) / Q.card
  have hδ : 0 < δ := div_pos (div_pos hTR hBR) hLpos
  have hδeq : δ * Q.card = (T:ℝ)/B := div_mul_cancel₀ _ hLpos.ne'
  have hbase : 1/(B:ℝ) ≤ δ := by
    apply (le_div_iff₀ hLpos).mpr
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_one, mul_comm] using
      mul_le_mul_of_nonneg_right (show (Q.card:ℝ) ≤ T by exact_mod_cast hlen) (inv_nonneg.mpr hBR.le)
  have hshift : 8 ≤ δ^2*(8*B^2 : ℕ) := by
    have hh := pow_le_pow_left₀ (by positivity) hbase 2
    push_cast
    calc
      8 = (1/(B:ℝ))^2*(8*B^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
  have hfSum : (∑ x ∈ Q, f x) = phaseSum F u v :=
    sum_congr rfl fun x hx => if_pos hx
  obtain ⟨h, hne, hlenH, hc⟩ := short_interval_correlation u v (8*B^2) f hQ hH
    (fun x hx => if_neg hx) (fun x hx => by change x ∈ Q at hx; simp only [f, if_pos hx, AddChar.norm_apply, le_refl])
    hδ hshift (by rw [show Ico u v = Q from rfl, hδeq, hfSum]; exact hscore)
  let u' := max u (u-h)
  let v' := min v (v-h)
  have hfilter : Q.filter (fun x => x+h ∈ Q) = Ico u' v' := by
    ext x
    simp only [Q, u', v', mem_filter, mem_Ico, max_le_iff, lt_min_iff]
    omega
  let D := F - taylor (h:ZMod P) F
  have he : shiftCorrelation Q f h = phaseSum D u' v' := by
    rw [phaseSum, ← hfilter, sum_filter, shiftCorrelation]
    apply sum_congr rfl
    intro x hx
    by_cases hxh : x+h ∈ Q
    · simp only [f, if_pos hx, if_pos hxh, D, eval_sub, taylor_eval, Int.cast_add]
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
      rfl
    · simp only [f, if_neg hxh, star_zero, mul_zero]
  refine ⟨h, u', v', D, hne, hlenH, ?_, shift_degree hF _, shift_coeff hF _, ?_⟩
  · rw [← hfilter]
    exact (card_filter_le ..).trans hlen
  · change _ ≤ ‖shiftCorrelation Q f h‖ at hc
    rw [he] at hc
    apply le_trans _ hc
    change _ ≤ δ^2*Q.card/4
    calc
      (T:ℝ)/(4*B^2) = (1/B)*((T:ℝ)/B)/4 := by ring
      _ ≤ δ*((T:ℝ)/B)/4 := by gcongr
      _ = _ := by rw [← hδeq]; ring

private theorem linear_bound {P : ℕ} [NeZero P] (F : (ZMod P)[X]) (u v : ℤ)
    (hF : F.natDegree ≤ 1) (hne : F.coeff 1 ≠ 0) :
    ‖phaseSum F u v‖ ≤ (P:ℝ)/(2*radius (F.coeff 1)) := by
  have ha (x : ZMod P) : F.eval x = F.coeff 0 + x * F.coeff 1 := by
    rw [eval_eq_sum_range' (show F.natDegree < 2 by omega)]
    simp [sum_range_succ, mul_comm]
  have he : phaseSum F u v = ZMod.stdAddChar (F.coeff 0) *
      ∑ j ∈ range (v-u).toNat, ZMod.stdAddChar (((u:ZMod P)+(j:ZMod P))*F.coeff 1) := by
    rw [phaseSum, sum_integerInterval_eq_range, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [ha, Int.cast_add, Int.cast_natCast, AddChar.map_add_eq_mul]
  rw [he, norm_mul, AddChar.norm_apply, one_mul, cast_radius]
  exact (interval_character_sum (F.coeff 1) u (v-u).toNat hne).trans (min_le_right _ _)

/-- An inverse Weyl bound at resolution 1/T. The signed denominator `q` is
nonzero as an integer, including when it annihilates the leading coefficient.
There is no primality or injectivity hypothesis. -/
theorem short_weyl_inverse {P : ℕ} [NeZero P] (j : ℕ) (F : (ZMod P)[X]) (u v : ℤ)
    {B T : ℕ} (hB : 0 < B) (hF : F.natDegree ≤ j+1)
    (hsize : (4*B)^(2^(j+1)) ≤ T) (hlen : (Ico u v).card ≤ T)
    (hscore : (T:ℝ)/B ≤ ‖phaseSum F u v‖) :
    ∃ q : ℤ, q ≠ 0 ∧
      q.natAbs * (4*B)^2 ≤ (j+1).factorial * (4*B)^(2^(j+1)) ∧
      radius ((q:ZMod P)*F.coeff (j+1)) * T ≤ P * (4*B)^(2^j) := by
  induction j generalizing B F u v with
  | zero =>
    refine ⟨1, one_ne_zero, by simp, ?_⟩
    simp only [zero_add, Int.cast_one, one_mul, pow_zero, pow_one]
    by_cases he : F.coeff 1 = 0
    · simp [he, radius]
    have hr : 0 < radius (F.coeff 1) := by
      simpa [radius, Nat.pos_iff_ne_zero] using he
    have h := hscore.trans (linear_bound F u v hF he)
    have hBR : (0:ℝ) < B := by exact_mod_cast hB
    have hRR : (0:ℝ) < radius (F.coeff 1) := by exact_mod_cast hr
    have hh := (div_le_div_iff₀ hBR (mul_pos zero_lt_two hRR)).mp h
    have hn : T * (2 * radius (F.coeff 1)) ≤ P * B := by exact_mod_cast hh
    calc
      radius (F.coeff 1) * T ≤ T * (2 * radius (F.coeff 1)) := by
        rw [mul_comm (radius _) T]; gcongr; omega
      _ ≤ P * B := hn
      _ ≤ _ := by gcongr; omega
  | succ j ih =>
    let B' := 4*B^2
    have hB' : 0 < B' := by dsimp [B']; positivity
    have hsquare : 4*B' = (4*B)^2 := by dsimp [B']; ring
    have hpowers (i : ℕ) : (4*B')^(2^i) = (4*B)^(2^(i+1)) := by
      rw [hsquare, ← pow_mul, pow_succ 2 i, Nat.mul_comm 2 (2^i)]
    have h4 : 4 ≤ 2^(j+2) := by
      calc
        4 = 2^(0+2) := by decide
        _ ≤ _ := pow_le_pow_right' (by decide) (by omega)
    have hs : 8*B^3 ≤ T := calc
      8*B^3 ≤ (4*B)^3 := by ring_nf; omega
      _ ≤ (4*B)^(2^(j+2)) := pow_le_pow_right' (by omega) (by omega)
      _ ≤ T := hsize
    obtain ⟨h, u', v', D, hne, hh, hlen', hD, hc, hscore'⟩ :=
      short_polynomial_step F u v hF hB hs hlen hscore
    have hs' : (4*B')^(2^(j+1)) ≤ T := (hpowers (j+1)) ▸ hsize
    obtain ⟨q, hq, hqsize, hrad⟩ := ih D u' v' hB' hD hs' hlen'
      (by simpa only [B', Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using hscore')
    let z : ℤ := -((j+2 : ℕ) : ℤ) * h * q
    have hdeg : (j+2 : ℤ) ≠ 0 := by omega
    have hz : z ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hdeg)) hne) hq
    have habs : z.natAbs = (j+2)*h.natAbs*q.natAbs := by simp only [z, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
    have hsmall : h.natAbs * (4*B)^2 ≤ (4*B')^2 := by
      rw [hsquare, sq ((4*B)^2)]
      apply Nat.mul_le_mul_right
      exact hh.le.trans (by ring_nf; omega)
    refine ⟨z, hz, ?_, ?_⟩
    · calc
        z.natAbs * (4*B)^2 = (j+2)*(q.natAbs*(h.natAbs*(4*B)^2)) := by rw [habs]; ring
        _ ≤ (j+2)*(q.natAbs*(4*B')^2) := by gcongr
        _ ≤ (j+2)*((j+1).factorial*(4*B')^(2^(j+1))) := Nat.mul_le_mul_left _ hqsize
        _ = _ := by rw [hpowers, Nat.factorial_succ (j+1)]; ac_rfl
    · rw [hpowers, hc] at hrad
      have he : (z:ZMod P)*F.coeff (j+2) =
          (q:ZMod P)*(-((j+2:ℕ):ZMod P)*(h:ZMod P)*F.coeff (j+2)) := by
        simp only [z, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
        ring
      rwa [he]

end E138.Weyl
