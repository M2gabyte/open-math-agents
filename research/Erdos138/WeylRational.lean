import Erdos138.WeylInverse

/-! Forward cancellation near a reduced rational for finite cyclic polynomial
phases. The approximation hypothesis is the integer form of |α-b/d| ≤ d⁻². -/

namespace E138.Weyl

open Finset Polynomial Erdos138IntervalFourier

private theorem rational_separation {P d : ℕ} [NeZero P] (a : ZMod P) (b m : ℤ)
    (hc : IsCoprime (d:ℤ) b) (hm : m ≠ 0) (hd : 2*m.natAbs ≤ d)
    (ha : d * ((d:ℤ)*a.valMinAbs - b*(P:ℤ)).natAbs ≤ P) :
    P ≤ 2*d*radius ((m:ZMod P)*a) := by
  let e := ((m:ZMod P)*a).valMinAbs
  let Δ := (d:ℤ)*a.valMinAbs-b*(P:ℤ)
  have he : (e:ZMod P) = (m:ZMod P)*a := ZMod.coe_valMinAbs _
  have hz : (((m*a.valMinAbs-e : ℤ) : ZMod P)) = 0 := by
    rw [Int.cast_sub, Int.cast_mul, ZMod.coe_valMinAbs, he, sub_self]
  obtain ⟨l, hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mp hz
  let w := m*b - l*(d:ℤ)
  have hw : w*(P:ℤ) = (d:ℤ)*e-m*Δ := by
    dsimp only [w, Δ]
    linear_combination (d:ℤ)*hl
  have hne : w ≠ 0 := by
    intro hzero
    have hdiv : (d:ℤ) ∣ m*b := ⟨l, by dsimp [w] at hzero; linear_combination hzero⟩
    obtain ⟨c,hc'⟩ := hc.dvd_of_dvd_mul_right hdiv
    have hcn : c ≠ 0 := by rintro rfl; simp_all
    have heq : m.natAbs = d*c.natAbs := by rw [hc', Int.natAbs_mul, Int.natAbs_natCast]
    have hle : d ≤ m.natAbs := heq ▸ Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hcn)
    have hpos := Int.natAbs_pos.mpr hm
    omega
  have hnorm : w.natAbs*P ≤ d*e.natAbs + m.natAbs*Δ.natAbs := calc
    _ = (w*(P:ℤ)).natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
    _ = ((d:ℤ)*e + -(m*Δ)).natAbs := by rw [hw, sub_eq_add_neg]
    _ ≤ ((d:ℤ)*e).natAbs + (-(m*Δ)).natAbs := Int.natAbs_add_le _ _
    _ = _ := by simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
  have hlarge := (Nat.le_mul_of_pos_left P (Int.natAbs_pos.mpr hne)).trans hnorm
  have herror : 2*(m.natAbs*Δ.natAbs) ≤ P := calc
    _ = (2*m.natAbs)*Δ.natAbs := (Nat.mul_assoc ..).symm
    _ ≤ d*Δ.natAbs := Nat.mul_le_mul_right _ hd
    _ ≤ _ := ha
  change P ≤ 2*d*e.natAbs
  rw [Nat.mul_assoc]
  omega

/-- A rational-approximation Weyl estimate at an integer bias scale B.
Write k = j+1 and α = valMinAbs(lc)/P. If |α-b/d| ≤ 1/d² with (b,d)=1,
the two explicit denominator bounds below force the sum to be strictly
smaller than T/B. The interval may start at any integer. -/
theorem weyl_rational_cancellation {P j B T d : ℕ} [NeZero P]
    (F : (ZMod P)[X]) (u v b : ℤ) (hB : 0 < B) (hF : F.natDegree ≤ j+1)
    (hlen : (Ico u v).card ≤ T) (hsize : (4*B)^(2^(j+1)) ≤ T)
    (hc : IsCoprime (d:ℤ) b)
    (ha : d*((d:ℤ)*(F.coeff (j+1)).valMinAbs - b*(P:ℤ)).natAbs ≤ P)
    (hlo : 2*((j+1).factorial*(4*B)^(2^(j+1))) ≤ d*(4*B)^2)
    (hhi : 2*d*(4*B)^(2^j) < T) :
    ‖phaseSum F u v‖ < (T:ℝ)/B := by
  by_contra! hscore
  obtain ⟨m, hm, hden, hrad⟩ := short_weyl_inverse j F u v hB hF hsize hlen hscore
  have hd : 2*m.natAbs ≤ d := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (4*B)^2 by positivity)
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 2 hden).trans hlo
  have hsep := rational_separation (F.coeff (j+1)) b m hc hm hd ha
  exact (Nat.lt_irrefl (P*T)) (calc
    P*T ≤ (2*d*radius ((m:ZMod P)*F.coeff (j+1)))*T := Nat.mul_le_mul_right _ hsep
    _ = (2*d)*(radius ((m:ZMod P)*F.coeff (j+1))*T) := Nat.mul_assoc ..
    _ ≤ (2*d)*(P*(4*B)^(2^j)) := Nat.mul_le_mul_left _ hrad
    _ = P*(2*d*(4*B)^(2^j)) := by ring
    _ < P*T := Nat.mul_lt_mul_of_pos_left hhi (NeZero.pos P))

end E138.Weyl
