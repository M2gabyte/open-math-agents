import Erdos138.WeylInverse
import Erdos138.WeylFejer

/-! Quantitative recurrence of a single monomial modulo an arbitrary positive
integer, using short-shift Weyl differencing and the indexed Fejér estimate. -/

namespace E138.Weyl

open Finset Polynomial Erdos138IntervalFourier
open scoped BigOperators

private theorem radius_lift {P : ℕ} [NeZero P] (z : ℤ) :
    radius (z : ZMod P) ≤ z.natAbs :=
  ZMod.natAbs_min_of_le_div_two P _ _ (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

private theorem radius_nat_mul {P : ℕ} [NeZero P] (n : ℕ) (a : ZMod P) :
    radius ((n:ZMod P)*a) ≤ n * radius a := by
  induction n with
  | zero => simp [radius]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Nat.succ_mul]
    exact (ZMod.natAbs_valMinAbs_add_le _ _).trans
      ((Int.natAbs_add_le _ _).trans (Nat.add_le_add_right ih _))

private theorem radius_abs_mul {P : ℕ} [NeZero P] (z : ℤ) (a : ZMod P) :
    radius ((z.natAbs : ZMod P)*a) = radius ((z : ZMod P)*a) := by
  cases z with
  | ofNat n => simp
  | negSucc n =>
    simp only [Int.natAbs_negSucc, Int.cast_negSucc, Nat.cast_succ, neg_mul, radius,
      ZMod.natAbs_valMinAbs_neg]

/-- For every integer scale X ≥ 1, some 1 ≤ p ≤ T has circular radius at
most P/X. The entire length requirement is explicit, uniform in P and a. -/
theorem monomial_recurrence_at_scale {P k X T : ℕ} [NeZero P] (a : ZMod P)
    (hk : 0 < k) (hX : 0 < X) (hT : (k.factorial*(8*X)^(2^k))^k ≤ T) :
    ∃ p : ℕ, 0 < p ∧ p ≤ T ∧ radius ((p : ZMod P)^k*a) * X ≤ P := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let k := j+1
  let U := (8*X)^(2^k)
  let M := k.factorial*U
  change M^k ≤ T at hT
  have hk' : 0 < k := Nat.succ_pos _
  have hU : 0 < U := by dsimp [U]; positivity
  have hM : 0 < M := Nat.mul_pos k.factorial_pos hU
  have hMT : M ≤ T := (Nat.le_pow hk').trans hT
  have hUT : U ≤ T := (Nat.le_mul_of_pos_left _ k.factorial_pos).trans hMT
  have ht : 0 < T := hM.trans_le hMT
  have hP := NeZero.pos P
  let m := (P-1)/X+1
  have hm : 0 < m := Nat.succ_pos _
  have hmP : m ≤ P := by dsimp [m]; have := Nat.div_le_self (P-1) X; omega
  have hPx : P ≤ m*X := by
    have hmod := Nat.mod_lt (P-1) hX
    have hsplit := Nat.mod_add_div (P-1) X
    rw [Nat.mul_comm X] at hsplit
    dsimp [m]
    rw [Nat.add_mul, one_mul]
    omega
  let s := Ico (1:ℤ) ((T:ℤ)+1)
  have hs : s.card = T := by simp [s, Int.card_Ico]
  have hspos : s.Nonempty := card_pos.mp (hs ▸ ht)
  let x (n : ℤ) : ZMod P := (n:ZMod P)^k*a
  by_contra! hnone
  have hmiss (n : ℤ) (hn : n ∈ s) (i : ℕ) (hi : i < m) (b : ℕ) (hb : b < m) :
      x n ≠ (i:ZMod P)-(b:ZMod P) := by
    intro he
    have hi' : ((i:ℤ)-(b:ℤ)).natAbs < m := by omega
    have he' : x n = (((i:ℤ)-(b:ℤ) : ℤ) : ZMod P) := by simpa using he
    have hr : radius (x n) < m := he' ▸ (radius_lift (P := P) _).trans_lt hi'
    have hn' : 1 ≤ n ∧ n < (T:ℤ)+1 := mem_Ico.mp hn
    have hp := hnone n.toNat (by omega) (by omega)
    have he'' : ((n.toNat:ℕ):ZMod P) = (n:ZMod P) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [he''] at hp
    have hr' : radius (x n) ≤ (P-1)/X := by change _ < (P-1)/X+1 at hr; omega
    have hmul := (Nat.mul_le_mul_right X hr').trans (Nat.div_mul_le_self (P-1) X)
    exact (Nat.not_le_of_gt hp) (hmul.trans (Nat.sub_le ..))
  have hPxR : (P:ℝ) ≤ (m:ℝ)*X := by exact_mod_cast hPx
  have hcut : 2*(P:ℝ)^2 ≤ (2*X^2 : ℕ)*(m:ℝ)^2 := by
    push_cast
    calc
      _ ≤ 2*((m:ℝ)*X)^2 := by gcongr
      _ = _ := by ring
  obtain ⟨r, hr, hR, hscore⟩ := indexed_interval_low_frequency s x hspos hm hmP
    (show 0 < 2*X^2 by positivity) hcut hmiss
  let F : (ZMod P)[X] := monomial k (a*r)
  have heval : indexedChar s x r = phaseSum F 1 ((T:ℤ)+1) := by
    unfold indexedChar phaseSum
    apply sum_congr rfl
    intro n _
    simp only [F, x, eval_monomial]
    congr 1
    ring
  rw [heval, hs] at hscore
  have hPR : (0:ℝ) < P := by exact_mod_cast hP
  have hXR : (0:ℝ) < X := by exact_mod_cast hX
  have hscore' : (T:ℝ)/(2*X : ℕ) ≤ ‖phaseSum F 1 ((T:ℤ)+1)‖ := by
    apply le_trans _ hscore
    push_cast
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hPxR (Nat.cast_nonneg (α := ℝ) T)]
  have hbase : 4*(2*X) = 8*X := by omega
  obtain ⟨q, hq, hden, hrad⟩ := short_weyl_inverse j F 1 ((T:ℤ)+1)
    (show 0 < 2*X by omega) (natDegree_monomial_le _)
    (by simpa only [hbase] using hUT) hs.le hscore'
  change q.natAbs*(4*(2*X))^2 ≤ k.factorial*(4*(2*X))^(2^k) at hden
  rw [hbase] at hden hrad
  have hc : F.coeff (j+1) = a*r := by simp [F, k]
  rw [hc] at hrad
  let z := q*r.valMinAbs
  let p := z.natAbs
  have hp : 0 < p := Int.natAbs_pos.mpr (mul_ne_zero hq ((r.valMinAbs_eq_zero).not.mpr hr))
  have hpM : p ≤ M := calc
    p = q.natAbs * radius r := Int.natAbs_mul ..
    _ ≤ q.natAbs * (8*X)^2 := by
      apply Nat.mul_le_mul_left
      exact hR.trans (by ring_nf; omega)
    _ ≤ M := hden
  have hlink : radius ((p:ZMod P)*a) = radius ((q:ZMod P)*(a*r)) := by
    rw [show p = z.natAbs from rfl, radius_abs_mul]
    congr 1
    simp only [z, Int.cast_mul, ZMod.coe_valMinAbs]
    ring
  have hpow : X*(8*X)^(2^j) ≤ U := by
    have hj : 0 < 2^j := by positivity
    have hh : X ≤ (8*X)^(2^j) := (show X ≤ 8*X by omega).trans (Nat.le_pow hj)
    calc
      _ ≤ (8*X)^(2^j)*(8*X)^(2^j) := Nat.mul_le_mul_right _ hh
      _ = U := by dsimp [U, k]; rw [pow_succ 2 j, pow_mul, sq]
  have hcost : p^j * (X * (8*X)^(2^j)) ≤ T := calc
    _ ≤ M^j * M := Nat.mul_le_mul (Nat.pow_le_pow_left hpM _)
      (hpow.trans (Nat.le_mul_of_pos_left _ k.factorial_pos))
    _ = M^k := (pow_succ M j).symm
    _ ≤ T := hT
  apply (Nat.not_le_of_gt (hnone p hp (hpM.trans hMT)))
  apply Nat.le_of_mul_le_mul_right _ ht
  calc
    radius ((p:ZMod P)^(j+1)*a)*X*T ≤ (p^j * radius ((p:ZMod P)*a))*X*T := by
      gcongr
      rw [pow_succ, mul_assoc, ← Nat.cast_pow]
      exact radius_nat_mul _ _
    _ = (p^j*X)*(radius ((q:ZMod P)*(a*r))*T) := by rw [← hlink]; ring
    _ ≤ (p^j*X)*(P*(8*X)^(2^j)) := Nat.mul_le_mul_left _ hrad
    _ = P*(p^j*(X*(8*X)^(2^j))) := by ring
    _ ≤ P*T := Nat.mul_le_mul_left _ hcost

end E138.Weyl
