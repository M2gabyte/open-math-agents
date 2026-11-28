import Mathlib

/-! An elementary explicit divisor bound for the product of Weyl shifts. -/

namespace E138.Weyl

open Finset
open scoped BigOperators

private theorem prime_power_divisor_cost (p a m : ℕ) (hp : 2 ≤ p) (hm : 0 < m) :
    (a+1)^m ≤ (if p < 2^m then m^m else 1) * p^a := by
  split_ifs with h
  · have hrem := Nat.mod_lt a hm
    have hsplit := Nat.mod_add_div a m
    have hblock : a+1 ≤ m*(a/m+1) := by rw [Nat.mul_add_one]; omega
    have hlin : a+1 ≤ m*2^(a/m) :=
      hblock.trans (Nat.mul_le_mul_left m (show a/m < 2^(a/m) from Nat.lt_two_pow_self))
    calc
      (a+1)^m ≤ (m*2^(a/m))^m := Nat.pow_le_pow_left hlin _
      _ = m^m * 2^(m*(a/m)) := by rw [mul_pow, ← pow_mul, Nat.mul_comm (a/m) m]
      _ ≤ m^m * p^a := by
        apply Nat.mul_le_mul_left
        exact (Nat.pow_le_pow_left hp _).trans
          (pow_le_pow_right' (by omega) (Nat.mul_div_le a m))
  · rw [one_mul]
    calc
      (a+1)^m ≤ (2^a)^m := Nat.pow_le_pow_left (show a < 2^a from Nat.lt_two_pow_self) _
      _ = (2^m)^a := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ p^a := Nat.pow_le_pow_left (Nat.le_of_not_lt h) _

/-- For every positive integer m, τ(n) ≤ m^(2^m) n^(1/m), in an
integer-power formulation. Only primes below 2^m contribute to the constant. -/
theorem divisor_power_bound {n m : ℕ} (hn : n ≠ 0) (hm : 0 < m) :
    n.divisors.card^m ≤ (m^m)^(2^m) * n := by
  have hc : (n.primeFactors.filter (fun p => p < 2^m)).card ≤ 2^m := by
    simpa only [card_range] using
      card_le_card (show n.primeFactors.filter (fun p => p < 2^m) ⊆ range (2^m) from
        fun p hp => mem_range.mpr (mem_filter.mp hp).2)
  calc
    n.divisors.card^m = ∏ p ∈ n.primeFactors, (n.factorization p + 1)^m := by
      rw [Nat.card_divisors hn, prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors, (if p < 2^m then m^m else 1)*p^(n.factorization p) :=
      Finset.prod_le_prod' fun p hp =>
        prime_power_divisor_cost p _ m (Nat.prime_of_mem_primeFactors hp).two_le hm
    _ = (m^m)^(n.primeFactors.filter (fun p => p < 2^m)).card * n := by
      rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn, ← prod_filter]
      simp
    _ ≤ _ := Nat.mul_le_mul_right _ (pow_le_pow_right' (Nat.one_le_pow _ _ hm) hc)

/-- With a prescribed nonzero product, the last r entries lie among its
divisors, and they determine the first entry by cancellation. -/
theorem shift_product_fiber_card {r n : ℕ} (hn : n ≠ 0)
    (s : Finset (Fin (r+1) → ℕ)) :
    (s.filter (fun v => ∏ i, v i = n)).card ≤ n.divisors.card^r := by
  classical
  let A := s.filter (fun v => ∏ i, v i = n)
  have prod_eq (v : A) : ∏ i, v.val i = n := (mem_filter.mp v.property).2
  let tail (v : A) (i : Fin r) : n.divisors :=
    ⟨v.val i.succ, Nat.mem_divisors.mpr ⟨prod_eq v ▸ dvd_prod_of_mem _ (mem_univ i.succ), hn⟩⟩
  have hinj : Function.Injective tail := by
    intro v w he
    have ht (i : Fin r) : v.val i.succ = w.val i.succ :=
      congrArg Subtype.val (congrFun he i)
    have hprod : (∏ i : Fin r, v.val i.succ) = ∏ i : Fin r, w.val i.succ :=
      prod_congr rfl (fun i _ => ht i)
    have hv := prod_eq v
    have hw := prod_eq w
    rw [Fin.prod_univ_succ, hprod] at hv
    rw [Fin.prod_univ_succ] at hw
    have hnz : (∏ i : Fin r, w.val i.succ) ≠ 0 := by
      intro hz
      exact hn (by simpa only [hz, mul_zero] using hw.symm)
    apply Subtype.ext
    funext i
    exact Fin.cases (mul_right_cancel₀ hnz (hv.trans hw.symm)) ht i
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective tail hinj

/-- An explicit product-multiplicity estimate for any finite family of
positive-product shift tuples, with arbitrary number of differences. -/
theorem shift_product_fiber_power_bound {r n m : ℕ} (hn : n ≠ 0) (hm : 0 < m)
    (s : Finset (Fin (r+1) → ℕ)) :
    (s.filter (fun v => ∏ i, v i = n)).card^m ≤ ((m^m)^(2^m))^r * n^r := calc
  _ ≤ (n.divisors.card^r)^m := Nat.pow_le_pow_left (shift_product_fiber_card hn s) _
  _ = (n.divisors.card^m)^r := by rw [← pow_mul, ← pow_mul, Nat.mul_comm r m]
  _ ≤ ((m^m)^(2^m)*n)^r := Nat.pow_le_pow_left (divisor_power_bound hn hm) _
  _ = _ := mul_pow ..

end E138.Weyl
