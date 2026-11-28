import OMAReductions.R_Erdos138_erdos_138_variants_upper_R1_H2_R2
import Mathlib

/-!
# Transferring a cyclic inverse theorem to the original interval

The remaining inverse theorem is stated for a subset of the whole cyclic group,
as in W. T. Gowers, A new proof of Szemerédi's theorem, Theorem 18.1. To use it
on an interval, pad the complement with the interval density and round the
fractional means to a set. Control the rounding error on all ordinary arithmetic
progressions simultaneously. Intersect the resulting partition with the interval
and sum the cell errors by Cauchy–Schwarz. The numerical estimates below keep the
original tower constants through rounding, restriction and density extraction.
-/

open Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R1


/-- The sum on any set of ordinary representatives counts the points of `A` in
the clipped cell and subtracts `δ` for each point of that cell. -/
private theorem padding_cell_sum {N P : ℕ} [NeZero P]
    (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (Q : Finset ℕ) (hQ : Q ⊆ range P) (δ : ℝ) :
    let f : ZMod P → ℝ := fun z =>
      (if z.val ∈ A then (1 : ℝ) else 0) - δ * (if z.val ∈ Icc 1 N then 1 else 0)
    (∑ x ∈ Q, f (x : ZMod P)) =
      ((A ∩ (Q ∩ Icc 1 N)).card : ℝ) - δ * ((Q ∩ Icc 1 N).card : ℝ) := by
  intro f
  have hsum (S : Finset ℕ) :
      (∑ x ∈ Q, if x ∈ S then (1 : ℝ) else 0) = ((Q ∩ S).card : ℝ) := by
    rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_one]
  have hinter : Q ∩ A = A ∩ (Q ∩ Icc 1 N) := by
    rw [inter_left_comm A Q, inter_eq_left.mpr hA]
  calc
    _ = ∑ x ∈ Q, ((if x ∈ A then (1 : ℝ) else 0) -
          δ * (if x ∈ Icc 1 N then 1 else 0)) := by
      refine sum_congr rfl fun x hx => ?_
      simp only [f, ZMod.val_natCast_of_lt (mem_range.mp (hQ hx))]
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, hsum, hsum, hinter]

/-- The interval-balanced indicator is the centered mean of a family of Bernoulli
parameters whose uniform mean is the original interval density. -/
private theorem padding_exists {N P : ℕ} [NeZero P] (hN : 0 < N) (hP : N < P)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 N) :
    let δ : ℝ := (A.card : ℝ) / N
    let f : ZMod P → ℝ := fun z =>
      (if z.val ∈ A then (1 : ℝ) else 0) - δ * (if z.val ∈ Icc 1 N then 1 else 0)
    ∃ p : ZMod P → unitInterval, (∀ z, (p z : ℝ) - δ = f z) ∧
      (𝔼 z, (p z : ℝ)) = δ := by
  intro δ f
  have hIcard : (Icc 1 N).card = N := by simp
  have hcard : A.card ≤ N := (card_le_card hA).trans_eq hIcard
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hδ : δ ∈ unitInterval :=
    ⟨div_nonneg (Nat.cast_nonneg _) hN'.le, (div_le_one hN').mpr (by exact_mod_cast hcard)⟩
  have hunit (z : ZMod P) : f z + δ ∈ unitInterval := by
    by_cases hz : z.val ∈ Icc 1 N
    · by_cases ha : z.val ∈ A
      · simpa only [f, if_pos ha, if_pos hz, mul_one, sub_add_cancel] using unitInterval.one_mem
      · simpa only [f, if_neg ha, if_pos hz, mul_one, sub_add_cancel] using unitInterval.zero_mem
    · have ha : z.val ∉ A := fun h => hz (hA h)
      simpa only [f, if_neg ha, if_neg hz, mul_zero, sub_zero, zero_add] using hδ
  refine ⟨fun z => ⟨f z + δ, hunit z⟩, fun z => add_sub_cancel_right (f z) δ, ?_⟩
  have hI : Icc 1 N ⊆ range P := fun _ hx => mem_range.mpr ((mem_Icc.mp hx).2.trans_lt hP)
  have hzero : (∑ z : ZMod P, f z) = 0 := by
    calc
      _ = ∑ x ∈ range P, f (x : ZMod P) := by
        apply sum_bij (fun z _ => z.val)
        · exact fun z _ => mem_range.mpr z.val_lt
        · exact fun _ _ _ _ h => ZMod.val_injective P h
        · exact fun x hx => ⟨(x : ZMod P), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hx)⟩
        · exact fun z _ => congrArg f (ZMod.natCast_zmod_val z).symm
      _ = ((A ∩ (range P ∩ Icc 1 N)).card : ℝ) - δ * ((range P ∩ Icc 1 N).card : ℝ) :=
        padding_cell_sum A hA (range P) (by rfl) δ
      _ = 0 := by
        rw [inter_eq_right.mpr hI, inter_eq_left.mpr hA, hIcard, div_mul_cancel₀ _ hN'.ne', sub_self]
  change (𝔼 z : ZMod P, (f z + δ)) = δ
  rw [expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card, hzero,
    zero_div, zero_add]

/-- Truncating the increasing progression at an upper endpoint retains an initial
segment of its parameter interval, including when the original start exceeds the endpoint. -/
private lemma clip_at_top (a d L N : ℕ) (hd : 0 < d) :
    ((range L).image (fun j => a + j*d)).filter (· ≤ N) =
      (range (if a ≤ N then min L ((N-a)/d+1) else 0)).image (fun j => a+j*d) := by
  ext x
  by_cases ha : a ≤ N
  · simp only [ha, if_true, mem_filter, mem_image, mem_range, lt_min_iff]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hx⟩
      refine ⟨j, ⟨hj, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr ?_)⟩, rfl⟩
      omega
    · rintro ⟨j, ⟨hj, hq⟩, rfl⟩
      refine ⟨⟨j, hj, rfl⟩, ?_⟩
      have := (Nat.le_div_iff_mul_le hd).mp (Nat.le_of_lt_succ hq)
      omega
  · simp only [ha, if_false, range_zero, image_empty, notMem_empty, iff_false, mem_filter,
      mem_image, mem_range]
    rintro ⟨⟨j, hj, rfl⟩, h⟩
    omega

/-- The intersection with `[1,N]` is an ordinary zero-based progression of the same
positive step. Only the point at zero can be lost at the lower boundary. -/
private theorem clip_interval (a d L N : ℕ) (hd : 0 < d) :
    ∃ b M : ℕ, ((range L).image (fun j => a+j*d)) ∩ Icc 1 N =
        (range M).image (fun j => b+j*d) := by
  let S := (range L).image fun j => a + j*d
  have hfilter : S ∩ Icc 1 N = (S.filter (fun x => 0 < x)).filter (· ≤ N) := by
    ext
    simp [and_assoc]
    omega
  have hfirst : ∃ b l : ℕ, S.filter (fun x => 0 < x) = (range l).image (fun j => b+j*d) := by
    cases a with
    | succ a =>
      refine ⟨a+1, L, filter_eq_self.mpr ?_⟩
      rintro x hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      omega
    | zero =>
      refine ⟨d,L-1,?_⟩
      ext x
      simp only [S, zero_add, mem_filter, mem_image, mem_range]
      constructor
      · rintro ⟨⟨j, hj, rfl⟩, hpos⟩
        obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by rintro rfl; simp at hpos)
        exact ⟨i, by omega, by rw [Nat.succ_mul]; omega⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j+1, by omega, by rw [Nat.succ_mul]; omega⟩, by omega⟩
  obtain ⟨b,l,hb⟩ := hfirst
  exact ⟨b,_, hfilter.trans ((congrArg (fun s : Finset ℕ => s.filter (· ≤ N)) hb).trans
      (clip_at_top b d l N hd))⟩

/-- A partition of cyclic representatives into ordinary progressions restricts to
an interval partition with at most its original number of cells. Empty cells are admissible. -/
private theorem restrict_partition {P N m : ℕ} (h : N < P) (a d L : Fin m → ℕ)
    (Q : Fin m → Finset ℕ) (hQ : ∀ t, Q t = (range (L t)).image (fun j => a t+j*d t))
    (hd : ∀ t, 0 < d t) (hdis : (Set.univ : Set (Fin m)).PairwiseDisjoint Q)
    (hcover : univ.biUnion Q = range P) :
    ∃ b M : Fin m → ℕ,
      (∀ t, Q t ∩ Icc 1 N = (range (M t)).image (fun j => b t+j*d t)) ∧
      (Set.univ : Set (Fin m)).PairwiseDisjoint (fun t => Q t ∩ Icc 1 N) ∧
      univ.biUnion (fun t => Q t ∩ Icc 1 N) = Icc 1 N := by
  classical
  have hcut (t : Fin m) := clip_interval (a t) (d t) (L t) N (hd t)
  choose b M hrep using hcut
  have hi : Icc 1 N ⊆ range P := fun x hx => mem_range.mpr ((mem_Icc.mp hx).2.trans_lt h)
  refine ⟨b,M,fun t => (hQ t) ▸ hrep t, hdis.mono (fun _ => inter_subset_left), ?_⟩
  rw [← biUnion_inter, hcover, inter_eq_right.mpr hi]

/-- The sum of square roots of lengths in a partition is at most the square root of
its number of cells times its total length. -/
private lemma sqrt_cell_sum {m : ℕ} (L : Fin m → ℕ) (P : ℕ) (hlen : ∑ i, L i = P) :
    (∑ i, Real.sqrt (L i : ℝ)) ≤ Real.sqrt ((m : ℝ)*P) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin m))
    (fun _ => (1:ℝ)) (fun i => Real.sqrt (L i : ℝ))
  have hl : (∑ i, (L i : ℝ)) = P := by exact_mod_cast hlen
  have hs : (∑ i, Real.sqrt (L i : ℝ))^2 ≤ (m:ℝ)*P := by
    simpa only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin,
      nsmul_one, Real.sq_sqrt (Nat.cast_nonneg _), hl] using hcs
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr hs

/-- On a partition whose total length is `P`, cellwise square-root error and a
uniform centering error give one aggregate error bound. The partition may have
been chosen after observing the completed function. -/
private theorem transfer_discrepancy {P m : ℕ} (Q : Fin m → Finset ℕ) (f g : ℕ → ℝ)
    {C b K : ℝ} (hC : 0 ≤ C) (hlen : ∑ t, (Q t).card = P)
    (hdiscr : K ≤ ∑ t, |∑ x ∈ Q t, g x|)
    (herr : ∀ t, |∑ x ∈ Q t, (g x - f x)| ≤
        C*Real.sqrt ((Q t).card : ℝ) + b*((Q t).card : ℝ)) :
    K - (C*Real.sqrt ((m:ℝ)*P) + b*P) ≤ ∑ t, |∑ x ∈ Q t, f x| := by
  have hcell (t : Fin m) : |∑ x ∈ Q t, g x| ≤
      |∑ x ∈ Q t, f x| + (C*Real.sqrt ((Q t).card : ℝ) + b*((Q t).card : ℝ)) := by
    have h := herr t
    rw [sum_sub_distrib] at h
    have ht := abs_add_le (∑ x ∈ Q t, f x) ((∑ x ∈ Q t, g x) - ∑ x ∈ Q t, f x)
    rw [add_sub_cancel] at ht
    exact ht.trans (add_le_add_right h _)
  have hs := hdiscr.trans (sum_le_sum (s := univ) (fun t _ => hcell t))
  have hl : (∑ t, ((Q t).card : ℝ)) = P := by exact_mod_cast hlen
  simp only [sum_add_distrib, ← mul_sum, hl] at hs
  have hz := mul_le_mul_of_nonneg_left (sqrt_cell_sum (fun t => (Q t).card) P hlen) hC
  linarith only [hs, hz]

/-- Transfer the discrepancy of a centered set on the whole cyclic group to the
original interval, paying the error on the actual number of cells of the partition. -/
private theorem extract_restricted_partition {P N m : ℕ} (hP : 0 < P) (hNP : N < P) (hm : 0 < m)
    (A : Finset ℕ) {δ θ η : ℝ} (f g : ℕ → ℝ) (a d L : Fin m → ℕ) (Q : Fin m → Finset ℕ)
    (hQ : ∀ t, Q t = (range (L t)).image (fun j => a t+j*d t)) (hd : ∀ t, 0 < d t)
    (hdis : (Set.univ : Set (Fin m)).PairwiseDisjoint Q) (hcover : univ.biUnion Q = range P)
    (hlocal : ∀ t, (∑ x ∈ Q t, f x) = ((A ∩ (Q t ∩ Icc 1 N)).card : ℝ) -
      δ*((Q t ∩ Icc 1 N).card : ℝ))
    (hsource : θ*(P:ℝ) ≤ ∑ t, |∑ x ∈ Q t, g x|)
    (herr : ∀ t, |∑ x ∈ Q t, (g x - f x)| ≤
      2*Real.sqrt (((Q t).card : ℝ)*Real.log P) +
      (2*Real.sqrt ((P:ℝ)*Real.log P)/(P:ℝ))*((Q t).card : ℝ))
    (hbudget : 4*Real.sqrt ((m:ℝ)*P*Real.log P) ≤ θ*P/2)
    (hgain : 4*η*(N:ℝ) ≤ θ*P/2)
    (hcount : (m:ℝ)*((N:ℝ)^η+1) ≤ η*N) :
    ∃ (m' : ℕ) (b r M : Fin m' → ℕ),
      let R (t : Fin m') := (range (M t)).image (fun j => b t + j*r t)
      (∀ t, 0 < r t) ∧ (Set.univ : Set (Fin m')).PairwiseDisjoint R ∧
      univ.biUnion R = Icc 1 N ∧ (m':ℝ)*((N:ℝ)^η+1) ≤ η*N ∧
      4*η*N ≤ ∑ t, |((A ∩ R t).card : ℝ) - δ*(M t : ℝ)| := by
  have hl : ∑ t, (Q t).card = P := by
    rw [← card_biUnion (by simpa only [coe_univ] using hdis), hcover, card_range]
  have hpR : (0:ℝ) < P := by exact_mod_cast hP
  have hlog : 0 ≤ Real.log (P:ℝ) := Real.log_nonneg (by exact_mod_cast hP : (1:ℝ) ≤ P)
  have hsum := transfer_discrepancy Q f g (C := 2*Real.sqrt (Real.log P))
    (b := 2*Real.sqrt ((P:ℝ)*Real.log P)/P) (by positivity) hl hsource (fun t => by
      simpa only [Real.sqrt_mul (Nat.cast_nonneg _), mul_comm (Real.sqrt (Real.log P)),
        mul_assoc] using herr t)
  have hmul := Real.sqrt_mul (show 0 ≤ (m:ℝ)*P by positivity) (Real.log P)
  have hsp : Real.sqrt ((P:ℝ)*Real.log P) ≤ Real.sqrt ((m:ℝ)*P*Real.log P) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hpR.le (by exact_mod_cast hm)) hlog
  rw [div_mul_cancel₀ _ hpR.ne'] at hsum
  have htotal : 4*η*N ≤ ∑ t, |∑ x ∈ Q t, f x| := by
    linarith only [hgain,hbudget,hmul,hsp,hsum]
  obtain ⟨b,M,hR,hdisR,hcoverR⟩ := restrict_partition hNP a d L Q hQ hd hdis hcover
  let R (t : Fin m) := (range (M t)).image (fun j => b t+j*d t)
  have heq : (fun t => Q t ∩ Icc 1 N) = R := funext hR
  rw [heq] at hdisR hcoverR
  refine ⟨m,b,d,M,hd,hdisR,hcoverR,hcount,?_⟩
  calc
    _ ≤ ∑ t, |∑ x ∈ Q t, f x| := htotal
    _ = ∑ t, |((A ∩ R t).card : ℝ) - δ*(M t : ℝ)| := by
      apply sum_congr rfl
      intro t _
      have hinj : Function.Injective (fun j : ℕ => b t + j*d t) :=
        fun _ _ e => Nat.eq_of_mul_eq_mul_right (hd t) (Nat.add_left_cancel e)
      rw [hlocal, hR t, card_image_of_injective _ hinj, card_range]

private theorem inverse_alpha_bound (k : ℕ) (hk : 4 ≤ k) :
    let q := 2 ^ (k - 1)
    let t := 3 * q * (8 + 3 * k) + 5
    let τ : ℝ := (1 / (256 * (k : ℝ) ^ 2 * (2 : ℝ) ^ k)) ^ q
    let α : ℝ := ((2 : ℝ) ^ t)⁻¹
    4 * α ≤ (τ / 2) ^ 3 := by
  intro q t τ α
  let c : ℝ := 256 * (k : ℝ) ^ 2 * (2 : ℝ) ^ k
  have hkpos : 0 < k := by omega
  have hc : 0 < c := by dsimp [c]; positivity
  have hdenNat : 256 * k ^ 2 * 2 ^ k ≤ 2 ^ (8 + 3 * k) := calc
    _ ≤ 256 * (2 ^ k) ^ 2 * 2 ^ k := by
      have h : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
      gcongr
    _ = _ := by rw [pow_add, show 3 * k = k * 3 by omega, pow_mul]; ring
  have hden : c ≤ (2 : ℝ) ^ (8 + 3 * k) := by dsimp only [c]; exact_mod_cast hdenNat
  have hpow : 32 * (c ^ q) ^ 3 ≤ (2 : ℝ) ^ t := calc
    _ ≤ 32 * (((2 : ℝ) ^ (8 + 3 * k)) ^ q) ^ 3 := by gcongr
    _ = _ := by
      dsimp only [t]
      rw [show 3 * q * (8 + 3 * k) = ((8 + 3 * k) * q) * 3 by ring,
        pow_add (2 : ℝ) (((8 + 3 * k) * q) * 3) 5, pow_mul (2 : ℝ) ((8 + 3 * k) * q) 3,
        pow_mul (2 : ℝ) (8 + 3 * k) q]
      ring
  change 4 * ((2 : ℝ) ^ t)⁻¹ ≤ (((1 / c) ^ q) / 2) ^ 3
  calc
    _ ≤ 4 * (32 * (c ^ q) ^ 3)⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow) (by norm_num)
    _ = _ := by simp only [mul_inv, one_div, inv_pow, div_pow]; ring

private theorem inverse_exponent_bound (k : ℕ) (hk : 4 ≤ k) :
    let q := 2 ^ (k - 1)
    let b := 2 ^ (k + 7)
    let D := 2 ^ (2 ^ (k + 8))
    let E := 2 ^ (3 * b)
    let t := 3 * q * (8 + 3 * k) + 5
    let B₀ := D * t
    16 * B₀ ≤ E := by
  intro q b D E t B₀
  have hb : b = 256 * q := by
    change 2 ^ (k + 7) = 256 * 2 ^ (k - 1)
    rw [show k + 7 = (k - 1) + 8 by omega, pow_add]
    ring
  have hkq : k ≤ q := by
    have := Nat.lt_two_pow_self (n := k - 1)
    dsimp [q]
    omega
  have hq : 4 ≤ q := by
    change 2 ^ 2 ≤ 2 ^ (k - 1)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ht : t ≤ 16 * q ^ 2 := by
    dsimp only [t]
    have := Nat.mul_le_mul_left (3 * q) (show 8 + 3 * k ≤ 8 + 3 * q by omega)
    nlinarith [Nat.mul_le_mul_left q hq]
  have ht16 : 16 * t ≤ 2 ^ b := calc
    _ ≤ 256 * q ^ 2 := by omega
    _ ≤ 256 * (2 ^ q) ^ 2 := by
      have h : q ≤ 2 ^ q := Nat.lt_two_pow_self.le
      gcongr
    _ = 2 ^ (8 + 2 * q) := by rw [pow_add, two_mul q, pow_add]; ring
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
  have hD : D = 2 ^ (2 * b) := by
    have h : 2 ^ (k + 8) = 2 * b := by dsimp [b]; rw [pow_succ]; ring
    change 2 ^ (2 ^ (k + 8)) = _
    rw [h]
  calc
    16 * B₀ = D * (16 * t) := by dsimp [B₀]; ring
    _ ≤ D * 2 ^ b := Nat.mul_le_mul_left D ht16
    _ = E := by rw [hD, ← pow_add]; dsimp [E]; congr 1; omega

/-- The fourth-power margin will absorb both the rounding cost and the logarithmic error. -/
private theorem inverse_dyadic_bounds {B₀ E : ℕ} (hB : 1 ≤ B₀) (hE : 16 * B₀ ≤ E) :
    let θ : ℝ := ((2 : ℝ) ^ B₀)⁻¹
    let η : ℝ := ((2 : ℝ) ^ E)⁻¹
    η ≤ θ / 16 ∧ 256 * η ≤ θ ^ 4 := by
  intro θ η
  have h16 : 16 * (2 : ℝ) ^ B₀ ≤ 2 ^ E := calc
    16 * (2 : ℝ) ^ B₀ = 2 ^ (B₀ + 4) := by rw [pow_add]; ring
    _ ≤ (2 : ℝ) ^ E := pow_le_pow_right₀ (by norm_num) (by omega : B₀ + 4 ≤ E)
  have h256 : 256 * ((2 : ℝ) ^ B₀) ^ 4 ≤ 2 ^ E := calc
    256 * ((2 : ℝ) ^ B₀) ^ 4 = 2 ^ (B₀ * 4 + 8) := by rw [pow_add, pow_mul]; ring
    _ ≤ (2 : ℝ) ^ E := pow_le_pow_right₀ (by norm_num) (by omega : B₀ * 4 + 8 ≤ E)
  constructor
  · calc
      η ≤ (16 * (2 : ℝ) ^ B₀)⁻¹ := inv_anti₀ (by positivity) h16
      _ = θ / 16 := by dsimp [θ]; rw [mul_inv]; ring
  · calc
      256 * η ≤ 256 * (256 * ((2 : ℝ) ^ B₀) ^ 4)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h256) (by norm_num)
      _ = θ ^ 4 := by dsimp [θ]; rw [mul_inv, inv_pow]; ring

private theorem inverse_log_lower {P η : ℝ} (hP : 0 < P) (hlarge : 2 < P ^ η) :
    1 / 2 ≤ η * Real.log P := calc
    (1 / 2 : ℝ) = 1 - (2 : ℝ)⁻¹ := by norm_num
    _ ≤ Real.log 2 := Real.one_sub_inv_le_log_of_pos (by norm_num)
    _ ≤ Real.log (P ^ η) := Real.log_le_log (by norm_num) hlarge.le
    _ = η * Real.log P := Real.log_rpow hP η

private theorem inverse_quadratic_bound {P z : ℝ} (hP : 1 ≤ P) (hz : 0 ≤ z) :
    (Real.log P * z) ^ 2 / 2 ≤ P ^ z := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hP)]
  simpa only [show Nat.factorial 2 = 2 by decide, Nat.cast_ofNat] using
    Real.pow_div_factorial_le_exp _ (mul_nonneg (Real.log_nonneg hP) hz) 2

private theorem inverse_log_absorption {P θ η : ℝ} (hP : 1 ≤ P)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hη : 0 < η) (hgap : 256 * η ≤ θ ^ 4)
    (hlarge : 2 < P ^ η) :
    8 ≤ η * P ^ (θ / 2) ∧ 64 * Real.log P ≤ θ ^ 2 * P ^ θ := by
  let x := Real.log P
  have hx : 0 ≤ x := Real.log_nonneg hP
  have hηx : 1 / 2 ≤ η * x := inverse_log_lower (zero_lt_one.trans_le hP) hlarge
  have hθx : 128 ≤ θ ^ 4 * x := calc
    (128 : ℝ) ≤ 256 * η * x := by linarith only [hηx]
    _ ≤ θ ^ 4 * x := mul_le_mul_of_nonneg_right hgap hx
  have hθx' : 128 ≤ θ ^ 2 * x :=
    hθx.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ.le hθ₁ (by decide : 2 ≤ 4)) hx)
  have hquad (z : ℝ) (hz : 0 ≤ z) : (x * z) ^ 2 / 2 ≤ P ^ z := inverse_quadratic_bound hP hz
  constructor
  · have hprod : (64 : ℝ) ≤ (θ ^ 2 * x) * (η * x) := calc
      (64 : ℝ) = 128 * (1 / 2) := by norm_num
      _ ≤ _ := mul_le_mul hθx' hηx (by norm_num) (by positivity)
    nlinarith only [hprod, mul_le_mul_of_nonneg_left (hquad (θ / 2) (by positivity)) hη.le]
  · change 64 * x ≤ θ ^ 2 * P ^ θ
    nlinarith only [mul_le_mul_of_nonneg_right hθx hx,
      mul_le_mul_of_nonneg_left (hquad θ hθ.le) (sq_nonneg θ)]

/-- Uniform estimates for the number of cells and the square-root discrepancy error. -/
private theorem inverse_real_comparison {N P m θ η : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hη : 0 < η) (hgap : 256 * η ≤ θ ^ 4) (hlarge : 2 < N ^ η)
    (hlow : 2 * N < P) (hhigh : P ≤ 4 * N) (hm : m ≤ P ^ (1 - θ)) :
    m * (N ^ η + 1) ≤ η * N ∧ 4 * Real.sqrt (m * P * Real.log P) ≤ θ * P / 2 := by
  have hN : 0 < N := by linarith only [hlow, hhigh]
  have hP : 0 < P := by linarith only [hlow, hN]
  have hNP : N ^ η ≤ P ^ η :=
    Real.rpow_le_rpow hN.le (by linarith only [hlow, hN]) hη.le
  have hPbig := hlarge.trans_le hNP
  have hP₁ : 1 ≤ P := by
    by_contra! h
    linarith only [hPbig, Real.rpow_le_one hP.le h.le hη.le]
  obtain ⟨h8, hlog⟩ := inverse_log_absorption hP₁ hθ hθ₁ hη hgap hPbig
  constructor
  · let T := P ^ (θ / 2)
    have hT : 0 < T := Real.rpow_pos_of_pos hP _
    have hηhalf : η ≤ θ / 2 := by
      linarith only [hgap, hη, pow_le_of_le_one hθ.le hθ₁ (by decide : 4 ≠ 0)]
    have hfactor : N ^ η + 1 ≤ 2 * T := by
      have hle : N ^ η ≤ T := hNP.trans (Real.rpow_le_rpow_of_exponent_le hP₁ hηhalf)
      have hone : 1 ≤ T := Real.one_le_rpow hP₁ (by positivity : 0 ≤ θ / 2)
      linarith only [hle, hone]
    have hprod : P ^ (1 - θ) * T * T = P := by
      dsimp only [T]
      rw [← Real.rpow_add hP, ← Real.rpow_add hP, show 1 - θ + θ / 2 + θ / 2 = 1 by ring,
        Real.rpow_one]
    have hstep := mul_le_mul hm hfactor (show 0 ≤ N ^ η + 1 by positivity)
      (Real.rpow_pos_of_pos hP (1 - θ)).le
    change 8 ≤ η * T at h8
    apply (mul_le_mul_iff_of_pos_right hT).mp
    calc
      _ ≤ (P ^ (1 - θ) * (2 * T)) * T := mul_le_mul_of_nonneg_right hstep hT.le
      _ = 2 * P := by linarith only [hprod]
      _ ≤ η * N * T := by nlinarith only [hhigh, mul_le_mul_of_nonneg_right h8 hN.le]
  · have hmass : m * P ^ θ ≤ P := calc
      _ ≤ P ^ (1 - θ) * P ^ θ := mul_le_mul_of_nonneg_right hm (Real.rpow_pos_of_pos hP θ).le
      _ = P := by rw [← Real.rpow_add hP, sub_add_cancel, Real.rpow_one]
    have hsquare : m * P * Real.log P ≤ (θ * P / 8) ^ 2 := by
      apply (mul_le_mul_iff_of_pos_right (Real.rpow_pos_of_pos hP θ)).mp
      nlinarith only [mul_le_mul_of_nonneg_right hmass (mul_nonneg hP.le (Real.log_nonneg hP₁)),
        mul_le_mul_of_nonneg_right hlog (sq_nonneg P)]
    have hsqrt := Real.sqrt_le_iff.mpr ⟨(by positivity : 0 ≤ θ * P / 8), hsquare⟩
    linarith only [hsqrt]

private theorem inverse_sampling_margin {q t E : ℕ} (hqt : q ≤ 2 ^ t) (hEt : 4 * t + 4 ≤ E) :
    16 * ((2 : ℝ) ^ E)⁻¹ * (q : ℝ) ^ 2 ≤ (((2 : ℝ) ^ t)⁻¹) ^ 2 := by
  have hpow : 16 * ((2 : ℝ) ^ t) ^ 2 * ((2 : ℝ) ^ t) ^ 2 ≤ (2 : ℝ) ^ E := calc
    _ = (2 : ℝ) ^ (4 * t + 4) := by
      rw [pow_add, show 4 * t = t * 4 by omega, pow_mul]; ring
    _ ≤ (2 : ℝ) ^ E := pow_le_pow_right₀ (by norm_num) hEt
  have hq : (q : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast hqt
  calc
    _ ≤ 16 * ((2 : ℝ) ^ E)⁻¹ * ((2 : ℝ) ^ t) ^ 2 := by gcongr
    _ = (16 * ((2 : ℝ) ^ t) ^ 2) / (2 : ℝ) ^ E := by ring
    _ ≤ 1 / ((2 : ℝ) ^ t) ^ 2 :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa only [one_mul] using hpow)
    _ = _ := by rw [one_div, inv_pow]

/-- The centering term is at most α and the collision and exceptional-event terms
together are at most α. Only the lower bound on the modulus enters this estimate. -/
private theorem inverse_sampling_comparison {q t E : ℕ} {P : ℝ}
    (hq : 1 ≤ q) (hqt : q ≤ 2 ^ t) (hEt : 4 * t + 4 ≤ E) (hP : 1 ≤ P) :
    let α : ℝ := ((2 : ℝ) ^ t)⁻¹
    let η : ℝ := ((2 : ℝ) ^ E)⁻¹
    2 < P ^ η →
      2 * (q : ℝ) * Real.sqrt (P * Real.log P) / P ≤ α ∧
      2 * (q.choose 2 : ℝ) / P + 2 / P ^ 5 ≤ α := by
  intro α η hlarge
  have hPpos : 0 < P := zero_lt_one.trans_le hP
  have hη : 0 < η := by dsimp [η]; positivity
  have hα : 0 < α := by dsimp [α]; positivity
  have hα₁ : α ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hmargin : 16 * η * (q : ℝ) ^ 2 ≤ α ^ 2 := inverse_sampling_margin hqt hEt
  have hx := Real.log_nonneg hP
  have hηx := inverse_log_lower hPpos hlarge
  have hmin : 1 ≤ 2 * η * P := by
    linarith only [hηx, mul_le_mul_of_nonneg_left (Real.log_le_self hPpos.le) hη.le]
  have hlog : Real.log P ≤ 4 * η * P := by
    have hs : (Real.log P) ^ 2 / 2 ≤ P := by
      simpa only [mul_one, Real.rpow_one] using inverse_quadratic_bound hP (zero_le_one : (0 : ℝ) ≤ 1)
    nlinarith only [mul_le_mul_of_nonneg_right hηx hx, mul_le_mul_of_nonneg_left hs hη.le]
  constructor
  · apply (div_le_iff₀ hPpos).mpr
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (mul_nonneg hα.le hPpos.le)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hPpos.le hx)]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (sq_nonneg (q : ℝ))) hPpos.le,
      mul_le_mul_of_nonneg_right hmargin (sq_nonneg P)]
  · have hsmall : 8 * η * (q : ℝ) ^ 2 ≤ α := by
      nlinarith only [hmargin, sq_le hα.le hα₁, mul_nonneg hη.le (sq_nonneg (q : ℝ))]
    have htail : 4 * (q : ℝ) ^ 2 ≤ α * P := calc
      _ ≤ (4 * (q : ℝ) ^ 2) * (2 * η * P) := le_mul_of_one_le_right (by positivity) hmin
      _ = (8 * η * (q : ℝ) ^ 2) * P := by ring
      _ ≤ α * P := mul_le_mul_of_nonneg_right hsmall hPpos.le
    have hchoose : (q.choose 2 : ℝ) ≤ (q : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow q 2
    have hq₂ : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hq)
    have hP₅ : P ≤ P ^ (5 : ℕ) := by
      simpa only [pow_one] using pow_le_pow_right₀ hP (by decide : 1 ≤ 5)
    calc
      _ ≤ 2 * (q : ℝ) ^ 2 / P + 2 / P :=
        add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hchoose (by norm_num)) hPpos.le)
          (div_le_div_of_nonneg_left (by norm_num) hPpos hP₅)
      _ = (2 * (q : ℝ) ^ 2 + 2) / P := (add_div _ _ _).symm
      _ ≤ 4 * (q : ℝ) ^ 2 / P := div_le_div_of_nonneg_right (by linarith only [hq₂]) hPpos.le
      _ ≤ α := (div_le_iff₀ hPpos).mpr htail

/-- The deterministic inverse-theorem parameter estimates with the constants of Erdős 138 H2. -/
private theorem inverse_scales (k : ℕ) (hk : 4 ≤ k) :
    let q : ℕ := 2 ^ (k - 1)
    let b : ℕ := 2 ^ (k + 7)
    let D : ℕ := 2 ^ (2 ^ (k + 8))
    let E : ℕ := 2 ^ (3 * b)
    let t := 3 * q * (8 + 3 * k) + 5
    let B₀ := D * t
    let τ : ℝ := (1 / (256 * (k : ℝ) ^ 2 * (2 : ℝ) ^ k)) ^ q
    let α : ℝ := ((2 : ℝ) ^ t)⁻¹
    let θ : ℝ := ((2 : ℝ) ^ B₀)⁻¹
    let η : ℝ := ((2 : ℝ) ^ E)⁻¹
    4 * α ≤ (τ / 2) ^ 3 ∧ 16 * B₀ ≤ E ∧ η ≤ θ / 16 ∧
      ∀ {N P m : ℝ}, 2 < N ^ η → 2 * N < P → P ≤ 4 * N → m ≤ P ^ (1 - θ) →
        m * (N ^ η + 1) ≤ η * N ∧ 4 * Real.sqrt (m * P * Real.log P) ≤ θ * P / 2 := by
  intro q b D E t B₀ τ α θ η
  have hE : 16 * B₀ ≤ E := inverse_exponent_bound k hk
  have ht : 1 ≤ t := by dsimp only [t]; omega
  have hB : 1 ≤ B₀ := ht.trans (Nat.le_mul_of_pos_left t (show 0 < D by dsimp [D]; positivity))
  obtain ⟨hηθ, hgap⟩ := inverse_dyadic_bounds hB hE
  refine ⟨inverse_alpha_bound k hk, hE, hηθ, ?_⟩
  intro N P m hlarge hlow hhigh hm
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hη : 0 < η := by dsimp only [η]; positivity
  have hθ₁ : θ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  exact inverse_real_comparison hθ hθ₁ hη hgap hlarge hlow hhigh hm

/-- The three errors in the whole-group centering argument satisfy its strict selection bound. -/
private theorem inverse_sampling_errors (k : ℕ) (hk : 4 ≤ k) {N P : ℕ} (hPN : 2 * N < P) :
    let q : ℕ := 2 ^ (k - 1)
    let b : ℕ := 2 ^ (k + 7)
    let E : ℕ := 2 ^ (3 * b)
    let t := 3 * q * (8 + 3 * k) + 5
    let α : ℝ := ((2 : ℝ) ^ t)⁻¹
    let η : ℝ := ((2 : ℝ) ^ E)⁻¹
    2 < (N : ℝ) ^ η →
      2 * (q : ℝ) * Real.sqrt ((P : ℝ) * Real.log P) / P +
        2 * (q.choose 2 : ℝ) / P + 2 / (P : ℝ) ^ 5 < 3 * α := by
  intro q b E t α η hlarge
  have hq : 1 ≤ q := Nat.one_le_two_pow
  have ht : 1 ≤ t := by dsimp only [t]; omega
  have hqt : q ≤ 2 ^ t := by
    have h : 3 * q ≤ (3 * q) * (8 + 3 * k) := Nat.le_mul_of_pos_right _ (by omega)
    exact (show q ≤ t by dsimp only [t]; omega).trans Nat.lt_two_pow_self.le
  let D : ℕ := 2 ^ (2 ^ (k + 8))
  have hE : 16 * (D * t) ≤ E := inverse_exponent_bound k hk
  have hDt : t ≤ D * t := Nat.le_mul_of_pos_left t (show 0 < D by dsimp [D]; positivity)
  have hEt : 4 * t + 4 ≤ E := by omega
  have hP₁ : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  have hNP : (N : ℝ) ≤ P := by exact_mod_cast (show N ≤ P by omega)
  have hη : 0 < η := by dsimp only [η]; positivity
  have hα : 0 < α := by dsimp only [α]; positivity
  have hbig := hlarge.trans_le (Real.rpow_le_rpow (Nat.cast_nonneg N) hNP hη.le)
  obtain ⟨hcenter, hrest⟩ := inverse_sampling_comparison hq hqt hEt hP₁ hbig
  linarith only [hcenter, hrest, hα]

/-- The set form of the high-order inverse partition theorem, specialized to the
parameters needed here. The cells are proper progressions of the integer representatives.
This uses the average cell length and a weakened discrepancy bound from Theorem 18.1. -/
def H1 : Prop :=
  ∀ (k P : ℕ) [NeZero P], 4 ≤ k → k ≤ P → P.Prime →
    let t := 3 * 2^(k-1) * (8+3*k) + 5
    let α : ℝ := ((2:ℝ)^t)⁻¹
    let θ : ℝ := ((2:ℝ)^((2^(2^(k+8)))*t))⁻¹
    let η : ℝ := ((2:ℝ)^(2^(3*2^(k+7))))⁻¹
    2 < (P:ℝ)^η → ∀ B : Finset (ZMod P),
    let β := (B.card:ℝ)/(P:ℝ)
    let g (z : ZMod P) : ℝ := (if z ∈ B then 1 else 0) - β
    α < (𝔼 x : ZMod P, 𝔼 h : Fin (k-1) → ZMod P,
      ∏ v : Fin (k-1) → Bool, g (x + ∑ i, if v i then h i else 0)) →
    ∃ (m : ℕ) (a d L : Fin m → ℕ),
      let Q (t : Fin m) := (range (L t)).image (fun j => a t+j*d t)
      0 < m ∧ (∀ t, a t < P ∧ 0 < d t ∧ d t ≤ P ∧ 0 < L t ∧ L t ≤ P) ∧
      (Set.univ : Set (Fin m)).PairwiseDisjoint Q ∧ univ.biUnion Q = range P ∧
      (m:ℝ) ≤ (P:ℝ)^(1-θ) ∧ θ*P ≤ ∑ t, |∑ x ∈ Q t, g (x : ZMod P)|

/-- Simultaneously retain cube nonuniformity and control rounding discrepancy on
all ordinary progression cells when independently rounding fractional Bernoulli means. -/
def H2 : Prop :=
  ∀ (s P : ℕ) [NeZero P] (p : ZMod P → unitInterval) (δ α : ℝ),
    0 ≤ δ → δ ≤ 1 → 0 ≤ α → (𝔼 z, (p z : ℝ)) = δ →
    let f (z : ZMod P) := (p z : ℝ) - δ
    let e := 2*Real.sqrt ((P:ℝ)*Real.log P)/(P:ℝ)
    α+(2:ℝ)^s*e+2*(((2^s).choose 2 : ℕ):ℝ)/(P:ℝ)+2/(P:ℝ)^5 <
      (𝔼 x : ZMod P, 𝔼 h : Fin s → ZMod P, ∏ v : Fin s → Bool,
        f (x + ∑ i, if v i then h i else 0)) →
    ∃ B : Finset (ZMod P),
      let β := (B.card:ℝ)/(P:ℝ)
      let g (z : ZMod P) : ℝ := (if z ∈ B then 1 else 0) - β
      α < (𝔼 x : ZMod P, 𝔼 h : Fin s → ZMod P, ∏ v : Fin s → Bool,
        g (x + ∑ i, if v i then h i else 0)) ∧
      ∀ a d L : ℕ, a < P → 0 < d → d ≤ P → 0 < L → L ≤ P →
        let Q := (range L).image (fun j => a+j*d)
        Q ⊆ range P → |∑ x ∈ Q, (g (x : ZMod P) - f (x : ZMod P))| ≤
          2*Real.sqrt ((L:ℝ)*Real.log P) + e*L

/-- A positive proportion of Fourier-biased derivative fibres lower-bounds the
full cube. The normalized coefficient uses the negative-sign DFT divided by `P`. -/
def H3 : Prop :=
  ∀ (n P : ℕ) [NeZero P] (f : ZMod P → ℝ) (σ : ℝ),
    let D (t : Fin n → ZMod P) (x : ZMod P) :=
      ∏ w : Fin n → Bool, f (x + ∑ i, if w i then t i else 0)
    σ * (Fintype.card (Fin n → ZMod P) : ℝ) ≤
      ((univ.filter (fun t : Fin n → ZMod P => ∃ ξ : ZMod P,
        σ ≤ ‖ZMod.dft (fun x => (D t x : ℂ)) ξ / (P : ℂ)‖^2)).card : ℝ) →
    σ^3 ≤ 𝔼 x : ZMod P, 𝔼 h : Fin (n+2) → ZMod P, ∏ v : Fin (n+2) → Bool,
      f (x + ∑ i, if v i then h i else 0)

theorem main : H1 → H2 → H3 → OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2.H3 := by
  intro hset hround hspectral k N P _ hk hN hp hPN hPN' A hA _ δ f D τ η hlarge hfreq
  classical
  let q : ℕ := 2^(k-1)
  let t : ℕ := 3*q*(8+3*k)+5
  let α : ℝ := ((2:ℝ)^t)⁻¹
  let θ : ℝ := ((2:ℝ)^((2^(2^(k+8)))*t))⁻¹
  have hkN : k < N := by
    have h (n : ℕ) : n < 2^n := Nat.lt_two_pow_self
    have ha := h (k+8)
    have hb := h (2^(k+8))
    have hc := h (2^(2^(k+8)))
    have hd := h (2^(2^(2^(k+8))))
    omega
  have hN₀ : 0 < N := by omega
  have hNP : N < P := by omega
  have hNPr : (N : ℝ) ≤ P := by exact_mod_cast hNP.le
  have hδ₀ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := by
    apply (div_le_one (by exact_mod_cast hN₀ : (0:ℝ)<N)).mpr
    exact_mod_cast (show A.card ≤ N by simpa using card_le_card hA)
  have hα : 0 < α := by dsimp only [α]; positivity
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hη : 0 < η := by dsimp only [η]; positivity
  have hPbig := hlarge.trans_le (Real.rpow_le_rpow (Nat.cast_nonneg N) hNPr hη.le)
  obtain ⟨hατ, _, hηθ, hscales⟩ := inverse_scales k hk
  change 4*α ≤ (τ/2)^3 at hατ
  change η ≤ θ/16 at hηθ
  have hraw : (τ/2)^3 ≤ 𝔼 x : ZMod P, 𝔼 h : Fin (k-1) → ZMod P,
      ∏ v : Fin (k-1) → Bool, f (x + ∑ i, if v i then h i else 0) := by
    rw [show k-1 = k-3+2 by omega]
    exact hspectral (k-3) P f (τ/2) hfreq
  obtain ⟨p,hpf,hmean⟩ := padding_exists hN₀ hNP A hA
  change ∀ z, (p z : ℝ)-δ = f z at hpf
  have herr₀ := inverse_sampling_errors k hk hPN hlarge
  change 2*(q:ℝ)*Real.sqrt ((P:ℝ)*Real.log P)/P +
    2*(q.choose 2:ℝ)/P+2/(P:ℝ)^5 < 3*α at herr₀
  have hcenter : (2:ℝ)^(k-1)*(2*Real.sqrt ((P:ℝ)*Real.log P)/(P:ℝ)) =
      2*(q:ℝ)*Real.sqrt ((P:ℝ)*Real.log P)/P := by
    simp only [q,Nat.cast_pow,Nat.cast_ofNat]
    ring
  obtain ⟨B,hB,hcell⟩ := hround (k-1) P p δ α hδ₀ hδ₁ hα.le hmean (by
    simp only [hpf, hcenter]
    linarith only [herr₀,hατ,hraw])
  let β : ℝ := (B.card:ℝ)/P
  let g (z : ZMod P) : ℝ := (if z ∈ B then 1 else 0)-β
  obtain ⟨m,a,d,L,hm,hranges,hdis,hcover,hnum,hdev⟩ :=
    hset k P hk (by omega) hp hPbig B hB
  let Q (i : Fin m) := (range (L i)).image (fun j => a i+j*d i)
  have hQ (i) : Q i ⊆ range P := fun _ hx => hcover ▸ mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
  have hd (i) := (hranges i).2.1
  have hcard (i) : (Q i).card = L i := by
    have hinj : Function.Injective (fun j : ℕ => a i+j*d i) :=
      fun _ _ e => Nat.eq_of_mul_eq_mul_right (hd i) (Nat.add_left_cancel e)
    exact (card_image_of_injective _ hinj).trans (card_range _)
  have hper (i) := hcell (a i) (d i) (L i) (hranges i).1 (hd i)
    (hranges i).2.2.1 (hranges i).2.2.2.1 (hranges i).2.2.2.2 (hQ i)
  have hgains : 4*η*(N:ℝ) ≤ θ*(P:ℝ)/2 := by
    have hleft := mul_le_mul_of_nonneg_right hηθ (Nat.cast_nonneg N)
    have hright := mul_le_mul_of_nonneg_left hNPr hθ.le
    linarith only [hleft,hright,mul_nonneg hθ.le (Nat.cast_nonneg P)]
  obtain ⟨hcount,hbudget⟩ := hscales hlarge (by exact_mod_cast hPN) (by exact_mod_cast hPN') hnum
  apply extract_restricted_partition (Nat.zero_lt_of_lt hNP) hNP hm A
    (fun x => f (x : ZMod P)) (fun x => g (x : ZMod P)) a d L Q (fun _ => rfl)
    hd hdis hcover (fun i => padding_cell_sum A hA (Q i) (hQ i) δ) hdev _ hbudget hgains hcount
  intro i
  rw [hcard i]
  simpa only [g,β,hpf] using hper i

end OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R1
