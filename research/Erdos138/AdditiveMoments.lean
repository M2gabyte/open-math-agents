import Mathlib

/-! Fourier moments count high-order additive relations. The order-eight estimate
is the interpolation step in Gowers (2001), Lemmas 9.1 and 9.2. -/

open Finset
open scoped BigOperators Classical ComplexConjugate

namespace Erdos138AdditiveMoments

variable {G : Type*} [AddCommGroup G]

noncomputable def coeff (A : Finset G) (χ : AddChar G ℂ) : ℂ := ∑ a : A, χ a

noncomputable def relationCount [DecidableEq G] (k : ℕ) (A : Finset G) : ℕ :=
  (univ.filter (fun q : (Fin k → A) × (Fin k → A) =>
    (∑ j, (q.1 j : G)) = ∑ j, (q.2 j : G))).card

private theorem char_sum {ι : Type*} (s : Finset ι) (χ : AddChar G ℂ) (u : ι → G) :
    χ (∑ i ∈ s, u i) = ∏ i ∈ s, χ (u i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert i t hi ih => simp only [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]

private theorem coeff_pow (k : ℕ) (A : Finset G) (χ : AddChar G ℂ) :
    coeff A χ ^ k = ∑ v : Fin k → A, χ (∑ i, (v i:G)) := by
  calc
    _ = ∏ _ : Fin k, ∑ a : A, χ (a:G) := by simp [coeff]
    _ = _ := by rw [Fintype.prod_sum]; simp only [char_sum]

theorem relationCount_eq_sum [DecidableEq G] (k : ℕ) (A : Finset G) :
    (relationCount k A : ℝ) = ∑ v : Fin k → A, ∑ w : Fin k → A,
      if (∑ i, (v i:G)) = ∑ i, (w i:G) then 1 else 0 := by
  unfold relationCount
  rw [← Fintype.sum_prod_type']
  exact (sum_boole _ _).symm

/-- The 2k-th spectral moment of an indicator counts the pairs of k-tuples with equal sum. -/
theorem relationCount_eq_moment [Fintype G] [DecidableEq G] (k : ℕ) (A : Finset G) :
    (relationCount k A : ℝ) = 𝔼 χ : AddChar G ℂ, ‖coeff A χ‖^(2*k) := by
  apply Complex.ofReal_injective
  rw [relationCount_eq_sum,Complex.ofReal_expect]
  symm
  calc
    _ = 𝔼 χ : AddChar G ℂ, (coeff A χ)^k * conj ((coeff A χ)^k) := by
      apply expect_congr rfl
      intro χ _
      rw [mul_comm 2 k,pow_mul, ← norm_pow, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_conj_mul_self, mul_comm]
    _ = 𝔼 χ : AddChar G ℂ, ∑ v : Fin k → A, ∑ w : Fin k → A,
        χ ((∑ i, (v i:G)) - ∑ i, (w i:G)) := by
      apply expect_congr rfl
      intro χ _
      rw [coeff_pow,map_sum,sum_mul_sum]
      simp only [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
    _ = ∑ v : Fin k → A, ∑ w : Fin k → A, 𝔼 χ : AddChar G ℂ,
        χ ((∑ i, (v i:G)) - ∑ i, (w i:G)) := by
      rw [expect_sum_comm]
      exact sum_congr rfl fun v _ => expect_sum_comm _ _ _
    _ = _ := by simp only [AddChar.expect_apply_eq_ite,sub_eq_zero,Complex.ofReal_sum,
        apply_ite, Complex.ofReal_one,Complex.ofReal_zero]

theorem relationCount_one [DecidableEq G] (A : Finset G) : relationCount 1 A = A.card := by
  apply Nat.cast_injective (R := ℝ)
  rw [relationCount_eq_sum]
  have he (v w : Fin 1 → A) :
      ((∑ i, (v i:G)) = ∑ i, (w i:G)) ↔ v=w := by
    simp only [Fin.sum_univ_one]
    constructor
    · intro h
      funext j
      rw [Subsingleton.elim j 0]
      exact Subtype.ext h
    · rintro rfl; rfl
  simp only [he,sum_ite_eq, mem_univ, if_true, sum_const,card_univ,nsmul_eq_mul,mul_one,
    Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,pow_one]

/-- Hölder interpolation between the second, fourth and sixteenth moments.
Normalizing by the second moment makes this Jensen's inequality with exponent seven. -/
theorem fourth_seventh_le {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ)
    (hpos : 0 < 𝔼 i, a i^2) :
    (𝔼 i, a i^4)^7 ≤ (𝔼 i, a i^2)^6 * (𝔼 i, a i^16) := by
  let S := ∑ i, a i^2
  have hN : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hS : 0<S := by
    rw [Fintype.expect_eq_sum_div_card] at hpos
    simpa only [zero_mul] using (lt_div_iff₀ hN).mp hpos
  let w (i : ι) := a i^2/S
  have hsum : ∑ i, w i = 1 := by simp only [w,← sum_div,S,div_self hS.ne']
  have hj := Real.pow_arith_mean_le_arith_mean_pow univ w (fun i => a i^2)
    (fun i _ => div_nonneg (sq_nonneg _) hS.le) hsum (fun _ _ => sq_nonneg _) 7
  have h4 (i) : w i*a i^2 = a i^4/S := by dsimp only [w]; ring
  have h16 (i) : w i*(a i^2)^7 = a i^16/S := by dsimp only [w]; ring
  simp only [h4,h16,← sum_div,div_pow] at hj
  have hraw : (∑ i, a i^4)^7 ≤ S^6*(∑ i, a i^16) := by
    apply (mul_le_mul_iff_of_pos_right hS).mp
    convert (div_le_div_iff₀ (pow_pos hS 7) hS).mp hj using 1
    ring
  simp only [Fintype.expect_eq_sum_div_card,div_pow, div_mul_div_comm]
  rw [show (Fintype.card ι:ℝ)^6*(Fintype.card ι:ℝ)=(Fintype.card ι:ℝ)^7 by ring]
  exact div_le_div_of_nonneg_right hraw (pow_nonneg hN.le _)

theorem four_to_sixteen [Fintype G] [DecidableEq G] (A : Finset G) (hA : A.Nonempty) :
    (relationCount 2 A : ℝ)^7 ≤ (A.card:ℝ)^6 * (relationCount 8 A : ℝ) := by
  have htwo := relationCount_eq_moment 1 A
  rw [relationCount_one] at htwo
  change (A.card : ℝ) = 𝔼 χ : AddChar G ℂ, ‖coeff A χ‖^2 at htwo
  rw [relationCount_eq_moment, relationCount_eq_moment, htwo]
  exact fourth_seventh_le (fun χ : AddChar G ℂ => ‖coeff A χ‖)
    (htwo ▸ (by exact_mod_cast card_pos.mpr hA : 0 < (A.card:ℝ)))

theorem relationCount_two [DecidableEq G] (A : Finset G) : relationCount 2 A = A.addEnergy A := by
  rw [relationCount,addEnergy_eq_card_filter]
  let pair (v : Fin 2 → A) : G × G := (v 0,v 1)
  have hi : Function.Injective pair := by
    intro v w e
    funext i
    apply Subtype.ext
    fin_cases i
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  apply card_bij (fun q _ => (pair q.1,pair q.2))
  · intro q hq
    apply mem_filter.mpr
    constructor
    · exact mem_product.mpr ⟨mem_product.mpr ⟨(q.1 0).property,(q.1 1).property⟩,
        mem_product.mpr ⟨(q.2 0).property,(q.2 1).property⟩⟩
    · simpa only [Fin.sum_univ_two] using (mem_filter.mp hq).2
  · exact fun _ _ _ _ e => Prod.ext (hi (congrArg Prod.fst e)) (hi (congrArg Prod.snd e))
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ h
    obtain ⟨hmem,he⟩ := mem_filter.mp h
    obtain ⟨hab,hcd⟩ := mem_product.mp hmem
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,hd⟩ := mem_product.mp hcd
    refine ⟨(![(⟨a,ha⟩:A),⟨b,hb⟩], ![(⟨c,hc⟩:A),⟨d,hd⟩]),mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    simpa only [Fin.sum_univ_two,Matrix.cons_val_zero, Matrix.cons_val_one,Matrix.head_cons] using he

/-- High energy of an N-point graph implies many ordered sixteen-tuples with
equal eight-term sums. On a graph both the arguments and their selected
frequencies obey the equality. This is Gowers Lemma 9.2. -/
theorem gowers_9_2 [Fintype G] [DecidableEq G] {N : ℕ} (hN : 0<N) (A : Finset G)
    (hne : A.Nonempty) (hsize : A.card≤N) {γ : ℝ} (hγ : 0≤γ)
    (henergy : γ*(N:ℝ)^3 ≤ (A.addEnergy A:ℝ)) :
    γ^7*(N:ℝ)^15 ≤ (relationCount 8 A:ℝ) := by
  have h := four_to_sixteen A hne
  rw [relationCount_two] at h
  apply (mul_le_mul_iff_of_pos_right (pow_pos (by exact_mod_cast hN : (0:ℝ)<N) 6)).mp
  calc
    _ = (γ*(N:ℝ)^3)^7 := by ring
    _ ≤ (A.addEnergy A:ℝ)^7 := pow_le_pow_left₀ (by positivity) henergy 7
    _ ≤ _ := h
    _ ≤ (N:ℝ)^6*(relationCount 8 A:ℝ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hsize) 6) (by positivity)
    _ = _ := mul_comm _ _

end Erdos138AdditiveMoments
