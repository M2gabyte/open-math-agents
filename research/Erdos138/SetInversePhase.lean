import Mathlib
import Erdos138.SetInverseAssembly

namespace E138

open Finset
open scoped BigOperators Classical

local notation "OrdAP" => (fun S : Finset ℕ =>
  ∃ a d l : ℕ, 0 < d ∧ S = image (fun j => a + j*d) (range l))

private theorem setInverse_phase_displacement {N : ℕ} [NeZero N] (b : ZMod N) (t : ℤ) :
    ‖ZMod.stdAddChar (b + (t : ZMod N)) - ZMod.stdAddChar b‖ ≤
      2*Real.pi*(|(t:ℝ)|/(N:ℝ)) := by
  rw [AddChar.map_add_eq_mul, ← mul_sub_one, norm_mul, AddChar.norm_apply, one_mul,
    ZMod.stdAddChar_coe]
  have hangle : 2*(Real.pi : ℂ)*Complex.I*t/N = Complex.I*((2*Real.pi*((t:ℝ)/N) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hangle]
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos, abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*((t:ℝ)/N)))

private theorem setInverse_phase_cell (V : Finset ℕ) (f ω : ℕ → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1) {e : ℝ}
    (hosc : ∀ x ∈ V, ‖ω x-z‖ ≤ e) :
    ‖∑ x ∈ V, f x * ω x‖ ≤ ‖∑ x ∈ V, f x‖ + e*V.card := by
  have hsum : (∑ x ∈ V, f x * ω x) =
      (∑ x ∈ V, f x)*z + ∑ x ∈ V, f x * (ω x-z) := by
    rw [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [hsum]
  apply (norm_add_le ..).trans
  apply add_le_add
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hz
  · calc
      _ ≤ ∑ x ∈ V, ‖f x*(ω x-z)‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ V, e := sum_le_sum fun x hx => by
        rw [norm_mul]
        simpa using mul_le_mul (hf x) (hosc x hx) (norm_nonneg _) zero_le_one
      _ = _ := by simp [mul_comm]

/-- Discrepancy-per-length aggregation for complex functions. The geometric
input is the diameter assertion of Corollary 5.6 on one long ordinary AP,
in signed representatives. Short APs are split into singletons. -/
theorem setInverse_flatten_phase {N : ℕ} [NeZero N] (P : Finpartition (range N))
    (hP : ∀ U ∈ P.parts, OrdAP U) (f : ℕ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (ψ : ℕ → ZMod N)
    {T K X Z e : ℝ} (hK : 1 ≤ K) (hX : 1 ≤ X) (hZ : 1 ≤ Z) (he : 0 ≤ e)
    (hTX : T ≤ X) (hZX : Z ≤ X^(1/K)) (hπ : 2*Real.pi ≤ e*X^(1/K))
    (h56 : ∀ U : Finset ℕ, U ⊆ range N → OrdAP U → T < U.card →
      ∀ m : ℕ, m ≤ U.card → (U.card : ℝ)^(1-1/K) ≤ m →
      ∃ R : Finpartition U, R.parts.card ≤ m ∧ (∀ V ∈ R.parts, OrdAP V) ∧
        ∀ V ∈ R.parts, ∃ b : ZMod N, ∀ x ∈ V, ∃ t : ℤ,
          ψ x = b+(t : ZMod N) ∧ |(t:ℝ)| ≤ (N:ℝ)/(U.card : ℝ)^(1/K)) :
    ∃ H : Finpartition (range N), (∀ V ∈ H.parts, OrdAP V) ∧
      (H.parts.card : ℝ) ≤ (P.parts.card : ℝ)*X + 2*N/Z ∧
      (∑ U ∈ P.parts, ‖∑ x ∈ U, f x*ZMod.stdAddChar (ψ x)‖) ≤
        (∑ V ∈ H.parts, ‖∑ x ∈ V, f x‖) + e*N := by
  let ω (x : ℕ) := ZMod.stdAddChar (ψ x)
  have hN0 : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hZ0 : 0 < Z := zero_lt_one.trans_le hZ
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have each (U : Finset ℕ) (hU : U ∈ P.parts) : ∃ R : Finpartition U,
      (∀ V ∈ R.parts, OrdAP V) ∧ (R.parts.card : ℝ) ≤ X+2*U.card/Z ∧
      ∀ V ∈ R.parts, ∃ z : ℂ, ‖z‖ ≤ 1 ∧ ∀ x ∈ V, ‖ω x-z‖ ≤ e := by
    by_cases hshort : (U.card : ℝ) ≤ X
    · refine ⟨⊥, ?_, ?_, ?_⟩
      · intro V hV
        obtain ⟨x,_,rfl⟩ := Finpartition.mem_bot_iff.mp hV
        exact ⟨x,1,1,by decide,by simp⟩
      · rw [Finpartition.card_bot]
        linarith only [hshort, show 0 ≤ 2*(U.card:ℝ)/Z by positivity]
      · intro V hV
        obtain ⟨x,_,rfl⟩ := Finpartition.mem_bot_iff.mp hV
        refine ⟨ω x,by simp [ω],?_⟩
        simpa using he
    · have hr : X < (U.card:ℝ) := lt_of_not_ge hshort
      have hr1 : 1 ≤ (U.card:ℝ) := hX.trans hr.le
      have hr0 : 0 < (U.card:ℝ) := zero_lt_one.trans_le hr1
      have hp : X^(1/K) ≤ (U.card:ℝ)^(1/K) := Real.rpow_le_rpow (by linarith) hr.le (by positivity)
      have hrp := Real.rpow_pos_of_pos hr0 (1/K)
      have hsave := hZX.trans hp
      have hd : 1 ≤ (U.card:ℝ)/Z := by
        apply (one_le_div hZ0).mpr
        exact hsave.trans ((Real.rpow_le_rpow_of_exponent_le hr1
          ((div_le_one hK0).mpr hK)).trans_eq (Real.rpow_one _))
      let m := ⌈(U.card:ℝ)/Z⌉₊
      have hm : m ≤ U.card := Nat.ceil_le.mpr (div_le_self hr0.le hZ)
      have hpow : (U.card:ℝ)^(1-1/K) ≤ (m:ℝ) := by
        rw [Real.rpow_sub hr0, Real.rpow_one]
        exact (div_le_div_of_nonneg_left hr0.le hZ0 hsave).trans (Nat.le_ceil _)
      obtain ⟨R,hc,hR,hdiam⟩ := h56 U (P.subset hU) (hP U hU) (hTX.trans_lt hr) m hm hpow
      refine ⟨R,hR,?_,?_⟩
      · have hceil : (m:ℝ) < (U.card:ℝ)/Z+1 := Nat.ceil_lt_add_one (by positivity)
        rw [mul_div_assoc]
        linarith only [(by exact_mod_cast hc : ((R.parts.card):ℝ) ≤ m),hceil,hd,hX]
      · intro V hV
        obtain ⟨b,hb⟩ := hdiam V hV
        refine ⟨ZMod.stdAddChar b,by simp,?_⟩
        intro x hx
        obtain ⟨t,ht,hs⟩ := hb x hx
        dsimp only [ω]; rw [ht]
        calc
          _ ≤ 2*Real.pi*(|(t:ℝ)|/N) := setInverse_phase_displacement b t
          _ ≤ 2*Real.pi*((N/(U.card:ℝ)^(1/K))/N) := by gcongr
          _ = 2*Real.pi/(U.card:ℝ)^(1/K) := by field_simp
          _ ≤ e := (div_le_iff₀ hrp).mpr (hπ.trans (mul_le_mul_of_nonneg_left hp he))
  choose R hR hc hz using each
  have hlen : (∑ U ∈ P.parts, (U.card:ℝ)) = N := by exact_mod_cast P.sum_card_parts.trans (card_range N)
  refine ⟨P.bind R, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨U,hU,hm⟩ := Finpartition.mem_bind.mp hV
    exact hR U hU V hm
  · rw [Finpartition.card_bind, Nat.cast_sum]
    calc
      _ ≤ ∑ U ∈ P.parts.attach, (X+2*(U.val.card:ℝ)/Z) := sum_le_sum fun U _ => hc U.val U.property
      _ = _ := by
        rw [sum_attach P.parts (fun U => X+2*(U.card:ℝ)/Z), sum_add_distrib, ← sum_div, ← mul_sum, hlen]
        simp
  · have hterm (U : Finset ℕ) (hU : U ∈ P.parts) :
        ‖∑ x ∈ U, f x*ω x‖ ≤ (∑ V ∈ (R U hU).parts, ‖∑ x ∈ V, f x‖) + e*U.card := by
      apply (setInverse_norm_refine (R U hU) (fun x => f x*ω x)).trans
      calc
        _ ≤ ∑ V ∈ (R U hU).parts, (‖∑ x ∈ V, f x‖ + e*V.card) := by
          apply sum_le_sum
          intro V hV
          obtain ⟨z,hz,hosc⟩ := hz U hU V hV
          exact setInverse_phase_cell V f ω hf hz hosc
        _ = _ := by
          rw [sum_add_distrib, ← mul_sum]
          congr 2
          exact_mod_cast (R U hU).sum_card_parts
    rw [setInverse_sum_bind, ← hlen, mul_sum, ← sum_attach P.parts (fun U => e*U.card),
      ← sum_add_distrib, ← sum_attach P.parts (fun U => ‖∑ x ∈ U, f x*ZMod.stdAddChar (ψ x)‖)]
    exact sum_le_sum fun U _ => hterm U.val U.property

end E138
