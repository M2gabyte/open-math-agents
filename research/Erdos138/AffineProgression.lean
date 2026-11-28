import Erdos138.BohrFreiman
import Erdos138.BohrStep
import Erdos138.StepPartition
import Erdos138.MultilinearBox

/-! An ordinary progression carrying a single affine model of a dense
order-eight Freiman homomorphism. The width exponent, bias and nonwrapping
constraints are simultaneous. -/

open Finset Erdos138Bohr Erdos138BohrStep E138.BohrFreiman Erdos138MultilinearBox
open scoped BigOperators Classical

namespace Erdos138AffineProgression

theorem dense_affine_progression {P : ℕ} [Fact P.Prime] (A : Finset (ZMod P))
    (φ : ZMod P → ZMod P) (hf : IsAddFreimanHom 8 (A:Set _) Set.univ φ)
    {β s : ℝ} (hβ : 0<β) (hβ1 : β≤1) (hA : β*(P:ℝ) ≤ (A.card:ℝ))
    (hcap : s ≤ β^4/33554432) (hwide : 2 ≤ (P:ℝ)^s) :
    ∃ (a d l : ℕ) (c b : ZMod P),
      0<d ∧ 0<l ∧ (P:ℝ)^s ≤ l ∧ (∀ j<l, a+j*d<P) ∧
      let Q := (range l).image (fun j => a+j*d)
      β*(l:ℝ) ≤ ((A.image ZMod.val ∩ Q).card:ℝ) ∧
      ∀ x ∈ A.image ZMod.val ∩ Q, φ (x:ZMod P)=c*(x:ZMod P)+b := by
  classical
  let M := ⌈(P:ℝ)^s⌉₊
  have hP0 : 0<(P:ℝ) := by exact_mod_cast (Fact.out : P.Prime).pos
  have hP1 : 1<(P:ℝ) := by exact_mod_cast (Fact.out : P.Prime).one_lt
  have hAne := card_pos.mp (Nat.cast_pos.mp ((mul_pos hβ hP0).trans_le hA))
  have hM : 0 < M := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hP0 _)
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hMwide : (M:ℝ) ≤ 2*(P:ℝ)^s := (Nat.ceil_lt_add_one (Real.rpow_nonneg hP0.le _)).le.trans (by linarith)
  have hβdens : β ≤ density A := (le_div_iff₀ hP0).mpr hA
  let K := insert (1:ZMod P) (largeSpectrum A)
  have hK : (K.card:ℝ) ≤ 8192*1/β^2 := by
    have hcard : (K.card:ℝ) ≤ ((largeSpectrum A).card:ℝ)+1 := by exact_mod_cast card_insert_le _ _
    have hr : 16 / density A^2 ≤ 16/β^2 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos hβ 2) (pow_le_pow_left₀ hβ.le hβdens 2)
    have haux : (1:ℝ) ≤ 1/β^2 := (one_le_div (pow_pos hβ 2)).mpr (pow_le_one₀ hβ.le hβ1)
    calc
      _ ≤ 16/β^2+1 := hcard.trans (add_le_add_left ((card_largeSpectrum A hAne).trans hr) _)
      _ ≤ 16/β^2+1/β^2 := add_le_add_right haux _
      _ = 17/β^2 := by ring
      _ ≤ 8192*1/β^2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg β)
  have hbudget := rank_budget hβ hβ1 1 K.card (by decide) (by simpa using hK) (by simpa using hcap)
  obtain ⟨t,ht,_,htK,htsize⟩ := exists_step K (mem_insert_self _ _) hP1 hβ hβ1 M hM hwide hMwide hbudget
  have hlen : t*M^2 ≤ P := by
    have hden : 0 < 32768*(M:ℝ)^2 := by positivity
    have hmul : (t:ℝ)*(32768*(M:ℝ)^2) ≤ β*P := (le_div_iff₀ hden).mp (by
      calc
        _ ≤ β/(32768*(M:ℝ)^2)*P := htsize
        _ = _ := by ring)
    have hprod : 0 ≤ (t:ℝ)*(M:ℝ)^2 := by positivity
    have hupper := mul_le_of_le_one_left hP0.le hβ1
    have hh : (t:ℝ)*(M:ℝ)^2 ≤ P := by nlinarith
    exact_mod_cast hh
  have hden : 32*Real.pi*(M:ℝ) ≤ 32768*(M:ℝ)^2 := by
    have hp := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (show 0 ≤ 32*(M:ℝ) by positivity)
    have hm := mul_nonneg (show 0 ≤ (M:ℝ)-1 by linarith) (Nat.cast_nonneg M : 0 ≤ (M:ℝ))
    nlinarith
  have hscale : β/(32768*(M:ℝ)^2) ≤ density A/(32*Real.pi*M) :=
    (div_le_div_of_nonneg_left hβ.le (by positivity) hden).trans
      (div_le_div_of_nonneg_right hβdens (by positivity))
  have htS : (t:ZMod P)∈bohr (largeSpectrum A) (density A/(32*Real.pi*M)) :=
    mem_bohr.mpr fun r hr => (mem_bohr.mp htK r (mem_insert_of_mem hr)).trans
      (mul_le_mul_of_nonneg_right hscale hP0.le)
  obtain ⟨c,hc⟩ := affine_on_progression A φ hAne hf hM htS
  obtain ⟨π,hπ⟩ := E138.step_partition ht hM hlen
  let T := A.image ZMod.val
  have hsub : T ⊆ range P := by
    rintro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr y.val_lt
  have hTc : T.card=A.card := card_image_of_injective _ (ZMod.val_injective P)
  have hTd : β*((range P).card:ℝ) ≤ (T.card:ℝ) := by simpa only [card_range,hTc] using hA
  obtain ⟨S,hS,hdens⟩ := dense_part_of_subset (nonempty_range_iff.mpr (Fact.out : P.Prime).ne_zero) π T hsub β hTd
  obtain ⟨hrows,a,heq,hinside⟩ := hπ S hS
  have hmS : M ≤ S.card := by rcases hrows with h|h <;> omega
  obtain ⟨b,hb⟩ := hc (a:ZMod P)
  refine ⟨a,t,S.card,c,b,ht,hM.trans_le hmS,(Nat.le_ceil _).trans (by exact_mod_cast hmS),hinside,?_⟩
  dsimp only
  rw [← heq]
  refine ⟨hdens,?_⟩
  intro x hx
  obtain ⟨hxt,hxs⟩ := mem_inter.mp hx
  obtain ⟨y,hy,hee⟩ := mem_image.mp hxt
  have hxA : (x:ZMod P)∈A := by rw [← hee,ZMod.natCast_zmod_val]; exact hy
  rw [heq] at hxs
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hxs
  have hj' := mem_range.mp hj
  have hjM : j≤M := by rcases hrows with h|h <;> omega
  simpa only [Nat.cast_add,Nat.cast_mul] using hb j hjM (by simpa only [Nat.cast_add,Nat.cast_mul] using hxA)

end Erdos138AffineProgression
