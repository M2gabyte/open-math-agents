import Mathlib

/-! Gowers's Bohr-neighbourhood volume estimate (Lemma 7.7). Equal buckets
give an explicit small lift of the difference in every selected frequency. -/

open Finset
open scoped BigOperators Classical

namespace Erdos138Bohr

variable {P : ℕ} [NeZero P]

noncomputable def bohr (K : Finset (ZMod P)) (δ : ℝ) : Finset (ZMod P) :=
  univ.filter fun d => ∀ r ∈ K, |((r*d).valMinAbs:ℝ)| ≤ δ*(P:ℝ)

@[simp] theorem mem_bohr {K : Finset (ZMod P)} {δ : ℝ} {d : ZMod P} :
    d ∈ bohr K δ ↔ ∀ r ∈ K, |((r*d).valMinAbs:ℝ)| ≤ δ*P := by
  simp [bohr]

theorem lift_bound (z : ZMod P) (t : ℤ) (h : (t:ZMod P)=z) :
    |(z.valMinAbs:ℝ)| ≤ |(t:ℝ)| := by
  have H := ZMod.natAbs_min_of_le_div_two P z.valMinAbs t (z.coe_valMinAbs.trans h.symm) z.natAbs_valMinAbs_le
  have HH : |z.valMinAbs| ≤ |t| := by
    rw [Int.abs_eq_natAbs,Int.abs_eq_natAbs]
    exact_mod_cast H
  exact_mod_cast HH

private def bucket (m : ℕ) (hm : 0 < m) (x : ZMod P) : Fin m :=
  ⟨x.val*m/P, (Nat.div_lt_iff_lt_mul (NeZero.pos P)).mpr (by
    simpa only [mul_comm m P] using Nat.mul_lt_mul_of_pos_right x.val_lt hm)⟩

private theorem same_bucket {m : ℕ} (hm : 0 < m) {x y : ZMod P}
    (hx : bucket m hm x = bucket m hm y) :
    |((x-y).valMinAbs:ℝ)| ≤ (m:ℝ)⁻¹*(P:ℝ) := by
  have he : x.val*m/P = y.val*m/P := congrArg Fin.val hx
  let q := x.val*m/P
  have h1 : q*P ≤ x.val*m := Nat.div_mul_le_self _ _
  have h2 : x.val*m < q*P+P := Nat.lt_div_mul_add (NeZero.pos P)
  have h3 : q*P ≤ y.val*m := by change x.val*m/P*P ≤ _; rw [he]; exact Nat.div_mul_le_self _ _
  have h4 : y.val*m < q*P+P := by change _ < x.val*m/P*P+P; rw [he]; exact Nat.lt_div_mul_add (NeZero.pos P)
  have h1' : (q:ℝ)*P ≤ (x.val:ℝ)*m := by exact_mod_cast h1
  have h2' : (x.val:ℝ)*m < (q:ℝ)*P+P := by exact_mod_cast h2
  have h3' : (q:ℝ)*P ≤ (y.val:ℝ)*m := by exact_mod_cast h3
  have h4' : (y.val:ℝ)*m < (q:ℝ)*P+P := by exact_mod_cast h4
  have hmul : |(x.val:ℝ)-(y.val:ℝ)| * (m:ℝ) ≤ P := by
    rw [← abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ (m:ℝ)),← abs_mul,sub_mul,abs_le]
    constructor <;> linarith
  have hlift := lift_bound (x-y) ((x.val:ℤ)-y.val) (by push_cast; simp)
  push_cast at hlift
  rw [mul_comm,← div_eq_mul_inv]
  exact hlift.trans ((le_div_iff₀ (by exact_mod_cast hm)).mpr hmul)

theorem grid_volume (K : Finset (ZMod P)) (m : ℕ) (hm : 0 < m) :
    (P:ℝ)/(m:ℝ)^K.card ≤ ((bohr K (m:ℝ)⁻¹).card:ℝ) := by
  classical
  let F (x : ZMod P) (r : K) := bucket m hm (r.val*x)
  let : Nonempty (K → Fin m) := ⟨fun _ => ⟨0,hm⟩⟩
  have hcast : (0:ℝ) < m := by exact_mod_cast hm
  have hP : (0:ℝ)<P := by exact_mod_cast NeZero.pos P
  have hbudget : Fintype.card (K → Fin m) • ((P:ℝ)/(m:ℝ)^K.card) ≤
      (Fintype.card (ZMod P):ℝ) := by
    simp only [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,ZMod.card,nsmul_eq_mul,Nat.cast_pow]
    exact le_of_eq (by field_simp)
  obtain ⟨bucketValue,hcount⟩ := Fintype.exists_le_card_fiber_of_nsmul_le_card F hbudget
  let C := univ.filter (fun x : ZMod P => F x=bucketValue)
  have hC : 0<(C.card:ℝ) := (div_pos hP (pow_pos hcast _)).trans_le hcount
  obtain ⟨x₀,h₀⟩ := card_pos.mp (Nat.cast_pos.mp hC)
  have hcard : C.card ≤ (bohr K (m:ℝ)⁻¹).card := by
    apply card_le_card_of_injOn (fun x => x-x₀)
    · intro x hx
      apply mem_bohr.mpr
      intro r hr
      have hfx := (mem_filter.mp hx).2
      have hf₀ := (mem_filter.mp h₀).2
      have eq := congrFun (hfx.trans hf₀.symm) (⟨r,hr⟩:K)
      rw [mul_sub]
      exact same_bucket hm eq
    · exact fun _ _ _ _ he => sub_left_inj.mp he
  exact hcount.trans (by exact_mod_cast hcard)

theorem mono (K : Finset (ZMod P)) {δ ε : ℝ} (h : δ≤ε) : bohr K δ ⊆ bohr K ε := by
  intro x hx
  exact mem_bohr.mpr fun r hr => (mem_bohr.mp hx r hr).trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

/-- Explicit cardinality for all meaningful scales, including the empty
frequency set and composite cyclic moduli. -/
theorem gowers_7_7 (K : Finset (ZMod P)) {δ : ℝ} (hδ : 0<δ) (hδ1 : δ≤1) :
    (δ/2)^K.card*(P:ℝ) ≤ ((bohr K δ).card:ℝ) := by
  let m := ⌈δ⁻¹⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (inv_pos.mpr hδ)
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hlow : δ⁻¹ ≤ (m:ℝ) := Nat.le_ceil _
  have hu : (m:ℝ) ≤ δ⁻¹+1 := (Nat.ceil_lt_add_one (inv_nonneg.mpr hδ.le)).le
  have hlδ : (m:ℝ)⁻¹ ≤ δ := by
    calc
      _ ≤ (δ⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hδ) hlow
      _ = _ := inv_inv _
  have hh : δ/2*(m:ℝ) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hu hδ.le
    rw [mul_add,mul_inv_cancel₀ hδ.ne',mul_one] at h
    linarith
  have hh' : (δ/2)^K.card*(m:ℝ)^K.card ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) hh
  calc
    _ ≤ (P:ℝ)/(m:ℝ)^K.card := by
      apply (le_div_iff₀ (pow_pos hmR _)).mpr
      calc
        _ = ((δ/2)^K.card*(m:ℝ)^K.card)*(P:ℝ) := by ring
        _ ≤ 1*(P:ℝ) := mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg _)
        _ = _ := one_mul _
    _ ≤ _ := (grid_volume K m hm).trans (by exact_mod_cast card_le_card (mono K hlδ))

theorem exists_nonzero (K : Finset (ZMod P)) {δ : ℝ} (hδ : 0<δ) (hδ1 : δ≤1)
    (hsize : 1 < (δ/2)^K.card*(P:ℝ)) : ∃ d ∈ bohr K δ, d≠0 := by
  by_contra! h
  have hsub : bohr K δ ⊆ {0} := fun d hd => mem_singleton.mpr (h d hd)
  have hle : (bohr K δ).card ≤ 1 := by simpa using card_le_card hsub
  exact hsize.not_ge ((gowers_7_7 K hδ hδ1).trans (by exact_mod_cast hle))

end Erdos138Bohr

