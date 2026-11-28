import Mathlib

/-! A direct proof of the graph selection step in Gowers's Lemma 7.5. The
vertical fibre of the difference of two k-fold sums contains every obstruction
to preserving k-term additive identities. A dilation and a translated interval
can separate all its nonzero elements. -/

open Finset
open scoped Pointwise BigOperators Classical

namespace Erdos138FreimanSelection

variable {P : ℕ} [Fact P.Prime]

def graph (A : Finset (ZMod P)) (φ : ZMod P → ZMod P) : Finset (ZMod P × ZMod P) :=
  A.image fun x => (x,φ x)

omit [Fact P.Prime] in
theorem graph_card (A : Finset (ZMod P)) (φ : ZMod P → ZMod P) : (graph A φ).card=A.card :=
  card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

noncomputable def vertical (k : ℕ) (Γ : Finset (ZMod P × ZMod P)) : Finset (ZMod P) :=
  univ.filter fun v => (0,v) ∈ k • Γ - k • Γ

/-- Translating every graph point by every vertical obstruction is injective:
the first coordinate determines the original graph point. -/
theorem vertical_card (k : ℕ) (A : Finset (ZMod P)) (φ : ZMod P → ZMod P)
    (hA : A.Nonempty) {C : ℝ}
    (hsmall : (((graph A φ) - (graph A φ)).card:ℝ) ≤ C*A.card) :
    ((vertical k (graph A φ)).card:ℝ) ≤ C^(k+1+k) := by
  classical
  let Γ := graph A φ
  let K := vertical k Γ
  have hΓ : Γ.Nonempty := hA.image _
  have hgc : Γ.card = A.card := graph_card A φ
  have hpos : 0 < (Γ.card:ℝ) := by exact_mod_cast hΓ.card_pos
  have hbound : ((k+1) • Γ - k • Γ).card ≥ A.card*K.card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun t : ZMod P × ZMod P => (t.1,φ t.1+t.2))
    · intro t ht
      obtain ⟨hx,hv⟩ := mem_product.mp ht
      have hv' := (mem_filter.mp hv).2
      obtain ⟨z,hz,y,hy,he⟩ := mem_sub.mp hv'
      have hg : (t.1,φ t.1) ∈ Γ := mem_image_of_mem _ hx
      have hplus : (t.1,φ t.1)+z ∈ (k+1) • Γ := by
        rw [succ_nsmul,add_comm (k • Γ)]
        exact add_mem_add hg hz
      have hmem := sub_mem_sub hplus hy
      rw [add_sub_assoc,he] at hmem
      change (t.1,φ t.1+t.2) ∈ ((k+1) • Γ - k • Γ : Finset _)
      simpa only [Prod.mk_add_mk,add_zero] using hmem
    · intro t _ u _ he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      change t.1=u.1 at h1
      change φ t.1+t.2=φ u.1+u.2 at h2
      exact Prod.ext h1 (add_left_cancel (h1 ▸ h2))
  have hpl : (((k+1) • Γ - k • Γ).card:ℝ) ≤
      (((Γ-Γ).card:ℝ)/Γ.card)^(k+1+k)*Γ.card := by
    have h := (NNRat.cast_le (K:=ℝ)).mpr (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hΓ Γ (k+1) k)
    simpa only [NNRat.cast_natCast,NNRat.cast_mul,NNRat.cast_pow,NNRat.cast_div] using h
  have hr : ((Γ-Γ).card:ℝ)/Γ.card ≤ C := (div_le_iff₀ hpos).mpr (hgc.symm ▸ hsmall)
  apply (mul_le_mul_iff_of_pos_right hpos).mp
  calc
    (K.card:ℝ)*Γ.card = (A.card:ℝ)*K.card := by rw [hgc]; ring
    _ ≤ (((k+1) • Γ - k • Γ).card:ℝ) := by exact_mod_cast hbound
    _ ≤ _ := hpl
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hr (k+1+k)) hpos.le

noncomputable def signedSteps (P T : ℕ) : Finset (ZMod P) :=
  let J := (range T).image (fun j : ℕ => ((j+1:ℕ):ZMod P))
  J ∪ J.image Neg.neg

theorem signedSteps_card (P T : ℕ) : (signedSteps P T).card ≤ 2*T := by
  classical
  unfold signedSteps
  dsimp only
  have hJ : ((range T).image (fun j : ℕ => ((j+1:ℕ):ZMod P))).card ≤ T :=
    card_image_le.trans (card_range _).le
  exact (card_union_le _ _).trans ((Nat.add_le_add hJ (card_image_le.trans hJ)).trans (by omega))

theorem safe_dilation (K : Finset (ZMod P)) (T : ℕ) (hcount : 2*T*K.card+1 < P) :
    ∃ u : ZMod P, u ≠ 0 ∧ ∀ v ∈ K, v ≠ 0 → u*v ∉ signedSteps P T := by
  classical
  let R := signedSteps P T
  let B := (((K.erase 0) ×ˢ R).image (fun t : ZMod P × ZMod P => t.2/t.1)) ∪ {0}
  have hbad : B.card < P := by
    have he : (K.erase 0).card ≤ K.card := card_le_card (erase_subset _ _)
    have hp : ((K.erase 0) ×ˢ R).card ≤ 2*T*K.card := by
      rw [card_product,mul_comm (K.erase 0).card]
      exact Nat.mul_le_mul (signedSteps_card _ _) he
    exact ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans hp) (by simp))).trans_lt hcount
  have hex : ∃ u : ZMod P, u ∉ B := by
    by_contra! h
    have heq : B = univ := eq_univ_of_forall h
    simp [heq] at hbad
  obtain ⟨u,hu⟩ := hex
  refine ⟨u,fun he => hu (mem_union.mpr (Or.inr (by simp [he]))),?_⟩
  intro v hv hv0 hf
  apply hu
  exact mem_union.mpr (Or.inl (mem_image.mpr ⟨(v,u*v),mem_product.mpr
    ⟨mem_erase.mpr ⟨hv0,hv⟩,hf⟩,by simp [hv0]⟩))


theorem translated_slice {X : Type*} (A : Finset X) (f : X → ZMod P) (I : Finset (ZMod P)) :
    ∃ a : ZMod P, I.card*A.card ≤ P*(A.filter (fun x => f x-a ∈ I)).card := by
  classical
  let S (a : ZMod P) := A.filter fun x => f x-a ∈ I
  have hsum : (∑ a : ZMod P, (S a).card) = I.card*A.card := by
    calc
      _ = ∑ a : ZMod P, ∑ x ∈ A, if f x-a ∈ I then 1 else 0 := by simp [S,sum_boole]
      _ = ∑ x ∈ A, ∑ a : ZMod P, if f x-a ∈ I then 1 else 0 := sum_comm
      _ = ∑ _ ∈ A, I.card := by
        apply sum_congr rfl
        intro x _
        calc
          _ = ∑ a : ZMod P, if a ∈ I then 1 else 0 :=
            (Equiv.subLeft (f x)).sum_comp (fun a => if a ∈ I then (1:ℕ) else 0)
          _ = I.card := by simp
      _ = _ := by simp [mul_comm]
  have hav : (∑ _ : ZMod P, I.card*A.card) ≤ ∑ a : ZMod P, P*(S a).card := by
    apply le_of_eq
    calc
      _ = P*(I.card*A.card) := by simp
      _ = _ := by rw [← hsum,mul_sum]
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le univ_nonempty hav
  exact ⟨a,ha⟩

private theorem natDiff_in_signed {T m j : ℕ} (hm : m≤T) (hj : j≤T)
    (hne : (m:ZMod P)-(j:ZMod P)≠0) :
    (m:ZMod P)-(j:ZMod P) ∈ signedSteps P T := by
  classical
  let J := (range T).image (fun a : ℕ => ((a+1:ℕ):ZMod P))
  have hpos (a : ℕ) (ha : 0<a) (hat : a≤T) : (a:ZMod P) ∈ J := by
    exact mem_image.mpr ⟨a-1,mem_range.mpr (by omega),by rw [show a-1+1=a by omega]⟩
  have hne' : m ≠ j := by rintro rfl; simp at hne
  change _ ∈ J ∪ J.image Neg.neg
  rcases le_total j m with h | h
  · apply mem_union_left
    rw [← Nat.cast_sub h]
    exact hpos _ (by omega) (by omega)
  · exact mem_union_right _ (mem_image.mpr ⟨((j-m:ℕ):ZMod P),
      hpos _ (by omega) (by omega),by rw [Nat.cast_sub h]; abel⟩)

private theorem graph_sum_mem (A : Finset (ZMod P)) (φ : ZMod P → ZMod P)
    (s : Multiset (ZMod P)) (hs : ∀ x ∈ s, x ∈ A) :
    (s.sum,(s.map φ).sum) ∈ s.card • graph A φ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx := hs x (Multiset.mem_cons_self _ _)
    have hrest := ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy))
    have hg : (x,φ x) ∈ graph A φ := mem_image_of_mem _ hx
    simpa only [Multiset.sum_cons,Multiset.map_cons,Multiset.card_cons, succ_nsmul,
      Prod.mk_add_mk,add_comm x,add_comm (φ x)] using add_mem_add hrest hg

private theorem offset_sum (φ : ZMod P → ZMod P) (u a : ZMod P) (s : Multiset (ZMod P)) :
    (((s.map (fun x => (u*φ x-a).val)).sum:ℕ):ZMod P) =
      u*(s.map φ).sum - (s.card:ZMod P)*a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one,
      ZMod.natCast_zmod_val,ih]
    ring

theorem select_window (k L : ℕ) (A : Finset (ZMod P)) (φ : ZMod P → ZMod P)
    (hLP : L < P) (hcount : 2*(k*L)*(vertical k (graph A φ)).card+1 < P) :
    ∃ B ⊆ A, (L+1)*A.card ≤ P*B.card ∧ IsAddFreimanHom k (B:Set _) Set.univ φ := by
  classical
  let K := vertical k (graph A φ)
  obtain ⟨u,hu,hsafe⟩ := safe_dilation K (k*L) hcount
  let I := (range (L+1)).image (fun j : ℕ => (j:ZMod P))
  have hi (j : ℕ) (hj : j ∈ range (L+1)) : j < P := by have := mem_range.mp hj; omega
  have hIc : I.card = L+1 := (card_image_of_injOn (fun j hj l hl h =>
    (ZMod.val_natCast_of_lt (hi j hj)).symm.trans ((congrArg ZMod.val h).trans (ZMod.val_natCast_of_lt (hi l hl))))).trans (card_range _)
  have hval (y : ZMod P) (hy : y ∈ I) : y.val ≤ L := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [ZMod.val_natCast_of_lt (hi j hj)]
    exact Nat.le_of_lt_succ (mem_range.mp hj)
  obtain ⟨a,ha⟩ := translated_slice A (fun x => u*φ x) I
  let B := A.filter (fun x => u*φ x-a ∈ I)
  refine ⟨B,filter_subset _ _,hIc ▸ ha,fun x _ => Set.mem_univ _,?_⟩
  intro s t hs ht hsk htk he
  let V := (s.map φ).sum-(t.map φ).sum
  have hV : V ∈ K := by
    have hx := graph_sum_mem A φ s (fun x hx => (mem_filter.mp (hs hx)).1)
    have hy := graph_sum_mem A φ t (fun x hx => (mem_filter.mp (ht hx)).1)
    rw [hsk] at hx
    rw [htk] at hy
    exact mem_filter.mpr ⟨mem_univ _,by simpa only [Prod.mk_sub_mk,he,sub_self] using sub_mem_sub hx hy⟩
  let F (q : Multiset (ZMod P)) := (q.map (fun x => (u*φ x-a).val)).sum
  have hbounded (q : Multiset (ZMod P)) (hq : ∀ ⦃x⦄, x ∈ q → x ∈ B) (hkq : q.card = k) : F q ≤ k*L := by
    have h := (q.map (fun x => (u*φ x-a).val)).sum_le_card_nsmul L (by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hy
      exact hval _ (mem_filter.mp (hq hz)).2)
    simpa only [Multiset.card_map,hkq,smul_eq_mul] using h
  have hind : (F s:ZMod P) - (F t:ZMod P) = u*V := by
    change ((((s.map _).sum:ℕ):ZMod P) - (((t.map _).sum:ℕ):ZMod P)) = _
    rw [offset_sum φ u a s,offset_sum φ u a t,hsk,htk]
    dsimp only [V]
    ring
  by_contra hneq
  have hV0 : V ≠ 0 := sub_ne_zero.mpr hneq
  have hnon : (F s:ZMod P)-(F t:ZMod P) ≠ 0 := hind ▸ mul_ne_zero hu hV0
  exact hsafe V hV hV0 (hind ▸ natDiff_in_signed (hbounded s hs hsk) (hbounded t ht htk) hnon)


private theorem doubling_one (A : Finset (ZMod P)) (φ : ZMod P → ZMod P) (hA : A.Nonempty)
    {C : ℝ} (hsmall : (((graph A φ) - (graph A φ)).card:ℝ) ≤ C*A.card) : 1 ≤ C := by
  let Γ := graph A φ
  obtain ⟨g,hg⟩ := (hA.image (fun x => (x,φ x)) : Γ.Nonempty)
  have h : Γ.card ≤ (Γ-Γ).card := card_le_card_of_injOn (fun x => x-g)
    (fun _ hx => sub_mem_sub hx hg) (fun _ _ _ _ he => sub_left_inj.mp he)
  have hc : (A.card:ℝ) ≤ ((Γ-Γ).card:ℝ) := by exact_mod_cast (graph_card A φ) ▸ h
  exact (mul_le_mul_iff_of_pos_right (by exact_mod_cast hA.card_pos : 0<(A.card:ℝ))).mp
    (by simpa only [one_mul] using hc.trans hsmall)

/-- The obstruction argument gives the order k directly, so the growth exponent
can be taken to be 2k+1. All prime moduli are allowed, even when the selected
interval has just one point. -/
theorem select_freiman (k : ℕ) (hk : 0<k) (A : Finset (ZMod P)) (φ : ZMod P → ZMod P)
    (hA : A.Nonempty) {C : ℝ} (hsmall : (((graph A φ)-(graph A φ)).card:ℝ) ≤ C*A.card) :
    ∃ B ⊆ A, B.Nonempty ∧ (A.card:ℝ)/(4*(k:ℝ)*C^(k+1+k)) ≤ B.card ∧
      IsAddFreimanHom k (B:Set _) Set.univ φ := by
  classical
  let Γ := graph A φ
  let K := vertical k Γ
  have hΓ : Γ.Nonempty := hA.image _
  obtain ⟨z,hz⟩ := (hΓ.nsmul : (k • Γ).Nonempty)
  have hK : (0 : ZMod P) ∈ K := mem_filter.mpr ⟨mem_univ _,by
    change (0 : ZMod P × ZMod P) ∈ k • Γ - k • Γ
    simpa only [sub_self] using sub_mem_sub hz hz⟩
  have hn : 0<K.card := card_pos.mpr ⟨0,hK⟩
  let D := 4*k*K.card
  have hD : 0<D := by dsimp [D]; positivity
  let L := (P-1)/D
  have hP : 2≤P := (Fact.out : P.Prime).two_le
  have hLP : L<P := (Nat.div_le_self _ _).trans_lt (by omega)
  have hlo : L*D ≤ P-1 := Nat.div_mul_le_self _ _
  have hhi : P ≤ D*(L+1) := by have := Nat.lt_mul_div_succ (P-1) hD; change P≤D*((P-1)/D+1); omega
  have hcnt : 2*(k*L)*K.card+1<P := by
    have hmul : 2*(2*(k*L)*K.card) = L*D := by dsimp [D]; ring
    omega
  obtain ⟨B,hBA,hsize,hhom⟩ := select_window k L A φ hLP hcnt
  have hfinal : A.card ≤ D*B.card := by
    have h : (L+1)*A.card ≤ (L+1)*(D*B.card) := calc
      _ ≤ P*B.card := hsize
      _ ≤ (D*(L+1))*B.card := Nat.mul_le_mul_right _ hhi
      _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h (Nat.succ_pos L)
  have hB : B.Nonempty := by
    apply card_pos.mp
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,Nat.mul_zero] at hfinal
    exact hA.card_pos.not_ge hfinal
  have hC := doubling_one A φ hA hsmall
  have hc0 : 0<C := by linarith
  have hkc : (K.card:ℝ) ≤ C^(k+1+k) := vertical_card k A φ hA hsmall
  refine ⟨B,hBA,hB,(div_le_iff₀ (by positivity)).mpr ?_,hhom⟩
  calc
    (A.card:ℝ) ≤ (4*(k:ℝ)*K.card)*B.card := by exact_mod_cast hfinal
    _ ≤ (4*(k:ℝ)*C^(k+1+k))*B.card := by gcongr
    _ = _ := mul_comm _ _

/-- Gowers's Lemma 7.5 with its printed cardinality bound. -/
theorem gowers_7_5 (k : ℕ) (hk : 0<k) (A : Finset (ZMod P)) (φ : ZMod P → ZMod P)
    (hA : A.Nonempty) {C : ℝ} (hsmall : (((graph A φ)-(graph A φ)).card:ℝ) ≤ C*A.card) :
    ∃ B ⊆ A, B.Nonempty ∧ (A.card:ℝ)/(8*(k:ℝ)*C^(4*k)) ≤ B.card ∧
      IsAddFreimanHom k (B:Set _) Set.univ φ := by
  obtain ⟨B,hBA,hB,hs,hf⟩ := select_freiman k hk A φ hA hsmall
  have hC := doubling_one A φ hA hsmall
  have hpos : 0<C := by linarith
  have hpow : C^(k+1+k) ≤ C^(4*k) := pow_le_pow_right₀ hC (by omega)
  refine ⟨B,hBA,hB,le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) hs,hf⟩
  gcongr
  norm_num

end Erdos138FreimanSelection

