import Mathlib

/-!
# Refining a modular progression into ordinary progressions

For Gowers's Lemma 5.12 (2001, p. 496), put `B = Nat.sqrt m` and `C = B + 1`.
Dirichlet approximation gives a denominator `q ≤ B` and a lifted step of
absolute value `e` with `C * e ≤ P`. After reversing if necessary, the lift
in each residue class increases. Each class meets at most `m / q / C + 2`
quotients on division by `P`. Each quotient gives one ordinary progression,
so there are at most `m / C + 2*q ≤ 3*B` parts.
-/

namespace E138

open Finset
open scoped Classical

/-- A short signed lift of a positive multiple of the modular step. -/
theorem modular_short_step {P B : ℕ} [NeZero P] (d : ZMod P) (hB : 0 < B) :
    ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ ∃ t : ℤ,
      (t : ZMod P) = (q : ZMod P) * d ∧ t.natAbs * (B + 1) ≤ P := by
  let α : ℝ := (d.val : ℝ) / P
  obtain ⟨q, hq, hqB, happ⟩ := Real.exists_nat_abs_mul_sub_round_le α hB
  let k : ℤ := round ((q : ℝ) * α)
  let t : ℤ := q * (d.val : ℤ) - k * P
  refine ⟨q, hq, hqB, t, ?_, ?_⟩
  · simp only [t, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_self, mul_zero, sub_zero]
  · have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
    have hr : (t : ℝ) / P = (q : ℝ) * α - k := by
      simp only [t, α, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_div,
        mul_div_cancel_right₀ _ hP.ne', mul_div_assoc]
    change |(q : ℝ) * α - k| ≤ 1 / (B + 1 : ℝ) at happ
    rw [← hr, abs_div, abs_of_pos hP] at happ
    have hh := (div_le_div_iff₀ hP (show 0 < (B : ℝ) + 1 by positivity)).mp happ
    have hc : (t.natAbs : ℝ) * ((B : ℝ) + 1) ≤ P := by
      simpa only [Nat.cast_natAbs, Int.cast_abs, one_mul] using hh
    exact_mod_cast hc

/-- Within one wrap quotient, the representatives of a nonempty slice form an
ordinary zero-based progression with the given natural step `e`. -/
theorem modular_quotient_slice {m P b e r q k : ℕ}
    (hJ : ((range m).filter fun j => r + j*q < m ∧ (b + j*e)/P = k).Nonempty) :
    let J := (range m).filter fun j => r + j*q < m ∧ (b + j*e)/P = k
    ∃ a L : ℕ, 0 < L ∧ (J.image fun j => (b + j*e) % P) =
      (range L).image (fun i => a + i*e) := by
  intro J
  let lo := J.min' hJ
  let hi := J.max' hJ
  have hlo : lo ∈ J := J.min'_mem hJ
  have hhi : hi ∈ J := J.max'_mem hJ
  have hle : lo ≤ hi := J.min'_le_max' hJ
  have hiff (j) : j ∈ J ↔ lo ≤ j ∧ j ≤ hi := by
    refine ⟨fun hj => ⟨J.min'_le j hj, J.le_max' j hj⟩, ?_⟩
    rintro ⟨hl, hh⟩
    have h1 := (mem_filter.mp hlo).2.2
    have h2 := (mem_filter.mp hhi).2
    have hmono : Monotone (fun i : ℕ => (b + i*e)/P) :=
      fun _ _ h => Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
    exact mem_filter.mpr ⟨mem_range.mpr (hh.trans_lt (mem_range.mp (mem_filter.mp hhi).1)),
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hh) _).trans_lt h2.1,
      le_antisymm ((hmono hh).trans_eq h2.2) (h1 ▸ hmono hl)⟩
  have hval (i : ℕ) (hj : lo + i ∈ J) :
      (b + (lo+i)*e) % P = (b + lo*e) % P + i*e := by
    have h₀ := Nat.mod_add_div (b + lo*e) P
    have h₁ := Nat.mod_add_div (b + (lo+i)*e) P
    rw [(mem_filter.mp hlo).2.2] at h₀
    rw [(mem_filter.mp hj).2.2, Nat.add_mul] at h₁
    rw [Nat.add_mul]
    omega
  refine ⟨(b + lo*e) % P, hi+1-lo, by omega, ?_⟩
  ext x
  constructor
  · rintro hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    obtain ⟨hl, hh⟩ := (hiff j).mp hj
    have he : lo + (j-lo) = j := by omega
    exact mem_image.mpr ⟨j-lo, mem_range.mpr (by omega), (by
      simpa only [he] using (hval (j-lo) (by rwa [he])).symm)⟩
  · intro hx
    obtain ⟨i, hi', rfl⟩ := mem_image.mp hx
    have he := mem_range.mp hi'
    have hj := (hiff (lo+i)).mpr ⟨by omega, by omega⟩
    exact mem_image.mpr ⟨lo+i, hj, hval i hj⟩

private lemma modular_wrap_bound {m q C P b e j : ℕ} (hP : 0 < P) (hC : 0 < C)
    (hb : b < P) (he : 0 < e) (hstep : C*e ≤ P) (hj : j ≤ m/q) :
    (b+j*e)/P < m/q/C + 2 := by
  let u := m/q/C
  have hlen : j < (u+1)*C := hj.trans_lt ((Nat.div_lt_iff_lt_mul hC).mp (Nat.lt_succ_self _))
  have hspan : j*e < (u+1)*P := calc
    _ < ((u+1)*C)*e := Nat.mul_lt_mul_of_pos_right hlen he
    _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hstep
  apply (Nat.div_lt_iff_lt_mul hP).mpr
  change b+j*e < (u+1+1)*P
  rw [Nat.add_one_mul]
  omega

private lemma modular_key_count {m q : ℕ} (hq : q ≤ m.sqrt) :
    q * (m/q/(m.sqrt+1) + 2) ≤ 3*m.sqrt := by
  let C := m.sqrt+1
  have hC : 0 < C := Nat.succ_pos _
  have hprod := (Nat.mul_le_mul_right q (Nat.div_mul_le_self (m/q) C)).trans
    (Nat.div_mul_le_self m q)
  have hquot : m/q/C*q ≤ m/C :=
    (Nat.le_div_iff_mul_le hC).mpr (by simpa only [Nat.mul_right_comm] using hprod)
  have hs : m/C ≤ m.sqrt := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hC).mpr (Nat.lt_succ_sqrt m))
  change q * (m/q/C + 2) ≤ _
  rw [Nat.mul_add, Nat.mul_comm q (m/q/C)]
  omega

private lemma modular_refine_positive {m P q e : ℕ} [NeZero P] (a d : ZMod P)
    (hinj : Set.InjOn (fun n : ℕ => a + (n : ZMod P)*d) (range m : Finset ℕ))
    (hq : 0 < q) (hqB : q ≤ m.sqrt) (he : 0 < e)
    (hlift : (e : ZMod P) = (q : ZMod P)*d) (hstep : (m.sqrt+1)*e ≤ P) :
    ∃ T : Finpartition ((range m).image fun n : ℕ => (a + (n : ZMod P)*d).val),
      T.parts.card ≤ 3*m.sqrt ∧ ∀ S ∈ T.parts, ∃ b L : ℕ, 0 < L ∧
        S = (range L).image (fun i => b + i*e) := by
  classical
  let V (n : ℕ) := (a + (n : ZMod P)*d).val
  let key (n : ℕ) := (n%q, (V (n%q) + (n/q)*e)/P)
  let keys := (range m).image key
  let J (p : ℕ × ℕ) := (range m).filter fun j =>
    p.1 + j*q < m ∧ (V p.1 + j*e)/P = p.2
  let cell (p : ℕ × ℕ) := (J p).image fun j => (V p.1 + j*e)%P
  have hrepr (n : ℕ) : n%q + n/q*q = n := by
    simpa only [Nat.mul_comm (n/q) q] using Nat.mod_add_div n q
  have hpoint (r j : ℕ) : V (r+j*q) = (V r + j*e)%P := by
    rw [← ZMod.val_natCast]
    apply congrArg ZMod.val
    simp only [V, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, hlift]
    ring
  have hparam (r j : ℕ) (hr : r < q) :
      key (r+j*q) = (r, (V r + j*e)/P) := by
    simp only [key, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr,
      Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hr, zero_add]
  have hindex (n : ℕ) (hn : n < m) : n/q ∈ J (key n) :=
    mem_filter.mpr ⟨mem_range.mpr ((Nat.div_le_self _ _).trans_lt hn), by
      change n%q + n/q*q < m ∧ _ = _
      exact ⟨by rwa [hrepr], rfl⟩⟩
  have hown (n : ℕ) (hn : n < m) : V n ∈ cell (key n) := by
    refine mem_image.mpr ⟨n/q, hindex n hn, ?_⟩
    change (V (n%q) + n/q*e)%P = V n
    rw [← hpoint, hrepr]
  have hdecode {p : ℕ × ℕ} (hp : p ∈ keys) {x : ℕ} (hx : x ∈ cell p) :
      ∃ n ∈ range m, V n = x ∧ key n = p := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    obtain ⟨hn, hk⟩ := (mem_filter.mp hj).2
    obtain ⟨i, _, hpi⟩ := mem_image.mp hp
    have hr : p.1 < q := hpi ▸ Nat.mod_lt i hq
    exact ⟨p.1+j*q, mem_range.mpr hn, hpoint _ _, (hparam _ _ hr).trans (by rw [hk])⟩
  let parts := keys.image cell
  have hsub (S) (hS : S ∈ parts) : S ⊆ (range m).image V := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hS
    intro x hx
    obtain ⟨n, hn, heq, _⟩ := hdecode hp hx
    exact mem_image.mpr ⟨n, hn, heq⟩
  have huniq (x) (hx : x ∈ (range m).image V) : ∃! S ∈ parts, x ∈ S := by
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    have hk : key n ∈ keys := mem_image_of_mem _ hn
    refine ⟨cell (key n), ⟨mem_image_of_mem _ hk, hown n (mem_range.mp hn)⟩, ?_⟩
    rintro S ⟨hS, hx⟩
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hS
    obtain ⟨i, hi, hv, hkey⟩ := hdecode hp hx
    have heq : i = n := hinj hi hn (ZMod.val_injective P hv)
    exact congrArg cell (heq ▸ hkey.symm)
  have hnon : ∅ ∉ parts := by
    intro hempty
    obtain ⟨p, hp, hcell⟩ := mem_image.mp hempty
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    exact (notMem_empty (V n)) (hcell ▸ hown n (mem_range.mp hn))
  refine ⟨Finpartition.ofExistsUnique parts hsub huniq hnon, ?_, ?_⟩
  · let U := m/q/(m.sqrt+1)+2
    have hkeys : keys ⊆ range q ×ˢ range U := by
      intro p hp
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
      refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), mem_range.mpr ?_⟩
      exact modular_wrap_bound (NeZero.pos P) (Nat.succ_pos _) (ZMod.val_lt _)
        he hstep (Nat.div_le_div_right (mem_range.mp hn).le)
    change (keys.image cell).card ≤ _
    calc
      _ ≤ keys.card := card_image_le
      _ ≤ (range q ×ˢ range U).card := card_le_card hkeys
      _ = q*U := by simp
      _ ≤ _ := modular_key_count hqB
  · intro S hS
    obtain ⟨p, hp, rfl⟩ := mem_image.mp (show S ∈ parts from hS)
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    exact modular_quotient_slice ⟨n/q, hindex n (mem_range.mp hn)⟩

private lemma modular_reverse {m P : ℕ} [NeZero P] (a d : ZMod P)
    (hinj : Set.InjOn (fun n : ℕ => a + (n : ZMod P)*d) (range m : Finset ℕ)) :
    let b := a + ((m-1 : ℕ) : ZMod P)*d
    Set.InjOn (fun n : ℕ => b + (n : ZMod P)*(-d)) (range m : Finset ℕ) ∧
      (range m).image (fun n : ℕ => (b + (n : ZMod P)*(-d)).val) =
      (range m).image (fun n : ℕ => (a + (n : ZMod P)*d).val) := by
  intro b
  have hrev (i : ℕ) (hi : i < m) :
      b + (i : ZMod P)*(-d) = a + ((m-1-i : ℕ) : ZMod P)*d := by
    rw [Nat.cast_sub (by omega : i ≤ m-1)]
    dsimp [b]
    ring
  constructor
  · intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    change b + (i : ZMod P)*(-d) = b + (j : ZMod P)*(-d) at he
    rw [hrev i hi', hrev j hj'] at he
    have hij := hinj (mem_range.mpr (by omega : m-1-i < m))
      (mem_range.mpr (by omega : m-1-j < m)) he
    omega
  · ext x
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨m-1-i, by omega, congrArg ZMod.val (hrev i hi).symm⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨m-1-i, by omega, ?_⟩
      rw [hrev _ (by omega), show m-1-(m-1-i) = i by omega]

/-- Gowers, Lemma 5.12, with the integer bound `3 * Nat.sqrt m`. The parts
are nonempty ordinary progressions of a common positive step in the canonical
representatives. The modulus may be composite, and the length may be zero. -/
theorem modular_progression_refinement {m P : ℕ} [NeZero P] (a d : ZMod P)
    (hinj : Set.InjOn (fun n : ℕ => a + (n : ZMod P)*d) (range m : Finset ℕ)) :
    ∃ T : Finpartition ((range m).image fun n : ℕ => (a + (n : ZMod P)*d).val),
      T.parts.card ≤ 3*m.sqrt ∧ ∃ e : ℕ, 0 < e ∧ e ≤ P ∧
        ∀ S ∈ T.parts, ∃ b L : ℕ, 0 < L ∧ S = (range L).image (fun i => b + i*e) := by
  classical
  by_cases hm : m ≤ 1
  · refine ⟨⊥, ?_, 1, by decide, NeZero.pos P, ?_⟩
    · rw [Finpartition.card_bot]
      apply card_image_le.trans
      rw [card_range]
      interval_cases m <;> decide
    · intro S hS
      obtain ⟨x, _, rfl⟩ := Finpartition.mem_bot_iff.mp hS
      exact ⟨x, 1, by decide, by simp⟩
  obtain ⟨q, hq, hqB, t, ht, hsmall⟩ := modular_short_step d (Nat.sqrt_pos.mpr (by omega : 0 < m))
  have hqm : q < m := hqB.trans_lt (Nat.sqrt_lt_self (by omega))
  have he : 0 < t.natAbs := Int.natAbs_pos.mpr (by
    intro h
    have hz : (q : ZMod P)*d = 0 := by simpa only [h, Int.cast_zero] using ht.symm
    have hq0 : q = 0 := hinj (mem_range.mpr hqm) (mem_range.mpr (by omega)) (by simp [hz])
    omega)
  have hstep : (m.sqrt+1)*t.natAbs ≤ P := by rwa [Nat.mul_comm]
  have heP : t.natAbs ≤ P :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hstep
  rcases Int.natAbs_eq t with h | h
  · have hpos : (t.natAbs : ZMod P) = (q : ZMod P)*d := by
      simpa only [Int.cast_natCast] using (congrArg (fun z : ℤ => (z : ZMod P)) h.symm).trans ht
    obtain ⟨T, hT, hparts⟩ := modular_refine_positive a d hinj hq hqB he hpos hstep
    exact ⟨T, hT, t.natAbs, he, heP, hparts⟩
  · have hn : (t : ZMod P) = -(t.natAbs : ZMod P) := by
      simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod P)) h
    have hneg : (t.natAbs : ZMod P) = (q : ZMod P)*(-d) := by rw [mul_neg, ← ht, hn, neg_neg]
    obtain ⟨hinv, hset⟩ := modular_reverse a d hinj
    obtain ⟨T, hT, hparts⟩ := modular_refine_positive _ (-d) hinv hq hqB he hneg hstep
    rw [← hset]
    exact ⟨T, hT, t.natAbs, he, heP, hparts⟩

/-- Indexed form of Gowers's Lemma 5.12 for the high-order partition argument.
The ordinary cells use canonical representatives, with a common positive step
and at most `3 * Real.sqrt m` cells. -/
theorem gowers_5_12 {m P : ℕ} [NeZero P] (a d : ZMod P)
    (hinj : Function.Injective (fun i : Fin m => a + (i.val : ZMod P)*d)) :
    ∃ (c e : ℕ) (b L : Fin c → ℕ),
      let Q (t : Fin c) := (range (L t)).image (fun j => b t + j*e)
      (c : ℝ) ≤ 3*Real.sqrt (m : ℝ) ∧ 0 < e ∧ e ≤ P ∧
        (∀ t, b t < P ∧ 0 < L t ∧ L t ≤ P) ∧
        (Set.univ : Set (Fin c)).PairwiseDisjoint Q ∧
        univ.biUnion Q = (range m).image (fun n : ℕ => (a + (n : ZMod P)*d).val) := by
  classical
  have hnat : Set.InjOn (fun n : ℕ => a + (n : ZMod P)*d) (range m : Finset ℕ) := by
    intro i hi j hj h
    have heq : (⟨i, mem_range.mp hi⟩ : Fin m) = ⟨j, mem_range.mp hj⟩ := hinj h
    exact congrArg Fin.val heq
  obtain ⟨T, hc, e, he, heP, hparts⟩ := modular_progression_refinement a d hnat
  let enum := T.parts.equivFin.symm
  choose b L hL hcells using fun t : Fin T.parts.card => hparts _ (enum t).property
  let Q (t : Fin T.parts.card) := (range (L t)).image (fun j => b t + j*e)
  have hQ (t) : Q t = (enum t).val := (hcells t).symm
  have hinside (t) : Q t ⊆ range P := by
    rw [hQ]
    intro x hx
    obtain ⟨n, _, rfl⟩ := mem_image.mp (T.le (enum t).property hx)
    exact mem_range.mpr (ZMod.val_lt _)
  refine ⟨T.parts.card, e, b, L, ?_, he, heP, ?_, ?_, ?_⟩
  · calc
      _ ≤ 3*(m.sqrt : ℝ) := by exact_mod_cast hc
      _ ≤ _ := mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by norm_num)
  · intro t
    have hb : b t ∈ Q t := mem_image.mpr ⟨0, mem_range.mpr (hL t), by simp⟩
    have hinc : Function.Injective (fun j : ℕ => b t + j*e) :=
      fun _ _ h => Nat.eq_of_mul_eq_mul_right he (Nat.add_left_cancel h)
    have hcard := card_le_card (hinside t)
    change ((range (L t)).image (fun j => b t + j*e)).card ≤ (range P).card at hcard
    rw [card_image_of_injective _ hinc, card_range, card_range] at hcard
    exact ⟨mem_range.mp (hinside t hb), hL t, hcard⟩
  · intro i _ j _ hij
    change Disjoint (Q i) (Q j)
    rw [hQ, hQ]
    exact T.disjoint (enum i).property (enum j).property
      (fun heq => hij (enum.injective (Subtype.ext heq)))
  · change univ.biUnion Q = _
    refine Eq.trans ?_ T.biUnion_parts
    ext x
    constructor
    · intro hx
      obtain ⟨t, _, ht⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨(enum t).val, (enum t).property, (hQ t) ▸ ht⟩
    · intro hx
      obtain ⟨S, hS, ht⟩ := mem_biUnion.mp hx
      obtain ⟨t, heq⟩ := enum.surjective (⟨S, hS⟩ : ↥T.parts)
      refine mem_biUnion.mpr ⟨t, mem_univ _, ?_⟩
      rwa [hQ, heq]

end E138
