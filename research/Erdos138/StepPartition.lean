import Mathlib

/-!
# The partition geometry of Gowers's Corollary 7.11

Partition the indices by their residue modulo the prescribed step. In a row of
length `n`, Euclidean division by `m` gives `n / m` blocks. Give one extra point
to each of `n % m` blocks. The row length bound `m ^ 2 ≤ n` ensures that there
are enough blocks to receive those points.
-/

namespace E138

open Finset

/-- The numbers of short and long blocks in one row. -/
theorem step_row_decomposition {n m : ℕ} (hm : 0 < m) (hn : m ^ 2 ≤ n) :
    n % m ≤ n / m ∧ n = (n / m - n % m) * m + (n % m) * (m + 1) := by
  have hq : m ≤ n / m := (Nat.le_div_iff_mul_le hm).mpr (by simpa only [pow_two] using hn)
  have hr := (Nat.mod_lt n hm).le.trans hq
  refine ⟨hr, ?_⟩
  have hp := Nat.mul_le_mul_right m hr
  have heq : n % m + n / m * m = n := by
    simpa only [Nat.mul_comm m (n / m)] using Nat.mod_add_div n m
  rw [Nat.sub_mul, Nat.mul_add, Nat.mul_one]
  omega

/-- Concatenate positive lengths end to end. Each new interval starts just
after the points already covered, so it is disjoint from the earlier parts. -/
private lemma step_consecutive_blocks (sizes : List ℕ) (hpos : ∀ k ∈ sizes, 0 < k) :
    ∃ T : Finpartition (range sizes.sum), ∀ S ∈ T.parts, ∃ b k : ℕ,
      k ∈ sizes ∧ S = (range k).image (fun j => b + j) := by
  induction sizes with
  | nil => exact ⟨Finpartition.empty _, fun S h => (notMem_empty S h).elim⟩
  | cons k sizes ih =>
    obtain ⟨T, hT⟩ := ih (fun j h => hpos j (List.mem_cons_of_mem _ h))
    let B := (range k).image (fun j => sizes.sum + j)
    have hB : B.Nonempty := ⟨sizes.sum, mem_image.mpr
      ⟨0, mem_range.mpr (hpos k List.mem_cons_self), Nat.add_zero _⟩⟩
    have hd : Disjoint (range sizes.sum) B := by
      refine disjoint_left.mpr fun x hx h => ?_
      obtain ⟨j, _, rfl⟩ := mem_image.mp h
      have := mem_range.mp hx
      omega
    have hc : range sizes.sum ⊔ B = range (k :: sizes).sum := by
      rw [List.sum_cons, Nat.add_comm k, range_add_eq_union, map_eq_image]
      rfl
    refine ⟨T.extend hB.ne_empty hd hc, ?_⟩
    intro S hS
    rcases mem_insert.mp hS with rfl | h
    · exact ⟨sizes.sum, k, List.mem_cons_self, rfl⟩
    · obtain ⟨b, L, hL, he⟩ := hT S h
      exact ⟨b, L, List.mem_cons_of_mem _ hL, he⟩

private lemma step_unit_partition {n m : ℕ} (hm : 0 < m) (hn : m ^ 2 ≤ n) :
    ∃ T : Finpartition (range n), ∀ S ∈ T.parts, ∃ b L : ℕ,
      (L = m ∨ L = m + 1) ∧ S = (range L).image (fun j => b + j) := by
  let sizes := List.replicate (n / m - n % m) m ++ List.replicate (n % m) (m + 1)
  have hs : sizes.sum = n := by
    simpa only [sizes, List.sum_append, List.sum_const_nat] using (step_row_decomposition hm hn).2.symm
  have hL {k} (hk : k ∈ sizes) : k = m ∨ k = m + 1 :=
    (List.mem_append.mp hk).imp List.eq_of_mem_replicate List.eq_of_mem_replicate
  obtain ⟨T, hT⟩ := step_consecutive_blocks sizes (fun k hk => by
    rcases hL hk with rfl | rfl <;> omega)
  refine ⟨T.copy (congrArg range hs), ?_⟩
  intro S hS
  obtain ⟨b, L, h, he⟩ := hT S hS
  exact ⟨b, L, hL h, he⟩

/-- Transport a finite partition along a map injective on its underlying set. -/
private lemma step_image_partition {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} (T : Finpartition s) (f : α → β) (hf : Set.InjOn f s) :
    ∃ U : Finpartition (s.image f), U.parts = T.parts.image (fun S => S.image f) := by
  classical
  let parts := T.parts.image (fun S => S.image f)
  have hsub (B) (hB : B ∈ parts) : B ⊆ s.image f := by
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hB
    exact image_subset_image (T.le hS)
  have huniq (y) (hy : y ∈ s.image f) : ∃! B ∈ parts, y ∈ B := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨S, ⟨hS, hxS⟩, hu⟩ := T.existsUnique_mem hx
    refine ⟨S.image f, ⟨mem_image_of_mem _ hS, mem_image_of_mem _ hxS⟩, ?_⟩
    rintro B ⟨hB, hfx⟩
    obtain ⟨V, hV, rfl⟩ := mem_image.mp hB
    obtain ⟨z, hz, he⟩ := mem_image.mp hfx
    have hzx := hf (T.le hV hz) hx he
    exact congrArg (fun A : Finset α => A.image f) (hu V ⟨hV, hzx ▸ hz⟩)
  have hne : ∅ ∉ parts := by
    intro h
    obtain ⟨S, hS, he⟩ := mem_image.mp h
    exact ((T.nonempty_of_mem_parts hS).image f).ne_empty he
  exact ⟨Finpartition.ofExistsUnique parts hsub huniq hne, rfl⟩

/-- Each ordinary residue row contains at least `m ^ 2` points under the size hypothesis.
Its displayed parametrization also accounts for a truncated final row. -/
private lemma step_residue_row {d m N : ℕ} (hd : 0 < d) (hm : 0 < m) (hsize : d * m ^ 2 ≤ N)
    (r : ℕ) (hr : r < d) :
    let n := (N - 1 - r) / d + 1
    m ^ 2 ≤ n ∧ (range N).filter (fun x => r = x % d) = (range n).image (fun j => r + j * d) := by
  intro n
  have hm2 : 0 < m ^ 2 := pow_pos hm _
  have hrN := hr.trans_le ((Nat.le_mul_of_pos_right d hm2).trans hsize)
  have hparam (j) : j < n ↔ r + j * d < N := by
    change j < (N - 1 - r) / d + 1 ↔ _
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd]
    omega
  constructor
  · have hlast : m ^ 2 - 1 < n := (hparam _).mpr (calc
        _ < (m ^ 2 - 1) * d + d := by omega
        _ = m ^ 2 * d := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hm2]
        _ ≤ N := by rwa [Nat.mul_comm])
    omega
  · ext x
    constructor
    · intro hx
      obtain ⟨hN, hres⟩ := mem_filter.mp hx
      have he : r + x / d * d = x := by rw [hres, Nat.mul_comm (x / d) d, Nat.mod_add_div]
      refine mem_image.mpr ⟨x / d, mem_range.mpr ((hparam _).mpr ?_), he⟩
      simpa only [he] using mem_range.mp hN
    · intro hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_range.mpr ((hparam j).mp (mem_range.mp hj)),
        by simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]⟩

/-- The geometric part of Gowers's Corollary 7.11. All parts have the prescribed
common step `d`, and their ordinary coordinate ranges stay inside `range N`. -/
theorem step_partition {d m N : ℕ} (hd : 0 < d) (hm : 0 < m) (hsize : d * m ^ 2 ≤ N) :
    ∃ T : Finpartition (range N), ∀ S ∈ T.parts,
      (S.card = m ∨ S.card = m + 1) ∧ ∃ b : ℕ,
        S = (range S.card).image (fun j => b + j * d) ∧ ∀ j < S.card, b + j * d < N := by
  classical
  let rows := Finpartition.ofSetSetoid (Setoid.ker (fun x : ℕ => x % d)) (range N)
  have refineRow (C : Finset ℕ) (hC : C ∈ rows.parts) :
      ∃ U : Finpartition C, ∀ S ∈ U.parts, ∃ b L : ℕ,
        (L = m ∨ L = m + 1) ∧ S = (range L).image (fun j => b + j * d) := by
    obtain ⟨x, _, hx⟩ := mem_image.mp hC
    let r := x % d
    let n := (N - 1 - r) / d + 1
    have hr : r < d := Nat.mod_lt x hd
    obtain ⟨hn, hrow⟩ := step_residue_row hd hm hsize r hr
    have hCeq : C = (range n).image (fun j => r + j * d) := by
      refine hx.symm.trans (Eq.trans ?_ hrow)
      ext y
      simp only [mem_filter, Setoid.ker_def, r]
    rw [hCeq]
    obtain ⟨T, hT⟩ := step_unit_partition (n := n) hm hn
    have hi : Function.Injective (fun j : ℕ => r + j * d) :=
      fun _ _ h => Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
    obtain ⟨U, hU⟩ := step_image_partition T _ hi.injOn
    refine ⟨U, ?_⟩
    intro S hS
    rw [hU] at hS
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
    obtain ⟨b, L, hL, he⟩ := hT A hA
    refine ⟨r + b * d, L, hL, ?_⟩
    rw [he, image_image]
    exact image_congr fun j _ => by dsimp; ring
  choose U hU using refineRow
  refine ⟨rows.bind U, ?_⟩
  intro S hS
  obtain ⟨C, hC, hSC⟩ := Finpartition.mem_bind.mp hS
  obtain ⟨b, L, hL, he⟩ := hU C hC S hSC
  have hi : Function.Injective (fun j : ℕ => b + j * d) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  have hc : S.card = L := by rw [he, card_image_of_injective _ hi, card_range]
  rw [hc]
  refine ⟨hL, b, he, ?_⟩
  intro j hj
  apply mem_range.mp
  apply (rows.bind U).le hS
  rw [he]
  exact mem_image_of_mem _ (mem_range.mpr hj)

/-- On `R = {a + j * h | j < N}` the common step is `d * h`. This applies to
both natural and integer progressions, including negative integer steps. The
starting index `b` and the bounds on all original indices are retained. -/
theorem step_partition_affine {K : Type*} [CommSemiring K] [IsCancelAdd K] [IsDomain K]
    [CharZero K] [DecidableEq K] {d m N : ℕ} (hd : 0 < d) (hm : 0 < m) (hsize : d * m ^ 2 ≤ N)
    (a h : K) (hh : h ≠ 0) :
    let R := (range N).image (fun j : ℕ => a + (j : K) * h)
    ∃ U : Finpartition R, ∀ S ∈ U.parts, (S.card = m ∨ S.card = m + 1) ∧ ∃ b : ℕ,
      S = (range S.card).image (fun j : ℕ => (a + (b : K) * h) + (j : K) * ((d : K) * h)) ∧
      ∀ j < S.card, b + j * d < N := by
  classical
  intro R
  let F (j : ℕ) := a + (j : K) * h
  have hF : Function.Injective F := by
    intro i j hij
    exact Nat.cast_injective (R := K) (mul_right_cancel₀ hh (add_left_cancel hij))
  obtain ⟨T, hT⟩ := step_partition hd hm hsize
  obtain ⟨U, hU⟩ := step_image_partition T F hF.injOn
  refine ⟨U, ?_⟩
  intro S hS
  rw [hU] at hS
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
  obtain ⟨hc, b, he, hbound⟩ := hT A hA
  rw [card_image_of_injective _ hF]
  refine ⟨hc, b, ?_, hbound⟩
  calc
    _ = ((range A.card).image (fun j => b + j * d)).image F :=
      congrArg (fun B : Finset ℕ => B.image F) he
    _ = _ := by
      rw [image_image]
      apply image_congr
      intro j _
      dsimp [F]
      push_cast
      ring

end E138
