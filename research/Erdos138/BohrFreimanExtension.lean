import Mathlib

/-! # Extending an order-eight Freiman map to the double sum difference set -/

open Finset
open scoped Pointwise

namespace E138.BohrFreiman

variable {G H : Type*} [AddCommGroup G] [DecidableEq G] [AddCommGroup H]

private structure Four (A : Finset G) where
  a : A
  b : A
  c : A
  d : A

private def Four.value {A : Finset G} (p : Four A) (f : G → H) : H :=
  (f p.a + f p.b) - (f p.c + f p.d)

private theorem cross_sum_iff {a b c d e f g h : H} :
    (a - b) + (c - d) = (e - f) + (g - h) ↔ a + c + (f + h) = e + g + (b + d) := by
  rw [sub_add_sub_comm, sub_add_sub_comm, sub_eq_sub_iff_add_eq_add]

omit [DecidableEq G] in
/-- Clearing the two negative pairs on each side gives precisely eight summands. -/
private theorem map_four_relation {A : Finset G} {φ : G → H}
    (hf : IsAddFreimanHom 8 (A : Set G) Set.univ φ) (p q s t : Four A)
    (he : p.value id + q.value id = s.value id + t.value id) :
    p.value φ + q.value φ = s.value φ + t.value φ := by
  let l : Multiset A := ↑[p.a, p.b, q.a, q.b, s.c, s.d, t.c, t.d]
  let r : Multiset A := ↑[s.a, s.b, t.a, t.b, p.c, p.d, q.c, q.d]
  have hmem (m : Multiset A) {x : G} (hx : x ∈ m.map Subtype.val) : x ∈ (A : Set G) := by
    obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx
    exact z.2
  have hsum : (l.map Subtype.val).sum = (r.map Subtype.val).sum := by
    simpa [l, r, add_assoc] using cross_sum_iff.mp he
  have h := hf.map_sum_eq_map_sum (fun _ hx => hmem l hx) (fun _ hx => hmem r hx)
    (by simp [l]) (by simp [r]) hsum
  apply cross_sum_iff.mpr
  simpa [l, r, add_assoc] using h

private theorem exists_four {A : Finset G} {x : G} (hx : x ∈ (A + A) - (A + A)) :
    ∃ p : Four A, p.value id = x := by
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hu
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_add.mp hv
  exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩, rfl⟩

/-- On `2A - 2A` the differences of two pair sums have a well-defined value
under an order-eight Freiman map. These values form an order-two Freiman map. -/
theorem extend_order_eight (A : Finset G) (φ : G → H) (hA : A.Nonempty)
    (hf : IsAddFreimanHom 8 (A : Set G) Set.univ φ) :
    ∃ ψ : G → H, ψ 0 = 0 ∧ IsAddFreimanHom 2 (↑((A + A) - (A + A)) : Set G) Set.univ ψ ∧
      ∀ x ∈ A, ∀ y ∈ A, ψ (x - y) = φ x - φ y := by
  classical
  let T := (A + A) - (A + A)
  let ψ (x : G) : H := if hx : x ∈ T then (Classical.choose (exists_four hx)).value φ else 0
  have hval (p : Four A) : ψ (p.value id) = p.value φ := by
    have hp : p.value id ∈ T := sub_mem_sub (add_mem_add p.a.2 p.b.2) (add_mem_add p.c.2 p.d.2)
    rw [show ψ (p.value id) = _ from dif_pos hp]
    let q := Classical.choose (exists_four hp)
    have hq : q.value id = p.value id := Classical.choose_spec (exists_four hp)
    exact add_right_cancel (map_four_relation hf q p p p (by rw [hq]))
  have hdiff (x : G) (hx : x ∈ A) (y : G) (hy : y ∈ A) : ψ (x-y) = φ x - φ y := by
    let p : Four A := ⟨⟨x, hx⟩, ⟨x, hx⟩, ⟨y, hy⟩, ⟨x, hx⟩⟩
    simpa [p, Four.value] using hval p
  obtain ⟨a, ha⟩ := hA
  refine ⟨ψ, by simpa using hdiff a ha a ha, isAddFreimanHom_two.mpr ⟨Set.mapsTo_univ _ _, ?_⟩, hdiff⟩
  intro x hx y hy z hz w hw he
  obtain ⟨p, rfl⟩ := exists_four hx
  obtain ⟨q, rfl⟩ := exists_four hy
  obtain ⟨s, rfl⟩ := exists_four hz
  obtain ⟨t, rfl⟩ := exists_four hw
  simp only [hval]
  exact map_four_relation hf p q s t he

end E138.BohrFreiman
