module

public import Lift30.Background.Structure.PolarList
public import Directions.Occupancy.PolarBound

/-!
# The last finite boundary and one restored vertex
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Polar

open Chord Solo Trim

variable {P A B : Finset ℂ} {p x y : ℂ} {h : ℕ}

/-- The remaining boundary with an odd number of interior points. -/
structure Scene (P A : Finset ℂ) (p : ℂ) (h : ℕ) : Prop extends Hidden.Pair P A p h where
  even_n : Even P.card
  odd_k : Odd (innerPoints P).card
  many : P.card ≤ 2*(innerPoints P).card
  total : (lines P).card+2 = 2*P.card

theorem Scene.external (a : Scene P A p h) : External h p := by
  refine ⟨a.pos,?_⟩
  by_contra! he
  have hi : innerPoints P ⊆ {-p,p} := by
    intro x hx
    have hm := (mem_inner.mp hx).1
    rcases Trim.mem.mp (show x ∈ Trim.figure A p by unfold Trim.figure;rw [←a.eq];exact hm) with rfl|rfl|h
    · simp
    · simp
    exfalso
    apply inner_not_vertex hx (furthest a.gen hm (unit_ne (a.unit h)) ?_)
    intro y hy
    rw [a.unit h]
    rcases Twin.mem.mp (a.full hy) with rfl|rfl|hr
    · rwa [norm_neg]
    · exact he
    exact (roots_unit a.pos hr).le
  have := (card_le_card hi).trans card_le_two
  have := a.large
  have := a.many
  have := a.poly.dense
  have := a.card
  omega

theorem Scene.lower (a : Scene P A p h) : P.card ≤ h :=
  (needed a.toPair a.even_n a.odd_k a.total).1

theorem Scene.gaps (a : Scene P A p h) : (roots h \ A).card + P.card = h+2 := by
  have := card_sdiff_add_card_eq_card a.poly.sub
  rw [card_roots a.pos] at this
  rw [a.card]
  omega

structure Patch (P A B : Finset ℂ) (p : ℂ) (h : ℕ) : Prop extends Scene P A p h where
  add_one : ∃ z, z ∉ A ∧ -z ∈ A ∧ B = insert z A
  layer : OneLayer B h
  simple : General (insert p B)
  included : codes (insert p B) ⊆ codes P

theorem Scene.patch (a : Scene P A p h) : ∃ B, Patch P A B p h := by
  obtain ⟨z,hz,hn,hb,hg,hs⟩ := Filling.asym_restore a.gen a.plus a.minus a.nz a.off
    a.sub a.pos a.even a.poly (a.nonsymmetric (Or.inr a.odd_k))
  exact ⟨_,a,⟨z,hz,hn,rfl⟩,hb,hg,hs⟩

namespace Patch

theorem cover (b : Patch P A B p h) : B ⊆ both A := by
  obtain ⟨z,_,hn,rfl⟩ := b.add_one
  intro x hx
  rcases mem_insert.mp hx with rfl|h
  · exact mem_both.mpr (Or.inr hn)
  exact mem_both.mpr (Or.inl h)

theorem avoid (b : Patch P A B p h) : p ∉ B :=
  fun h => b.off (roots_unit b.pos (b.layer.sub h))

theorem size (b : Patch P A B p h) : B.card + 1 = P.card := by
  obtain ⟨z,hz,_,rfl⟩ := b.add_one
  rw [b.card,card_insert_of_notMem hz]

theorem holes (b : Patch P A B p h) : (roots h \ B).card + P.card = h+1 := by
  have := card_sdiff_add_card_eq_card b.layer.sub
  rw [card_roots b.pos] at this
  rw [←b.size]
  omega

theorem odd (b : Patch P A B p h) : Odd (roots h \ B).card := by
  have := b.holes
  have := Nat.even_iff.mp b.even_n
  have := Nat.even_iff.mp b.even
  rw [Nat.odd_iff]
  omega

theorem nonaxis (b : Patch P A B p h) (hx : x ∈ B) : fan p x ≠ code p :=
  axis_out (by unfold Trim.figure;rw [←b.eq];exact b.gen) (fun _ hx => b.unit hx)
    b.nz b.off (b.cover hx)

theorem no_axis (b : Patch P A B p h) (hx : x ∈ B) (hc : Through p x y) : y ≠ -x := by
  rintro rfl
  apply b.nonaxis hx
  rw [hc.fan_eq (roots_unit b.pos (b.layer.sub hx)) b.off,code,
    eq_div_iff (by simpa using b.nz)]
  unfold Through at hc
  linear_combination -hc

theorem size_codes (b : Patch P A B p h) :
    (codes (insert p B)).card + (if code p ∈ roots h then 0 else 1) ≤ 2*B.card := by
  have ht := b.total
  rw [card_lines] at ht
  have hs := b.size
  split
  · have := card_le_card b.included;omega
  next hn =>
    have hm : code p ∉ codes (insert p B) := by
      rw [codes_insert b.avoid,b.layer.dirs]
      intro hx
      rcases mem_union.mp hx with h|h
      · obtain ⟨t,ht,he⟩ := mem_image.mp h
        apply hn
        rw [←he,neg_one_mul]
        exact Moving.neg_root b.pos b.even ht
      obtain ⟨x,hx,he⟩ := mem_image.mp h
      exact b.nonaxis hx he
    have hd : code p ∈ codes P := by
      rw [←pole_code b.nz]
      exact code_sub_mem b.minus b.plus (fun e => b.nz (neg_eq_self.mp e))
    have hc := card_le_card (insert_subset hd b.included)
    rw [card_insert_of_notMem hm] at hc
    omega

theorem packet (b : Patch P A B p h) :
    ∃ U ⊆ B, ∃ C ⊆ roots h \ B, (∀ x ∈ U, Touch p x) ∧
      (∀ x ∈ C, ∃ y ∈ B, Through p x y) ∧ U.card ≤ 2 ∧
      (roots h \ B).card + (if code p ∈ roots h then 0 else 1) ≤ U.card+C.card := by
  obtain ⟨T,ht,htc,hd⟩ := b.simple.fan_overlap (mem_insert_self ..) (subset_insert ..) b.avoid
  obtain ⟨U,hU,C,hC,hu,hc,hs,hs'⟩ := charged b.simple (subset_insert ..)
    (mem_insert_self ..) b.off b.pos b.layer ht hd
  rw [b.layer.card b.pos] at htc
  exact ⟨U,hU,C,hC,hu,hc,hs,by have := b.holes;have := b.size_codes;have := b.size;omega⟩

end Patch

end Polar

end Directions
