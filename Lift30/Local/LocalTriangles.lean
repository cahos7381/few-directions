module

public import Lift30.Flows.LiftChoices

/-! # Many pairs of comparably long edges at a common vertex

The argument applies both to horizontal distances and to vertical
distances, which need not separate distinct particles. -/

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Classical

namespace Directions.BandGap.Lift

namespace LocalTriangle

def similar (a b : ℝ) : Prop := a ≤ 2*b ∧ b ≤ 2*a

theorem similar_three {E : Type*} [PseudoMetricSpace E] (x y z : E) :
    similar (dist y x) (dist z x) ∨ similar (dist z y) (dist x y) ∨
    similar (dist x z) (dist y z) := by
  have hxy := dist_triangle x z y
  have hyz := dist_triangle y x z
  have hxz := dist_triangle x y z
  rw [dist_comm y x,dist_comm z x,dist_comm z y]
  rw [dist_comm z y] at hxy
  rw [dist_comm y x] at hyz
  by_contra! h
  simp only [similar,not_and,not_le] at h
  rcases h with ⟨h₁,h₂,h₃⟩
  by_cases a : dist x y ≤ 2*dist x z <;>
    by_cases b : dist y z ≤ 2*dist x y <;>
    by_cases c : dist x z ≤ 2*dist y z <;>
    first | linarith | linarith [h₁ a] | linarith [h₂ b] | linarith [h₃ c] |
    linarith [h₁ a,h₂ b,h₃ c]

abbrev Record := ℤ × ℤ × ℤ

def triples (I : Finset ℤ) (B : ℤ → Finset ℤ) : Finset Record :=
  Incidence.chain I fun i => Incidence.chain (I \ B i) fun j => I \ (B i ∪ B j)

def records (I J : Finset ℤ) (R : ℤ → ℤ → ℤ → Prop) : Finset Record :=
  (I ×ˢ J ×ˢ J).filter fun p => R p.1 p.2.1 p.2.2

def Dense (I : Finset ℤ) (B : ℤ → Finset ℤ) (m : ℕ) :=
  m ≤ I.card ∧ ∀ i ∈ I, ∀ j ∈ I, m+(B i).card+(B j).card ≤ I.card

variable {I J : Finset ℤ} {B : ℤ → Finset ℤ} {m : ℕ} {R : ℤ → ℤ → ℤ → Prop}

theorem Dense.many (h : Dense I B m) : m^3 ≤ (triples I B).card := by
  rw [show m^3 = m*(m*m) by ring]
  refine Incidence.chain_lower h.1 fun i hi => Incidence.chain_lower ?_ ?_
  · have hh := h.2 i hi i hi
    have ha : I.card ≤ (I \ B i).card+(B i).card := card_le_card_sdiff_add_card
    omega
  intro j hj
  have hh := h.2 i hi j (mem_sdiff.mp hj).1
  have ha : I.card ≤ (I \ (B i ∪ B j)).card+(B i ∪ B j).card := card_le_card_sdiff_add_card
  have hb := card_union_le (B i) (B j)
  omega

def endpoint (g : Tail.Grid ℤ) (i j : ℤ) : ℤ :=
  if h : ∃ k, i ≠ k ∧ g.hit i k = j then h.choose else i

theorem endpoint_eq (g : Tail.Grid ℤ) {i j : ℤ} (h : i ≠ j) : endpoint g i (g.hit i j) = j := by
  have he : ∃ k, i ≠ k ∧ g.hit i k = g.hit i j := ⟨j,h,rfl⟩
  rw [endpoint,dite_eq_left he]
  exact g.matching he.choose_spec.1 h he.choose_spec.2

def LocalEdge (g : Tail.Grid ℤ) (J : Finset ℤ) (i j : ℤ) := i ≠ j ∧ g.hit i j ∈ J

/-- Counting all three possible orientations costs exactly a factor of three.
No uniform multiplicity assumption on the real crossing times is needed. -/
theorem Dense.count (h : Dense I B m) (g : Tail.Grid ℤ) {E : Type*} [PseudoMetricSpace E]
    (Y : ℤ → E) (G : ℤ → ℤ → Prop)
    (hgood : ∀ i ∈ I, ∀ j ∈ I, j ∉ B i → G i j ∧ G j i)
    (hE : ∀ i j, G i j → LocalEdge g J i j)
    (hR : ∀ i j k, G i j → G i k → similar (dist (Y j) (Y i)) (dist (Y k) (Y i)) →
      R i (g.hit i j) (g.hit i k)) : m^3 ≤ 3 * (records I J R).card := by
  let W := records I J R
  let f : Record → Record := fun a => (a.1,endpoint g a.1 a.2.1,endpoint g a.1 a.2.2)
  let r : Record → Record := fun a => (a.2.2,a.1,a.2.1)
  have hm (i : ℤ) (hi : i ∈ I) (j k : ℤ) (hj : G i j) (hk : G i k)
      (he : similar (dist (Y j) (Y i)) (dist (Y k) (Y i))) :
      (i,j,k) ∈ W.image f := by
    have h₁ := hE _ _ hj
    have h₂ := hE _ _ hk
    refine mem_image.mpr ⟨(i,g.hit i j,g.hit i k),mem_filter.mpr
      ⟨mem_product.mpr ⟨hi,mem_product.mpr ⟨h₁.2,h₂.2⟩⟩,hR i j k hj hk he⟩,?_⟩
    simp only [f,endpoint_eq g h₁.1,endpoint_eq g h₂.1]
  have hc : triples I B ⊆ W.image f ∪ (W.image f).image r ∪ (W.image f).image (r ∘ r) := by
    rintro ⟨i,j,k⟩ ht
    obtain ⟨hi,ht⟩ := Incidence.chain_mem.mp ht
    obtain ⟨hj',hk'⟩ := Incidence.chain_mem.mp ht
    obtain ⟨hj,hij⟩ := Finset.mem_sdiff.mp hj'
    obtain ⟨hk,hk'⟩ := Finset.mem_sdiff.mp hk'
    obtain ⟨hik,hjk⟩ := not_or.mp (mt Finset.mem_union.mpr hk')
    have ha := hgood _ hi _ hj hij
    have hb := hgood _ hi _ hk hik
    have hd := hgood _ hj _ hk hjk
    rcases similar_three (Y i) (Y j) (Y k) with hx|hx|hx
    · exact mem_union_left _ (mem_union_left _ (hm i hi j k ha.1 hb.1 hx))
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨(j,k,i),hm j hj k i hd.1 ha.2 hx,rfl⟩))
    exact mem_union_right _ (mem_image.mpr ⟨(k,i,j),hm k hk i j hb.2 hd.2 hx,rfl⟩)
  refine h.many.trans ((card_le_card hc).trans ((card_union_le ..).trans ?_))
  have he : (W.image f).card ≤ W.card := card_image_le
  have ha := (card_image_le (f := r) (s := W.image f)).trans he
  have hb := (card_image_le (f := r ∘ r) (s := W.image f)).trans he
  have hd := card_union_le (W.image f) ((W.image f).image r)
  change _ ≤ 3*W.card
  omega

end LocalTriangle
end Directions.BandGap.Lift
