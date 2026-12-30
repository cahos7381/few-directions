module

public import Lift30.Background.Orders.SharedPrices

/-!
# The two orbits of vertices when their phases do not match
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open LinearBound Third Trim

variable {P Q A B I U : Finset ℂ} {p q x u v : ℂ} {n D h : ℕ}

local notation "C₀" => (fun z : ℂ => ‖z‖ = 1)

theorem Near.missing (a : Near P Q A B n D C₀) (hx : x ∈ P \ A) :
    x ∈ (P ∪ Q) \ (A ∪ B) := by
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨mem_union_left _ hx,fun he => hx' ?_⟩
  rw [a.trace]
  exact mem_inter.mpr ⟨hx,he⟩

theorem Near.separate (a : Near P Q A B n D C₀) (l : Layers A B h u v)
    (he : u^h ≠ (-v)^h) :
    Even h ∧ 0 ∉ P ∪ Q ∧ Disjoint P Q ∧ SymmetricAtZero (P \ A) := by
  have hh : Even h := by
    rcases Nat.even_or_odd h with hh|hh
    · exact hh
    exact (he (a.odd_phase l hh)).elim
  have hz : 0 ∉ P ∪ Q := fun ht => he (a.at_zero l ht)
  refine ⟨hh,hz,?_,?_⟩
  · apply disjoint_left.mpr
    intro p hp hq
    have h₀ : p ≠ 0 := fun h => hz (mem_union_left _ (h ▸ hp))
    exact he ((a.shared l hp hq h₀).trans (hh.neg_pow v).symm)
  intro p hp
  have hx := a.missing hp
  have hy := a.paired hz p hx
  obtain ⟨hp,_⟩ := mem_sdiff.mp hp
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hy
  rcases mem_union.mp hm with hm|hm
  · exact mem_sdiff.mpr ⟨hm,fun h => hn (mem_union_left _ h)⟩
  exact (he (a.opposed l hp hm (fun h => hz (mem_union_left _ (h ▸ hp)))
    (a.main.offCurve p hx))).elim

theorem Layers.both (l : Layers A B h u v) (hh : Even h) : Arc (Trim.both A) h := by
  refine ⟨l.pos,u,l.unit,?_⟩
  intro x hx
  rcases mem_both.mp hx with hx|hx
  · exact l.left hx
  rw [mem_layer l.pos (unit_ne l.unit),←hh.neg_pow,l.pow hx]

theorem Near.solo (a : Near P Q A B n D C₀) (l : Layers A B h u v)
    (he : u^h ≠ (-v)^h) (hp : p ∈ P \ A) :
    domain P Q A B p = both B := by
  obtain ⟨_,_,hd,hf⟩ := a.separate l he
  have hn := (mem_sdiff.mp (hf p hp)).1
  have ht := (mem_sdiff.mp hp).1
  have hw := disjoint_left.mp hd ht
  have hw' := disjoint_left.mp hd hn
  ext x
  simp [domain_mem,mem_both,ht,hn,hw,hw']

theorem Near.solo_arc (a : Near P Q A B n D C₀) (l : Layers A B h u v)
    (he : u^h ≠ (-v)^h) (hp : p ∈ (P ∪ Q) \ (A ∪ B)) :
    Arc (domain P Q A B p) h := by
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hp
  have hh := (a.separate l he).1
  rcases mem_union.mp hm with hm|hm
  · rw [a.solo l he (mem_sdiff.mpr ⟨hm,fun ht => hn (mem_union_left _ ht)⟩)]
    exact l.swap.both hh
  rw [←domain_swap,a.swap.solo l.swap (fun ht => he (opposite_flip ht))
    (mem_sdiff.mpr ⟨hm,fun ht => hn (mem_union_right _ ht)⟩)]
  exact l.both hh

theorem Near.tariff (a : Near P Q A B n D C₀) (l : Layers A B h 1 v)
    (i : Poles (P ∪ Q) (A ∪ B) I D) :
    price P Q A B I h ≤ (crossCodes P Q).card + 8*(D-1) + 28*(D-1)^2 := by
  by_cases he : (1:ℂ)^h = (-v)^h
  · have := a.lower (l.align he) i
    omega
  have f (p) (hp : p ∈ I) := a.solo_arc l he (mem_erase.mp (i.sub hp)).2
  have z (p) (hp : p ∈ I) := (a.info i hp).2
  have hb := allowance (domain P Q A B) 18 18 28 i.inj
    (fun p hp => (f p hp).lower (z p hp).1 (z p hp).2)
    (fun p hp => (f p hp).old l.old (z p hp).1 (z p hp).2)
    (fun p hp q hq => (f p hp).matches (f q hq) (z p hp).1 (z p hp).2 (z q hq).1 (z q hq).2)
  have hs : crossCodes A B ∪ I.biUnion (fun p => (domain P Q A B p).image (fan p)) ⊆
      crossCodes P Q := by
    refine union_subset (part a.left a.swap.left) ?_
    intro x hx
    obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
    exact a.seen (a.info i hp).2.2 hx
  rw [l.length,i.count] at hb
  have := card_le_card hs
  unfold price
  omega

end Duo

end Directions
