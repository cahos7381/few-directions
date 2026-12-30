module

public import Lift30.Background.Structure.PolarOrder

/-!
# Two deletion models for the exceptional boundary
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Polar

open Chord Solo Trim

variable {P A : Finset ℂ} {p x y u v : ℂ} {h : ℕ}

def cut (h : ℕ) (x y : ℂ) := roots h \ {x,-y}
def model (h : ℕ) (p x y : ℂ) := Trim.figure (cut h x y) p

theorem mem_cut : u ∈ cut h x y ↔ u ∈ roots h ∧ u ≠ x ∧ u ≠ -y := by
  simp [cut]

/-- The axis is new. There is a single contact and just one secant,
with endpoints x and y. -/
structure One (h : ℕ) (p x y : ℂ) : Prop where
  axis : code p ∉ roots h
  tangent : ∃ t ∈ roots h, Touch p t
  secant : Through p x y
  only : ∀ u ∈ roots h, ∀ v ∈ roots h, Through p u v → u ≠ v →
    (u = x ∧ v = y) ∨ (u = y ∧ v = x)

theorem One.swap (o : One h p x y) : One h p y x :=
  ⟨o.axis,o.tangent,o.secant.swap,fun _ hu _ hv hc hn => (o.only _ hu _ hv hc hn).symm⟩

/-- The two deleted points are x and -y. -/
structure Frame (h : ℕ) (p x y : ℂ) : Prop extends External h p where
  large : 40 < h
  even : Even h
  left : x ∈ roots h
  right : y ∈ roots h
  diff : x ≠ y
  separate : x ≠ -y
  kind : Twin.Valid h p ∨ One h p x y

namespace Scene

theorem one (a : Scene P A p h) (ha : code p ∉ roots h) :
    ∃ x ∈ roots h, ∃ y ∈ roots h, x ≠ y ∧ x ≠ -y ∧ One h p x y := by
  have h₁ := a.new_side ha
  have h₂ := a.order
  obtain ⟨x,he⟩ := card_eq_one.mp (show (lateral h p).card = 1 by omega)
  have h : x ∈ lateral h p := by rw [he];simp
  obtain ⟨hh,hn⟩ := mem_filter.mp h
  obtain ⟨hx,_,hy⟩ := mem_heads.mp hh
  have hc := through_partner (roots_unit a.pos hx) a.off
  refine ⟨_,hx,_,hy,a.external.different hh,fun e => hn (neg_eq_iff_eq_neg.mp e.symm),
    ha,a.tangent,hc,?_⟩
  intro u hu v hv ht hne
  have hs := mem_side a.external hu hv ht hne (a.no_diameter a.order hu ht)
  rw [he,mem_singleton,mem_singleton] at hs
  rcases hs with rfl|rfl
  · exact Or.inl ⟨rfl,(ht.partner_eq (roots_unit a.pos hu) a.off).symm⟩
  exact Or.inr ⟨(ht.swap.partner_eq (roots_unit a.pos hv) a.off).symm,rfl⟩

theorem new_frame (a : Scene P A p h) (hx : x ∈ roots h) (hy : y ∈ roots h)
    (hn : x ≠ y) (hs : x ≠ -y) (o : One h p x y) (hm : x ∉ A) :
    Frame h p x y ∧ A = cut h x y := by
  have ht : -x ∈ A := (mem_both.mp (show x ∈ both A by rwa [a.cover a.order])).resolve_left hm
  have hu := a.one_missing hx hy o.secant hn ht
  have hd : ({x,-y} : Finset ℂ) ⊆ roots h \ A :=
    insert_subset (mem_sdiff.mpr ⟨hx,hm⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨Moving.neg_root a.pos a.even hy,hu⟩))
  have he := eq_of_subset_of_card_le hd (by rw [a.two,card_pair hs])
  exact ⟨⟨a.external,a.large,a.even,hx,hy,hn,hs,Or.inr o⟩,
    by rw [cut,he,Finset.sdiff_sdiff_eq_self a.poly.sub]⟩

theorem frame (a : Scene P A p h) : ∃ x y, Frame h p x y ∧ A = cut h x y := by
  by_cases ha : code p ∈ roots h
  · obtain ⟨x,z,hs,he⟩ := card_eq_two.mp a.two
    obtain ⟨hx,hm⟩ := mem_sdiff.mp (show x ∈ roots h \ A by rw [he];simp)
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp (show z ∈ roots h \ A by rw [he];simp)
    have hn : x ≠ -z := by
      intro e
      have h : -x ∈ A := (mem_both.mp (show x ∈ both A by rwa [a.cover a.order])).resolve_left hm
      exact hz' (by rwa [e,neg_neg] at h)
    exact ⟨x,-z,⟨a.external,a.large,a.even,hx,Moving.neg_root a.pos a.even hz,hn,by rwa [neg_neg],
      Or.inl (a.old_valid ha)⟩,by rw [cut,neg_neg,←he,Finset.sdiff_sdiff_eq_self a.poly.sub]⟩
  obtain ⟨x,hx,y,hy,hn,hs,o⟩ := a.one ha
  by_cases hm : x ∈ A
  · have ht : y ∉ A := fun hy' =>
      o.secant.forbidden a.gen a.plus (a.sub hm) (a.sub hy') (a.unit hm) (a.unit hy') a.off hn
    exact ⟨_,_,a.new_frame hy hx hn.symm (fun e => hs (neg_eq_iff_eq_neg.mp e.symm)) o.swap ht⟩
  exact ⟨_,_,a.new_frame hx hy hn hs o hm⟩

end Scene

end Polar

end Directions
