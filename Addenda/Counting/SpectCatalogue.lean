module

public import Addenda.Counting.SpectIdentify

/-!
# All other classes occur on an explicit finite list
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical
open Cardinal

namespace Spectrum

variable {O P A B X : Finset ℂ} {D : Set (Finset ℂ)} {h n m k j d r : ℕ}
variable {p q u v x y z t w : ℂ}

def catalogue (n : ℕ) := (range (n+19)).biUnion fun h =>
  ((Polar.poles h ∪ special h) ×ˢ (roots h).powerset).image
    fun t => affineClass (figure t.2 t.1)

theorem full_cases (a : Hidden.Pair P (roots h) p h) (hm : (lines P).card+d=2*P.card)
    (hd : 3 ≤ d) :
    count P 6 ∈ allowed h d ∨ p ∈ Polar.poles h ∪ special h := by
  have hs := shares a hm
  by_cases ho : code p ∈ roots h
  · rw [ite_eq_left ho] at hs
    by_cases he : d=4
    · left
      rw [value_old a ho,allowed,ite_eq_left he]
      simp [highLow]
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Polar.shared h p (roots h)).card by omega)
    exact Or.inr (mem_union_left _ (forced_old a ho hx))
  rw [ite_eq_right ho] at hs
  by_cases hk : d=3
  · left
    rw [allowed,ite_eq_right (by omega : d ≠ 4),ite_eq_left hk]
    exact listed a ho
  by_cases he : d=4
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Polar.shared h p (roots h)).card by omega)
    rcases forced_new a ho hx with hv|hv
    · left
      rw [hv,allowed,ite_eq_left he]
      simp [highLow]
    exact Or.inr (mem_union_right _ hv)
  exact Or.inr (mem_union_left _ (forced_twice a (by omega)))

theorem list_cases (a : Hidden.Pair P A p h) (hm : (lines P).card+d=2*P.card) (hd : 3 ≤ d) :
    (Even P.card ∧ count P 6 ∈ allowed (P.card-2) d) ∨ affineClass P ∈ catalogue P.card := by
  have hc := a.card
  have hb := budget a (by omega)
  have hl : h < P.card+19 := by omega
  have hm' (hp : p ∈ Polar.poles h ∪ special h) : affineClass P ∈ catalogue P.card :=
    mem_biUnion.mpr ⟨h,mem_range.mpr hl,mem_image.mpr ⟨(p,A),
      mem_product.mpr ⟨hp,mem_powerset.mpr a.poly.sub⟩,congrArg affineClass a.eq.symm⟩⟩
  by_cases ha : A=roots h
  · subst A
    rw [card_roots a.pos] at hc
    rcases full_cases a hm hd with h|h
    · exact Or.inl ⟨by rw [Nat.even_iff];have := Nat.even_iff.mp a.even;omega,by rwa [hc,Nat.add_sub_cancel]⟩
    exact Or.inr (hm' h)
  exact Or.inr (hm' (mem_union_left _ (determined a (by omega) ha)))


theorem exhaustive (hn : 55002 ≤ n) (hd : 3 ≤ d) (hD : D ∈ classes n d m) :
    (Even n ∧ m ∈ allowed (n-2) d) ∨ D ∈ catalogue n := by
  obtain ⟨P,A,rfl,hg,hm,hs,hq,hc,he,rfl,rfl⟩ := hD
  obtain ⟨F,B,p,h,a⟩ := Trace.normalize he hg hs hq hc.le hn (by omega)
  have hr := list_cases a (d := d) (by rwa [card_lines_affine,card_image_of_injective _ F.injective]) hd
  rwa [card_image_of_injective _ F.injective,count_affine,←affineClass_eq_iff.mpr
    (show ∃ G : PlaneMap, P.image G = P.image F from ⟨F,rfl⟩)] at hr

theorem finite (hn : 55002 ≤ n) (hd : 3 ≤ d) (ht : ¬(Even n ∧ m ∈ allowed (n-2) d)) :
    (classes n d m).Finite := by
  exact (finite_toSet (catalogue n)).subset fun _ hx => (exhaustive hn hd hx).resolve_left ht

end Spectrum

end Trace

end Directions
