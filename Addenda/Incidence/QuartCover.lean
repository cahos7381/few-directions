module

public import Addenda.Incidence.QuartCharge

/-!
# Encoding the gap set with at most one additional opposite pair
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Quartic

open Generic Tangencies Spectrum
variable {P O A B X Y Z U : Finset ℂ} {n h k d m j : ℕ} {p q r u v w x y z t : ℂ}
variable {e f : ℂ → ℤ} {F T : Finset (Finset ℂ)} {D : Set (Finset ℂ)}
open Chord

namespace Gaps

variable (a : Gaps P A p h U B)
include a

theorem marked_mem : B ⊆ boundedSites h p := by
  have b := a.pair
  rw [boundedSites,ite_eq_left (show (sites h p).card ≤ 18 from Polar.all_bound b.pos b.nz b.off)]
  intro x hx
  obtain ⟨y,hy,he⟩ := a.chords x hx
  have hr := (mem_sdiff.mp (a.holes hx)).1
  exact mem_filter.mpr ⟨hr,by rw [he.partner_eq (roots_unit b.pos hr) b.off];exact b.poly.sub hy⟩

theorem opposite (hx : x ∈ roots h \ A) : -x ∈ roots h \ A := by
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨Moving.neg_root a.pair.pos a.pair.even hx,
    fun he => hn (by simpa using a.symm _ he)⟩

theorem encode {E : Finset ℂ} (hs : E ⊆ insert t (boundedSites h p))
    (hh : E ⊆ roots h \ A) (hc : roots h \ A ⊆ both E) :
    affineClass P ∈ layouts h p t := by
  have hd : both E = roots h \ A := by
    apply Subset.antisymm _ hc
    intro x hx
    rcases mem_both.mp hx with hx | hx
    · exact hh hx
    simpa using a.opposite (hh hx)
  have he : roots h \ (roots h \ A) = A := by
    ext x
    simp only [mem_sdiff]
    exact ⟨fun ⟨hx,hn⟩ => by_contra fun e => hn ⟨hx,e⟩,
      fun hx => ⟨a.pair.poly.sub hx,fun h => h.2 hx⟩⟩
  refine mem_image.mpr ⟨_,mem_powerset.mpr hs,?_⟩
  rw [hd,he]
  exact congrArg affineClass a.pair.eq.symm

theorem exact_layout (he : B=roots h \ A) : affineClass P ∈ layouts h p 0 :=
  a.encode (a.marked_mem.trans (subset_insert ..)) a.holes (by rw [←he];exact subset_union_left)

theorem few_left : ((roots h \ A) \ B).card ≤ 2 := by
  rw [card_sdiff_of_subset a.holes]
  have := a.few
  have := a.count
  omega

theorem layout : ∃ t ∈ roots h, affineClass P ∈ layouts h p t := by
  let R := (roots h \ A) \ B
  by_cases ht : ∃ x ∈ R, -x ∈ R
  · obtain ⟨x,hx,hf⟩ := ht
    have hxr := (mem_sdiff.mp (mem_sdiff.mp hx).1).1
    have hm : x ≠ -x := fun he => unit_ne (roots_unit a.pair.pos hxr) (neg_eq_self.mp he.symm)
    have hu : ({x,-x} : Finset ℂ) ⊆ R := insert_subset hx (singleton_subset_iff.mpr hf)
    have he : R = {x,-x} := (eq_of_subset_of_card_le hu (by rw [card_pair hm];exact a.few_left)).symm
    refine ⟨x,hxr,a.encode (insert_subset_insert x a.marked_mem)
      (insert_subset (mem_sdiff.mp hx).1 a.holes) ?_⟩
    intro y hy
    by_cases hh : y∈B
    · exact mem_both.mpr (Or.inl (mem_insert_of_mem hh))
    have hv : y ∈ R := mem_sdiff.mpr ⟨hy,hh⟩
    rw [he,mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [mem_both]
  refine ⟨1,one_mem_roots a.pair.pos,a.encode (a.marked_mem.trans (subset_insert ..)) a.holes ?_⟩
  intro x hx
  rw [mem_both]
  by_contra! hn
  exact ht ⟨x,mem_sdiff.mpr ⟨hx,hn.1⟩,mem_sdiff.mpr ⟨a.opposite hx,hn.2⟩⟩

end Gaps

end Quartic

end Trace

end Directions
