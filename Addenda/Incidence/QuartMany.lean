module

public import Addenda.Incidence.QuartSeat

/-!
# Counting the classes from independent quadrangles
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

theorem codes_two (hh : 40 < h) (hv : Even h) :
    (genericSets h).card ≤ 2*(images h).card := by
  have hs (q) (hq : q ∈ images h) :
      ((genericSets h).filter fun X => code (axis X) = q).card ≤ 2 := by
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hq
    obtain ⟨hy,hg⟩ := mem_filter.mp hy
    rw [←exact_two hh hv (mem_powersetCard.mp hy).1 hg]
    apply card_le_card
    intro X hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨hx,hX⟩ := mem_filter.mp hx
    have hn := (marked hX (by omega : 0<h) (mem_powersetCard.mp hx).1).1
    exact mem_filter.mpr ⟨hx,hn,he⟩
  exact card_le_mul_card_image_of_maps_to
    (fun X (hx : X ∈ genericSets h) => show code (axis X) ∈ images h from mem_image_of_mem _ hx)
    _ hs

theorem image_one (hh : 40 < h) (hv : Even h) (hp : p ∈ images h) :
    atOne p ≠ 0 ∧ Touch (atOne p) 1 ∧ ‖atOne p‖ ≠ 1 ∧ code (atOne p) = p ∧
    seat h p ∈ Spectrum.classes (h+2) 4 (target h) := by
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hp
  obtain ⟨hy,hg⟩ := mem_filter.mp hy
  have hs := (mem_powersetCard.mp hy).1
  obtain ⟨hn,hp,_,hb,_,hu⟩ := direction_six_generic hh hv hs hg
  have h₀ : 0 < h := by omega
  have ht : (1:ℂ) ∈ available h (axis Y) := by
    rw [available,hb,sdiff_empty]
    exact one_mem_roots h₀
  obtain ⟨hc,hd,he⟩ := tangent h₀ hv hn hp (one_mem_roots h₀)
  have hz := norm_pos_iff.mp (zero_lt_one.trans he)
  have ha := hu (mem_image_of_mem _ ht)
  rw [seat,←hc,place hz hd]
  exact ⟨hz,hd,he.ne',rfl,ha⟩

theorem image_bound (hh : 40 < h) (hv : Even h) : (images h).card ≤ 2*(examples h).card := by
  apply card_le_mul_card_image_of_maps_to
    (fun q (hq : q ∈ images h) => show seat h q ∈ examples h from mem_image_of_mem _ hq)
  intro D hD
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hD
  obtain ⟨hn,hs,_,hc,_⟩ := image_one hh hv hq
  refine le_trans (card_le_card ?_) (card_le_two (a:=q) (b:=conj q))
  intro p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨hv,ht,ho,hv',_⟩ := image_one hh hv hp
  rw [mem_insert,mem_singleton,←hc,←hv']
  exact same_seat (h:=h) (by omega) hv hn ht hs ho (by rwa [hv',hc])

theorem many_classes (hh : 40 < h) (hv : Even h) :
    (examples h : Set (Set (Finset ℂ))) ⊆ Spectrum.classes (h+2) 4 (target h) ∧
    h.choose 4 ≤ 4*(examples h).card + h.choose 3*cost h := by
  refine ⟨?_,?_⟩
  · intro D hD
    obtain ⟨_,hp,rfl⟩ := mem_image.mp hD
    exact (image_one hh hv hp).2.2.2.2
  have := lower (by omega : 0<h)
  have := codes_two hh hv
  have := image_bound hh hv
  omega

end Quartic

end Trace

end Directions
