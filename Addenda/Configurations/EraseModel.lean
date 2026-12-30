module

public import Addenda.Configurations.EraseLoss

/-!
# Punctured regular polygons with a valid pair of opposite poles
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical
open Trim LinearBound

namespace Triple
namespace Deletion

variable {h i j k l n m d e f : ℕ} {z x y p u v w a b c t : ℂ}
variable {O A B X Y U : Finset ℂ} {S T : Finset (Finset ℂ)}

def puncture (h : ℕ) (u t : ℂ) := figure ((roots h).erase t) u

variable (hv : Twin.Valid h u) (hh : 8 ≤ h)
include hv hh

theorem grid : Grid (Twin.config h u) (roots h) u h :=
  ⟨figure_pair (fun _ hx => roots_unit hv.pos hx) hv.general hv.nz hv.off,
   by rw [card_roots hv.pos];omega,hv.pos,hv.even,Subset.refl _,hv.axis⟩

theorem equation (hx : t ∈ roots h) :
    count (puncture h u t) 6 + loss h (scale (code u) t) = value h := by
  rw [←twin_value hv (by omega)]
  exact (total_loss (grid hv hh) hx hh).symm

theorem model (hx : t ∈ roots h) :
    (puncture h u t).card = h+1 ∧ General (puncture h u t) ∧
    (lines (puncture h u t)).card + 4 = 2*(h+1) ∧
    twoAway (puncture h u t) ∧ OnConic ((roots h).erase t) ∧
    count (puncture h u t) 5 + 6*count (puncture h u t) 6 + (h-1).choose 5 = (h+1).choose 5 ∧
    count (puncture h u t) 6 = result h (scale (code u) t) := by
  have hr : (roots h).erase t ⊆ roots h := erase_subset ..
  have h₁ : ((roots h).erase t).card = h-1 := by rw [card_erase_of_mem hx,card_roots hv.pos]
  have hu : Phase.UnitSet ((roots h).erase t) := fun _ he => roots_unit hv.pos (hr he)
  have hg : General (figure ((roots h).erase t) u) :=
    hv.general.mono (insert_subset_insert _ (insert_subset_insert _ hr))
  obtain ⟨he,hi,_⟩ := figures hu (by omega) hg hv.nz hv.off
  have hs := size hu hv.nz hv.off
  have hq := ((figure_pair hu hg hv.nz hv.off).full (by omega) (figure_out hu hv.off)).curve
  have h₂ := (Trace.restore hv.pos hv.even hr (by omega)).1
  have ha := OneLayer.of_dense hv.pos hr (by omega)
  have ht := Trim.lost (by omega) hv.even ha hv.nz hv.off hv.general (by rw [h₂,sdiff_self];simp)
  simp [h₂] at ht
  have hd := hv.direction_count
  rw [hv.card] at hd
  have h₃ := equation hv hh hx
  unfold puncture at h₃ ⊢
  unfold result
  rw [h₁,show h-1+2=h+1 by omega] at hi
  exact ⟨by omega,hg,by omega,he,hq,hi,by omega⟩

end Deletion
end Triple

end Trace

end Directions
