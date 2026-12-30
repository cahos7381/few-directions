module

public import Addenda.Counting.CensusMark

/-!
# The half-turn and reflection account for all repetitions at fixed radius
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

namespace Census
variable {r s l' : ℕ} {P Q : Finset ℂ} {D : Set (Finset ℂ)}

def classesAt (h r m : ℕ) :=
  (fiber h (Twin.pole h r) m).image (Twin.deletion h (Twin.pole h r))

theorem puncture_eq (hv : Twin.Valid h u) (hx : x ∈ roots h) :
    puncture h u x = (Twin.config h u).erase x := by
  have hk := hv.kept hx
  rw [Twin.config,erase_insert_of_ne (mem_erase.mp hk.2).1,erase_insert_of_ne (mem_erase.mp hk.1).1]
  rfl

theorem same (hu : Twin.Valid h u) (hv : Twin.Valid h v) (hx : x ∈ roots h) (hy : y ∈ roots h)
    (he : Twin.deletion h u x = Twin.deletion h v y) :
    count (puncture h u x) 6 = count (puncture h v y) 6 := by
  obtain ⟨F,hF⟩ := affineClass_eq_iff.mp he
  rw [puncture_eq hu hx,puncture_eq hv hy,←hF,count_affine]

theorem stable (hv : Twin.Valid h u) (hh : 8 ≤ h) (hx : x ∈ fiber h u m) :
    Twin.orbit u x ⊆ fiber h u m := by
  obtain ⟨hx,hs⟩ := mem_filter.mp hx
  intro y hy
  have hr := hv.orbit_sub hx hy
  exact mem_filter.mpr ⟨hr,(same hv hv hx hr ((hv.deletion_iff hh hx).mpr hy)).symm.trans hs⟩

theorem at_radius (a : Twin.Admissible h r) (hh : 8 ≤ h) (m : ℕ) :
    2*(classesAt h r m).card = mass h m + bump h m := by
  have he := a.orbit_count (D := fiber h (Twin.pole h r) m) hh (filter_subset ..)
    (fun _ hx => stable a.valid hh hx)
  rw [vertex_count a.valid hh,perp a hh] at he
  unfold classesAt
  omega

theorem distinct (a : Twin.Admissible h r) (b : Twin.Admissible h s)
    (hx : x ∈ roots h) (hy : y ∈ roots h)
    (he : Twin.deletion h (Twin.pole h r) x = Twin.deletion h (Twin.pole h s) y) :
    r = s := by
  obtain ⟨F,hF⟩ := affineClass_eq_iff.mp he
  have hc := card_inner_image F ((Twin.config h (Twin.pole h r)).erase x)
  rw [hF,b.valid.erase_eq hy,a.valid.erase_eq hx] at hc
  exact (a.slot_of_size hx rfl).1.trans (b.slot_of_size hy hc).1.symm

end Census
end Deletion
end Triple

end Trace

end Directions
