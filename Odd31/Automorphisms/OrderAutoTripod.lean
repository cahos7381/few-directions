/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Automorphisms.OrderAutoAsym
public import Odd31.Automorphisms.OrderAutoMirror

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Symmetry

open Atlas Directions.Critical.System OrderTypes

/-! The cubic tripod and the golden tripod have the same ordinary order
type. Three linear rotations and one reflection suffice to transfer
rigidity because we know the positive group order is three. -/

open Complex ShortAsym

namespace TripodGroup
open Tripod

def spin := changeAxes 0 1 (-1) (-1) 0 0 (by norm_num)
def mirror := changeAxes 1 1 0 (-1) 0 0 (by norm_num)

variable {F : PlaneMap} {k : ℤ}

theorem preserve (q t : ℝ) (hz : F 0=0) (hd : signReal (det (F 1) (F I))=k)
    (ha : ∀ x ∈ axes, F x ∈ axes) : Signed (shape q t) (shape q t) F k := by
  apply matrix hz hd
  intro z hz'
  rcases mem_shape.mp hz' with rfl|⟨x,hx,a,ha',rfl⟩
  · rw [hz]
    exact shape_zero
  have he : F (a • x) = a • F x := by
    rw [affine_linear F (a • x),affine_linear F x,hz,map_smul,add_zero,add_zero]
  rw [he]
  exact shape_smul (ha _ hx) ha'

theorem spins (q t : ℝ) : Signed (shape q t) (shape q t) spin 1 := by
  apply preserve
  · apply Complex.ext <;> simp [spin]
  · norm_num [spin,det,signReal]
  intro x hx
  rcases axes_cases hx with rfl|rfl|rfl <;> norm_num [spin,axes,Complex.ext_iff]

theorem mirrors (q t : ℝ) : Signed (shape q t) (shape q t) mirror (-1) := by
  apply preserve
  · apply Complex.ext <;> simp [mirror]
  · norm_num [mirror,det,signReal]
  intro x hx
  rcases axes_cases hx with rfl|rfl|rfl <;> norm_num [mirror,axes,Complex.ext_iff]

theorem contains (q t : ℝ) : 1 ∈ shape q t :=
  mem_shape.mpr (Or.inr ⟨_,axes_one,1,coeff_one,(one_smul ..).symm⟩)

theorem sends (q t : ℝ) (x : ℂ) (hx : x ∈ axes) :
    ∃ F : PlaneMap, Signed (shape q t) (shape q t) F 1 ∧ F 1=x := by
  rcases axes_cases hx with rfl|rfl|rfl
  · exact ⟨_,first _,rfl⟩
  · exact ⟨_,spins q t,by norm_num [spin,Complex.ext_iff]⟩
  have ht := (spins q t).comp (spins q t)
  rw [one_mul] at ht
  exact ⟨spin.trans spin,ht,by norm_num [spin,Complex.ext_iff]⟩

end TripodGroup

theorem asym_profile6 : Profile (Tripod.shape (h*h) h) 3 3 := by
  have hc : count (Tripod.shape (h*h) h) 1 ≤ Tripod.axes.card := by
    rw [←count_same order_tripods,asym_profile5.rotations,Tripod.axes_card]
  have hp := TripodGroup.contains (h*h) h
  have ha := answer_of_bound hp hc (TripodGroup.sends (h*h) h)
  have he := ha.profile (TripodGroup.mirrors (h*h) h) cubic.2.2.critical
    (Check.tripod_balanced cubic.2.2) hp one_ne_zero
  rwa [Tripod.axes_card] at he

def asymmetricStats : List (ℕ × ℕ) := [(3,3),(1,1),(1,1),(5,5),(3,3),(3,3),(3,3)]

theorem asymmetric_results : Results asymmetric asymmetricStats := by
  constructor
  · intro P hp
    simp only [asymmetric,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact asym_profile1.rigid
    · exact asym_profile2.rigid
    · exact asym_profile3.rigid
    · exact asym_profile4.rigid
    · exact asym_profile5.rigid
    · exact asym_profile6.rigid
    exact asym_profile7.rigid
  simp only [asymmetric,asymmetricStats,List.map_cons,List.map_nil,asym_profile1.stats_eq,
    asym_profile2.stats_eq,asym_profile3.stats_eq,asym_profile4.stats_eq,asym_profile5.stats_eq,
    asym_profile6.stats_eq,asym_profile7.stats_eq]

end Symmetry

end Directions.Critical
