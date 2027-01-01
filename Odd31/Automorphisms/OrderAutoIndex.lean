/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Automorphisms.OrderAutoSymmetric
public import Odd31.Automorphisms.OrderAutoTripod
public import Odd31.Automorphisms.OrderAutoAxes
public import Odd31.Automorphisms.OrderAutoRows
public import Odd31.FullIndex

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Signed counts and rigidity for the full classification by affine
classes. The indices in this module, like OddKey, start at zero. -/

open Directions.Critical.Symmetry

namespace Symmetry

def sporadicStats := symmetricStats ++ asymmetricStats

theorem finite_results : Results sporadics sporadicStats :=
  symmetric_results.append asymmetric_results

theorem sporadicStats_length : sporadicStats.length=117 := by decide +kernel

theorem finite_profile (i : Fin 117) :
    let t := sporadicStats.get (i.cast sporadicStats_length.symm)
    Profile (OddKey.rep i) t.1 t.2 := by
  have h := List.getElem_of_eq finite_results.numbers
    (show i.val < (sporadics.map stats).length by
      rw [List.length_map,sporadics_length];exact i.isLt)
  rw [List.getElem_map] at h
  exact ⟨finite_results.rigid _ (OddKey.rep_mem i),congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem finite_histogram :
    ([(1,1),(2,0),(2,2),(3,3),(4,4),(5,5),(6,6),(8,8),(10,10)] : List (ℕ × ℕ)).map
      (fun p => (sporadics.map stats).count p) = [2,6,76,4,19,1,7,1,1] := by
  rw [finite_results.numbers]
  decide +kernel

end Symmetry

namespace FamilyKey

def rotations : FamilyKey → ℕ
  | pencil .. => 2
  | cross _ m n _ _ _ => if m=n then 4 else 2
  | rows r m n _ _ => if r=3 ∧ m=1 ∧ n=0 then 4 else 2
  | polygon s _ => 2*s

theorem model_profile (k : FamilyKey) : Profile k.model k.rotations k.rotations := by
  cases k with
  | pencil A h₁ hm hs =>
    have ha : Based A := ⟨h₁,hm⟩
    exact axes_distinct (pencil A h₁ hm hs).model_critical ha based_unit
      (by rw [card_singleton]; omega)
  | cross q m n hq hm hn =>
    by_cases he : m=n
    · subst n
      rw [rotations,ite_eq_left rfl]
      exact axes_same (cross q m m hq hm hn).model_critical (based_powers hq (by omega))
    rw [rotations,ite_eq_right he]
    exact axes_distinct (cross q m n hq hm hn).model_critical (based_powers hq (by omega))
      (based_powers hq (by omega)) (by rwa [powers_card hq,powers_card hq])
  | rows _ _ _ hr hb => exact Symmetry.rows hr hb
  | polygon _ hs => exact Symmetry.polygon hs

end FamilyKey

namespace OddKey

def signedCounts : OddKey → ℕ × ℕ
  | family k => (k.rotations,k.rotations)
  | exception i => sporadicStats.get (i.cast sporadicStats_length.symm)

theorem model_profile (k : OddKey) :
    Profile k.model k.signedCounts.1 k.signedCounts.2 := by
  cases k with
  | family k => exact k.model_profile
  | exception i => exact finite_profile i

theorem Realizes.profile {P : Finset ℂ} {k : OddKey} (hk : k.Realizes P) :
    Profile P k.signedCounts.1 k.signedCounts.2 := by
  obtain ⟨F,hF⟩ := hk
  exact k.model_profile.image (Symmetry.plane hF).inverse.image

end OddKey

theorem odd_order_rigid {P : Finset ℂ} (hp : Critical P) : Symmetry.Rigid P := by
  obtain ⟨_,hk,_⟩ := classification_unique.mp hp
  exact hk.profile.rigid

theorem odd_order_automorphism {P : Finset ℂ} {f : ℂ → ℂ}
    (hp : Critical P) (hf : System.Oriented P P f) :
    ∃! F : PlaneMap, P.image F=P ∧ ∀ x ∈ P, f x=F x :=
  (odd_order_rigid hp).unique hp hf

end Directions.Critical
