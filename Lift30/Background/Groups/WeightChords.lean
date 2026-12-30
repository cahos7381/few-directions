module

public import Lift30.Background.Groups.WeightCurve

/-!
# Intrinsic parallel families and their endpoint counts
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure

open scoped Classical Pointwise
open Turn Turn.Shapes Turn.Rim Turn.Neck
variable {A : Finset ℂˣ} {P S : Finset ℂ} {F : PlaneMap} {k a b n m N u v w h t : ℕ}

/-- Vertices on chords in a specified unoriented direction. -/
def lineEnds (P : Finset ℂ) (u : ℂ) :=
  P.filter fun x => ∃ y∈P, x≠y ∧ Directions.code (x-y)=u

theorem lineEnds_affine (F : PlaneMap) {u : ℂ} (hu : u∈codes (P.image F)) :
    ∃ v∈codes P, lineEnds (P.image F) u=(lineEnds P v).image F := by
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_codes.mp hu
  obtain ⟨x,hx₀,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy₀,rfl⟩ := mem_image.mp hy
  have hn := ne_of_apply_ne F hne
  refine ⟨_,code_sub_mem hx₀ hy₀ hn,?_⟩
  ext z
  rw [lineEnds,mem_filter,mem_image,mem_image]
  constructor
  · rintro ⟨hz,w,hw,hs,he⟩
    obtain ⟨i,hi,rfl⟩ := hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    have hh := ne_of_apply_ne F hs
    exact ⟨i,mem_filter.mpr ⟨hi,j,hj,hh,(code_affine_iff F hh hn).mp he⟩,rfl⟩
  rintro ⟨i,hi,rfl⟩
  obtain ⟨h,j,hj,hh,he⟩ := mem_filter.mp hi
  exact ⟨⟨_,h,rfl⟩,_,mem_image_of_mem _ hj,F.injective.ne hh,
    (code_affine_iff F hh hn).mpr he⟩

theorem code_units (hu : ∀ p∈coords A, ‖p‖=1) {z : ℂˣ} (hz : z∈restricted A) :
    -(z:ℂ)∈codes (coords A) := by
  obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_restricted.mp hz
  have hx' := mem_coords.mpr hx
  have hy' := mem_coords.mpr hy
  exact mem_codes.mpr ⟨_,hx',_,hy',fun h => hn (Units.ext h),
    code_chord (hu _ hx') (hu _ hy') (fun h => hn (Units.ext h))⟩

theorem endpoints_eq (hu : ∀ p∈coords A, ‖p‖=1) (z : ℂˣ) :
    coords (endpoints A z)=lineEnds (coords A) (-(z:ℂ)) := by
  ext p
  rw [lineEnds,mem_filter,coords,mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨ha,hv,hn⟩ := mem_filter.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_translate_iff.mp hv
    have hx' := mem_coords.mpr ha
    have hy' := mem_coords.mpr hy
    have hh : (x:ℂ)≠y := fun h => hn (by rw [Units.ext h])
    exact ⟨hx',_,hy',hh,code_chord (hu _ hx') (hu _ hy') hh⟩
  rintro ⟨hp,q,hq,hn,he⟩
  rw [code_chord (hu _ hp) (hu _ hq) hn,neg_inj] at he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
  have h : x*y=z := Units.ext he
  subst z
  exact ⟨x,endpoint hx hy (ne_of_apply_ne Units.val hn),rfl⟩

end Pressure

end Directions
