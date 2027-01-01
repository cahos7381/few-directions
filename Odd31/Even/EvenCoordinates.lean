/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenComplete
public import Atlas31.SporadicFields
public import Critical31.Spokes.CentrexDet

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

open Arithmetic
variable {K : IntermediateField ℚ ℝ}

namespace Completion

theorem independent (h : Completion P a) :
    ∃ x ∈ P, ∃ y ∈ P, det (x-a) (y-a) ≠ 0 := by
  obtain ⟨y,hy⟩ := h.even.nonempty
  have hn (x : ℂ) (hx : x ∈ P) : x ≠ a := fun he => h.1 (he ▸ hx)
  by_contra! hh
  apply h.even.noncol
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a,y-a,?_⟩
  intro x hx
  have hx' := sub_ne_zero.mpr (hn x hx)
  have hy' := sub_ne_zero.mpr (hn y hy)
  obtain ⟨t,ht⟩ := (code_eq_iff hx' hy').mp ((code_eq_iff_det hx' hy').mpr (hh _ hx _ hy))
  exact ⟨t,by rw [vadd_eq_add,ht,sub_add_cancel]⟩

theorem direction (h : Completion P a) (hx : x ∈ P) :
    ∃ p ∈ P, ∃ q ∈ P, ∃ t : ℝ, t • (p-q) = x-a := by
  have hn : x ≠ a := fun he => h.1 (he ▸ hx)
  have hu : code (x-a) ∈ codes P := by
    rw [←h.codes_eq]
    exact code_sub_mem (mem_insert_of_mem hx) (mem_insert_self _ _) hn
  obtain ⟨p,hp,q,hq,hne,he⟩ := mem_codes.mp hu
  exact ⟨p,hp,q,hq,(code_eq_iff (sub_ne_zero.mpr hn) (sub_ne_zero.mpr hne)).mp he.symm⟩

private theorem point_sub (hx : PointOver K x) (hy : PointOver K y) : PointOver K (x-y) := by
  rw [PointOver,sub_re,sub_im]
  exact ⟨K.sub_mem hx.1 hy.1,K.sub_mem hx.2 hy.2⟩

private theorem point_scale (hx : PointOver K x) {t : ℝ} (ht : t ∈ K) : PointOver K (t • x) := by
  rw [PointOver,smul_re,smul_im,smul_eq_mul,smul_eq_mul]
  exact ⟨K.mul_mem ht hx.1,K.mul_mem ht hx.2⟩

/-- The completion point is defined over any real subfield containing the
coordinates of the original points, in their given frame. -/
theorem point_over (h : Completion P a) (hp : ∀ z ∈ P, PointOver K z) : PointOver K a := by
  obtain ⟨x,hx,y,hy,hd⟩ := h.independent
  obtain ⟨p,hp',q,hq,t,ht⟩ := h.direction hx
  obtain ⟨r,hr,s,hs,u,hu⟩ := h.direction hy
  have ha := point_sub (hp _ hp') (hp _ hq)
  have hb := point_sub (hp _ hr) (hp _ hs)
  have hc := point_sub (hp _ hx) (hp _ hy)
  rw [←ht,←hu,det_smul_left,det_smul_right] at hd
  have hn : det (p-q) (r-s) ≠ 0 := fun he => hd (by rw [he,mul_zero,mul_zero])
  have he : det (x-y) (r-s) / det (p-q) (r-s) = t := by
    rw [div_eq_iff hn,show x-y=(x-a)-(y-a) by abel,←ht,←hu,det_sub_left,
      det_smul_left,det_smul_left,det_self,mul_zero,sub_zero]
  have ht' : t ∈ K := he ▸ K.div_mem (hc.det_mem hb) (ha.det_mem hb)
  have hh := point_sub (hp _ hx) (point_scale ha ht')
  rwa [ht,sub_sub_cancel] at hh

theorem coordinates_iff (h : Completion P a) :
    HasCoordinates K (insert a P) ↔ HasCoordinates K P := by
  constructor
  · rintro ⟨F,hF⟩
    exact ⟨F,fun _ hz => hF _ (image_mono F (subset_insert a P) hz)⟩
  rintro ⟨F,hF⟩
  refine ⟨F,?_⟩
  rw [image_insert]
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact (h.image F).point_over hF
  exact hF _ hz

end Completion

end Directions.Critical
