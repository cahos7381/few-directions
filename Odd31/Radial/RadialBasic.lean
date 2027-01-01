/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Index.MarkTable
public import Odd31.Even.EvenMarks

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Radial

/-! Intrinsic tests at a marked point. The radial profile lists all signed
multiples of the marked vector that occur in the configuration. The area
moment counts oriented doubled triangle areas to the fourth power. -/

open Atlas.Moment

def ratios (P : Finset ℂ) (o x : ℂ) : Set ℝ := {t | t • (x-o) + o ∈ P}

def area (P : Finset ℂ) (o x : ℂ) : ℝ := ∑ y ∈ P, det (x-o) (y-o) ^ 4

def Agree (P : Finset ℂ) (o x y : ℂ) : Prop :=
  ratios P o x = ratios P o y ∧ area P o x = area P o y

def Separates (P : Finset ℂ) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, Agree P 0 x y → pointOrbit P x = pointOrbit P y

variable {P Q : Finset ℂ} {o x y z : ℂ} {F : PlaneMap}

theorem Agree.symm (h : Agree P o x y) : Agree P o y x := ⟨h.1.symm,h.2.symm⟩

theorem Agree.trans (h : Agree P o x y) (g : Agree P o y z) : Agree P o x z :=
  ⟨h.1.trans g.1,h.2.trans g.2⟩

theorem Agree.refl (P : Finset ℂ) (o x : ℂ) : Agree P o x x := ⟨rfl,rfl⟩

theorem Agree.scale (h : Agree P 0 x y) (t : ℝ) : t • x ∈ P ↔ t • y ∈ P := by
  have he : t ∈ ratios P 0 x ↔ t ∈ ratios P 0 y := by rw [h.1]
  simpa only [ratios,Set.mem_ofPred_eq,sub_zero,add_zero] using he

theorem area_zero (P : Finset ℂ) (x : ℂ) : area P 0 x = Atlas.Marks.quartic P x := by
  simp only [area,Atlas.Marks.quartic,sub_zero]

theorem scaled_area (F : PlaneMap) (P : Finset ℂ) (o x : ℂ) :
    area (P.image F) (F o) (F x) =
      (multiplier F.linear.toAffineEquiv)^4 * area P o x := by
  rw [area,sum_image F.injective.injOn,area,Finset.mul_sum]
  apply sum_congr rfl
  intro y _
  rw [affine_sub,affine_sub]
  have h : F.linear.toAffineEquiv 0 = (0:ℂ) := map_zero F.linear
  rw [←mul_pow,←affine_det h]
  rfl

theorem scaled_ratios (F : PlaneMap) (P : Finset ℂ) (o x : ℂ) :
    ratios (P.image F) (F o) (F x) = ratios P o x := by
  ext t
  have h : t • (F x - F o) + F o = F (t • (x-o) + o) := by
    rw [affine_sub,←map_smul,←sub_add_cancel (F (t • (x-o)+o)) (F o)]
    rw [affine_sub,add_sub_cancel_right]
  change t • (F x-F o) + F o ∈ P.image F ↔ _
  rw [h]
  refine ⟨?_,fun hm => mem_image_of_mem F hm⟩
  intro hm
  obtain ⟨w,hw,he⟩ := mem_image.mp hm
  rw [F.injective he] at hw
  exact hw

theorem Agree.image (h : Agree P o x y) (F : PlaneMap) :
    Agree (P.image F) (F o) (F x) (F y) := by
  simp only [Agree,scaled_ratios,scaled_area,h.1,h.2,and_self]

theorem area_nonneg (P : Finset ℂ) (o x : ℂ) : 0 ≤ area P o x :=
  sum_nonneg fun _ _ => Even.pow_nonneg (by decide : Even 4) _

theorem area_orbit (ho : Balanced P o) (hx : x ∈ P) (hF : P.image F = P) :
    area P o x = area P o (F x) := by
  have he : F o = o := (show Balanced P (F o) from hF ▸ ho.image F).unique ho
  let d := (multiplier F.linear.toAffineEquiv)^4
  have hs (z : ℂ) : area P o (F z) = d * area P o z := by
    simpa only [hF,he] using scaled_area F P o z
  rw [hs]
  by_cases hz : area P o x = 0
  · rw [hz,mul_zero]
  have hp : 0 < ∑ z ∈ P, area P o z :=
    sum_pos' (fun _ _ => area_nonneg ..) ⟨x,hx,lt_of_le_of_ne (area_nonneg ..) (Ne.symm hz)⟩
  have h : (∑ z ∈ P, area P o z) = d * ∑ z ∈ P, area P o z := by
    calc
      _ = ∑ z ∈ P.image F, area P o z := by rw [hF]
      _ = _ := by rw [sum_image F.injective.injOn,Finset.mul_sum];exact sum_congr rfl fun z _ => hs z
  have hd : d = 1 := mul_right_cancel₀ hp.ne' (h.symm.trans (one_mul _).symm)
  rw [hd,one_mul]

theorem from_orbit (ho : Balanced P o) (hx : x ∈ P)
    (h : pointOrbit P x = pointOrbit P y) : Agree P o x y := by
  obtain ⟨F,hF,rfl⟩ := pointOrbit_eq.mp h
  have he : F o = o := (show Balanced P (F o) from hF ▸ ho.image F).unique ho
  refine ⟨?_,area_orbit ho hx hF⟩
  simpa only [he,hF] using (scaled_ratios F P o x).symm

theorem transfer (F : PlaneMap) (hF : P.image F = Q) (ho : Balanced P o)
    (hb : Balanced Q 0) (h : Separates Q) (hx : x ∈ P) (hy : y ∈ P) (he : Agree P o x y) :
    pointOrbit P x = pointOrbit P y := by
  have h₀ : F o = 0 := (show Balanced Q (F o) from hF ▸ ho.image F).unique hb
  have he' := he.image F
  rw [hF,h₀] at he'
  obtain ⟨G,hG,hx'⟩ := pointOrbit_eq.mp
    (h _ (hF ▸ mem_image_of_mem F hx) _ (hF ▸ mem_image_of_mem F hy) he')
  refine pointOrbit_eq.mpr ⟨(F.trans G).trans F.symm,?_,?_⟩
  · change P.image (F.symm ∘ G ∘ F)=P
    rw [←image_image,←image_image,hF,hG,←hF]
    exact image_affine_symm F P
  change F.symm (G (F x))=y
  rw [hx',AffineEquiv.symm_apply_apply]

end Radial

end Directions.Critical
