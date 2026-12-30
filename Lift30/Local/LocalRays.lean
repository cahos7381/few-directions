/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalLeader
/-!
# Homogeneous directions and their measurable representatives
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Function
open scoped Classical

namespace Directions.BandGap.Lift.Projective

open Rank
open _root_.Lift30 (crossRatio)

variable {K : IntermediateField ℚ ℝ} {p p' : Profile} {i j s : ℤ}

def cut (K : IntermediateField ℚ ℝ) (x : ℝ) : K :=
  ⟨if x ∈ K then x else 0,by split <;> simp_all⟩

def sectionAt (K : IntermediateField ℚ ℝ) (a b c t : ℝ) : K × K :=
  if t = b then (0,1) else (1,cut K (crossRatio t c a b))

def frame (p : Profile) (s : ℤ) : Matrix ℝ :=
  let z := anchor (leader p) s
  chart (p.T z.1) (p.T z.2.1) (p.T z.2.2)

def dir (K : IntermediateField ℚ ℝ) (p : Profile) (j : ℤ) : K × K :=
  let z := anchor (leader p) 0
  sectionAt K (p.T z.1) (p.T z.2.1) (p.T z.2.2) (p.T (fill (active p) j))

theorem dir_ne (K : IntermediateField ℚ ℝ) (p : Profile) (j : ℤ) : dir K p j ≠ 0 := by
  unfold dir sectionAt
  dsimp only
  split <;> simp

theorem dir_total (K : IntermediateField ℚ ℝ) (p : Profile) (j : ℤ) :
    ∃ k, active p k ∧ dir K p j = dir K p k := by
  refine ⟨_,filled (many p) j,?_⟩
  simp only [dir,fill_eq (filled (many p) j)]

theorem sectionAt_ray {a b c t : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ht : crossRatio t c a b ∈ K) :
    Ray (image K.val.toRingHom (sectionAt K a b c t)) (act (chart a b c) (slope t)) := by
  rw [chart_act hab hac hbc]
  by_cases h : t = b
  · subst t
    refine Ray.symm ⟨(a-b)*(b-c),mul_ne_zero (sub_ne_zero.mpr hab)
      (sub_ne_zero.mpr hbc),?_⟩
    ext <;> simp [sectionAt,image]
  refine Ray.symm ⟨(b-t)*(a-c),mul_ne_zero (sub_ne_zero.mpr (Ne.symm h)) (sub_ne_zero.mpr hac),?_⟩
  have hx : K.val.toRingHom (cut K (crossRatio t c a b)) = crossRatio t c a b := by
    change (if crossRatio t c a b ∈ K then _ else (0:ℝ)) = _
    rw [ite_eq_left ht]
  rw [sectionAt,ite_eq_right h]
  ext
  · simp [image]
  simp only [image,Prod.smul_snd,smul_eq_mul]
  rw [hx,crossRatio]
  field_simp
  ring

theorem Known.ray (h : Known K p) (j : ℤ) :
    Ray (image K.val.toRingHom (dir K p j))
      (act (frame p 0) (slope (p.T (fill (active p) j)))) := by
  have hz := anchored h.leaders 0
  have ⟨ha,hb,hc⟩ := three hz
  exact sectionAt_ray ha hb hc (h.coeff _ _ _ _ (filled (many p) j) hz.2.2.1.1 hz.1.1 hz.2.1.1)

theorem Known.ray_of_active (h : Known K p) (hj : active p j) :
    Ray (image K.val.toRingHom (dir K p j)) (act (frame p 0) (slope (p.T j))) := by
  simpa only [fill_eq hj] using h.ray j

theorem Known.independent (h : Known K p) (hi : active p i) (hj : active p j) (hne : p.T i ≠ p.T j) :
    cross (dir K p i) (dir K p j) ≠ 0 := by
  have he := (h.ray_of_active hi).independent (h.ray_of_active hj)
    (by
      rw [cross_act,cross_slope]
      exact mul_ne_zero (determinant_ne _) (sub_ne_zero.mpr hne.symm))
  rwa [image_cross,map_ne_zero_iff _ K.val.toRingHom.injective] at he

theorem Known.same_time (h : Known K p) (hi : active p i) (hj : active p j)
    (hr : Ray (dir K p i) (dir K p j)) : p.T i = p.T j :=
  by_contra fun hne => h.independent hi hj hne hr.parallel

theorem shift_dir (K : IntermediateField ℚ ℝ) (he : active p' = active p)
    (ht : p'.T = p.T) (j : ℤ) : dir K p' j = dir K p j := by
  simp only [dir,he,ht,leader_eq he ht]

section Measurable

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → Profile}

theorem countable_field (K : IntermediateField ℚ ℝ) [NumberField K] : Countable K :=
  Countable.of_equiv _ (Module.finBasis ℚ K).equivFun.symm.toEquiv

theorem measurable_cut (K : IntermediateField ℚ ℝ) [NumberField K] : Measurable (cut K) := by
  have hc := countable_field K
  have hm : MeasurableSet (K : Set ℝ) := (Set.countable_coe_iff.mp hc).measurableSet
  exact (Measurable.ite hm measurable_id measurable_const).subtype_mk

theorem measurable_dir (h : Source μ P) (K : IntermediateField ℚ ℝ) [NumberField K] (j : ℤ) :
    Measurable (fun ω => dir K (P ω) j) := by
  have hz := measurable_anchor (leader_set h) 0
  have ht (j : ℤ) : Measurable (fun ω => (P ω).T j) := h.ratios.clock _
  have hm {L : Ω → ℤ} := measurable_watch (L:=L) (Y:=fun ω => (P ω).T)
  have h₁ := hm hz.fst ht
  have h₂ := hm hz.snd.fst ht
  have h₃ := hm hz.snd.snd ht
  have h₄ := hm (measurable_fill (active_set h) j) ht
  exact Measurable.ite (measurableSet_eq_fun h₄ h₂) measurable_const
    (measurable_const.prodMk ((measurable_cut K).comp
      (((h₄.sub h₁).mul (h₃.sub h₂)).div ((h₄.sub h₂).mul (h₃.sub h₁)))))

end Measurable
end Directions.BandGap.Lift.Projective
