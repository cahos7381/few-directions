/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Automorphisms.OrderAutoPolygon
public import Odd31.Order.OrderRadial

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Symmetry

open Atlas Directions.Critical.System OrderTypes

/-! An axis through zero can be recovered combinatorially. Its nearest
point on a chosen ray must map to the nearest point on the image ray. -/

open Complex FamilyKey
open scoped ComplexConjugate

variable {P : Finset ℂ} {A B : Finset ℝ} {f : ℂ → ℂ} {x : ℂ} {a : ℝ}

theorem middle_neg (ha : Middle A a) : Middle A (-a) := by
  simpa [Middle,or_comm] using ha

theorem axis_mirror (A B : Finset ℝ) :
    Signed (axesModel A B) (axesModel A B) reflect (-1) := by
  apply reflection
  intro z hz
  obtain ⟨hu,hv⟩ := TwoAxes.coordinates hz
  exact TwoAxes.continues (by simpa) (by simpa using middle_neg hv)
    (by simpa using axes_case hz)

theorem axis_quarter (A : Finset ℝ) (z : ℂ) (hz : z ∈ axesModel A A) :
    I*z ∈ axesModel A A := by
  obtain ⟨hu,hv⟩ := TwoAxes.coordinates hz
  exact TwoAxes.continues (by simpa using middle_neg hv) (by simpa)
    (by simpa [or_comm] using axes_case hz)

theorem axis_first (h : Centered P P f) (hc : Critical P)
    (hh : Axis P 1 A) (ha : Based A) (ha' : 1≤a) (hx : x ∈ P) (he : f 1=a • x) :
    f 1=x := by
  rcases eq_or_lt_of_le ha' with rfl|hgt
  · rwa [one_smul] at he
  obtain ⟨z,hz,rfl⟩ := h.orient.onto hx
  have hm : z ∈ openSegment ℝ (0:ℂ) 1 := by
    apply (h.orient.between hc h.origin (hh.mem_one ha.one) hz zero_ne_one).mpr
    rw [h.fixed,he,openSegment_eq_image']
    have hp := zero_lt_one.trans hgt
    exact ⟨1/a,⟨div_pos one_pos hp,(div_lt_self one_pos hgt)⟩,
      by simp only [sub_zero,zero_add,smul_smul,div_mul_cancel₀ _ hp.ne',one_smul]⟩
  rw [openSegment_eq_image'] at hm
  obtain ⟨t,⟨ht,ht'⟩,rfl⟩ := hm
  simp only [sub_zero,zero_add] at hz
  rw [(hh.test _ ht.ne'),abs_of_pos ht] at hz
  exact (ht'.not_ge (ha.min _ hz)).elim

theorem axis_candidates (h : Centered (axesModel A B) (axesModel A B) f)
    (hc : Critical (axesModel A B)) (ha : Based A) (hb : Based B) :
    (f 1=1 ∨ f 1= -1) ∨ (A.card=B.card ∧ (f 1=I ∨ f 1= -I)) := by
  have hh : Axis (axesModel A B) 1 A := axis_of_model ha.pos (positive_shaft hb.pos)
  have hx := hh.mem_one ha.one
  have hy := (axis_of_axes A hb.pos).mem_one hb.one
  have eq (h₀ : (f 1).re=0) : A.card=B.card := by
    have ht := h.radial_card hx
    have hn := (h.ne hx).mpr one_ne_zero
    rw [shaft_size hb.pos h₀ hn] at ht
    change (radialTrace (Critical.model A (shaft B)) 1).card = _ at ht
    rw [middle_card ha.pos (positive_shaft hb.pos) one_im one_ne_zero] at ht
    omega
  rcases mem_model.mp (h.orient.maps hx) with he|⟨a,hm,he⟩|⟨a,hm,he⟩|hu|hu
  · exact ((h.ne hx).mpr one_ne_zero he).elim
  · exact Or.inl (Or.inl (axis_first h hc hh ha (ha.min a hm) hx he))
  · exact Or.inl (Or.inr (axis_first h hc hh ha (ha.min a hm) (neg_doubled hx) he))
  · obtain ⟨a,hm,he⟩ := mem_shaft.mp hu
    exact Or.inr ⟨eq (by simp [he]),Or.inl (axis_first h hc hh ha (hb.min a hm) hy he)⟩
  obtain ⟨a,hm,he⟩ := mem_shaft.mp hu
  have ht : f 1=a • (-I) := by rw [smul_neg,←he,neg_neg]
  exact Or.inr ⟨eq (by simp [ht]),Or.inr (axis_first h hc hh ha (hb.min a hm)
    (neg_doubled hy) ht)⟩

theorem axes_distinct (hc : Critical (axesModel A B)) (ha : Based A) (hb : Based B)
    (hsize : A.card ≠ B.card) : Profile (axesModel A B) 2 2 := by
  have hz : Balanced (axesModel A B) 0 := balanced_doubled _
  have hx : (1:ℂ) ∈ axesModel A B := by simpa [axesModel] using arm_mem (shaft B) ha.one
  have ht : Answer (axesModel A B) 1 1 {1,-1} := by
    constructor
    · intro f hf
      have h : Centered (axesModel A B) (axesModel A B) f :=
        ⟨hf.oriented,hz.mem,hf.oriented.center hc hz hz⟩
      simpa only [mem_insert,mem_singleton] using (axis_candidates h hc ha hb).resolve_right
        (fun e => hsize e.1)
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact ⟨_,first _,rfl⟩
    obtain ⟨F,hF,he⟩ := central (arm A ∪ shaft B)
    exact ⟨F,hF,(he _).trans (mem_singleton.mp hy).symm⟩
  have hh := ht.profile (axis_mirror A B) hc hz hx one_ne_zero
  rwa [card_pair (by norm_num : (1:ℂ) ≠ -1)] at hh

theorem axes_same (hc : Critical (axesModel A A)) (ha : Based A) :
    Profile (axesModel A A) 4 4 := by
  let P := axesModel A A
  have hz : Balanced P 0 := balanced_doubled _
  have hx : (1:ℂ) ∈ P := by simpa [P,axesModel] using arm_mem (shaft A) ha.one
  have ht : Answer P 1 1 {1,-1,I,-I} := by
    constructor
    · intro f hf
      have h : Centered P P f := ⟨hf.oriented,hz.mem,hf.oriented.center hc hz hz⟩
      simpa only [mem_insert,mem_singleton,or_assoc,true_and] using
        axis_candidates h hc ha ha
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact ⟨_,first _,rfl⟩
    · exact rotation (by norm_num) (fun z hz => by rw [neg_one_mul];exact neg_doubled hz)
    · exact rotation I_ne_zero (axis_quarter A)
    exact rotation (neg_ne_zero.mpr I_ne_zero) (fun z hz => by
      rw [neg_mul]; exact neg_doubled (axis_quarter A z hz))
  have hh := ht.profile (axis_mirror A A) hc hz hx one_ne_zero
  have he : ({1,-1,I,-I} : Finset ℂ).card=4 := by
    rw [card_insert_of_notMem,card_insert_of_notMem,card_pair] <;>
      norm_num [Complex.ext_iff]
  rwa [he] at hh

end Symmetry

end Directions.Critical
