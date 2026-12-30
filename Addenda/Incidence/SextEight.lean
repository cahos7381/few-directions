module

public import Addenda.Incidence.SextDirections

/-!
# Eight distinct directions at every parameter
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sext

open scoped Classical
variable {P Q : Finset ℂ} {x y z : ℂ} {t : ℝ}

def tilt (r : ℝ) := code ⟨r,1⟩

theorem tilt_ne (r : ℝ) : (⟨r,1⟩:ℂ)≠0 :=
  fun h => one_ne_zero (α:=ℝ) (show (1:ℝ)=0 from congrArg Complex.im h)

theorem tilt_inj : Function.Injective tilt := by
  intro r s h
  have he := (code_eq_iff_det (tilt_ne r) (tilt_ne s)).mp h
  change r*1-1*s=0 at he
  linarith

theorem tilt_distinct (t : ℝ) : code 1 ≠ tilt t := by
  intro h
  have he := (code_eq_iff_det one_ne_zero (tilt_ne t)).mp h
  simp [det] at he

def tilts (t : ℝ) : Finset ℝ := {-1-t,-1,-1+t,0,1-t,1,1+t}

theorem seven (ht : 0<t) (hu : t<1) : (tilts t).card=7 := by
  unfold tilts
  repeat rw [card_insert_of_notMem (by
    simp only [mem_insert,mem_singleton,not_or]
    repeat' apply And.intro
    all_goals linarith)]
  simp

theorem pair (hx : x ∈ family t) (hy : y ∈ family t) {r : ℝ}
    (h : x-y=⟨r,1⟩) : tilt r∈codes (family t) := by
  have hn : x≠y := sub_ne_zero.mp (h.trans_ne (tilt_ne r))
  rw [tilt,←h]
  exact code_sub_mem hx hy hn

theorem four (t : ℝ) :
    code 1 ∈ codes (family t) ∧ tilt (-1) ∈ codes (family t) ∧
    tilt 0 ∈ codes (family t) ∧ tilt 1 ∈ codes (family t) := by
  have hh (x y : ℂ) (hx : x∈sq) (hy : y∈sq) {z : ℂ} (hz : z≠0)
      (he : x-y=(2:ℝ) • z) : code z∈codes (family t) := by
    have hn := sub_ne_zero.mp (he.trans_ne (smul_ne_zero (by norm_num : (2:ℝ)≠0) hz))
    have hs : sq ⊆ family t := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
    have := code_sub_mem (hs hx) (hs hy) hn
    rwa [he,code_smul _ (by norm_num : (2:ℝ)≠0)] at this
  refine ⟨hh ⟨1,1⟩ ⟨-1,1⟩ ?_ ?_ one_ne_zero ?_,
    hh ⟨-1,1⟩ ⟨1,-1⟩ ?_ ?_ (tilt_ne _) ?_,
    hh ⟨1,1⟩ ⟨1,-1⟩ ?_ ?_ (tilt_ne _) ?_,
    hh ⟨1,1⟩ ⟨-1,-1⟩ ?_ ?_ (tilt_ne _) ?_⟩
  all_goals norm_num [sq,Complex.ext_iff]

theorem eight (ht : 0<t) (hu : t<1) : (lines (family t)).card=8 := by
  apply le_antisymm (at_most_eight ht)
  rw [card_lines]
  obtain ⟨h₀,h₁,h₂,h₃⟩ := four t
  have he : insert (code 1) ((tilts t).image tilt) ⊆ codes (family t) := by
    apply insert_subset h₀
    intro a ha
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    simp only [tilts,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply pair (x:=⟨-1,1⟩) (y:=(t:ℂ))
      all_goals simp [family,sq,Complex.ext_iff]
    · exact h₁
    · apply pair (x:=⟨-1,1⟩) (y:=-(t:ℂ))
      all_goals simp [family,sq,Complex.ext_iff]
    · exact h₂
    · apply pair (x:=⟨1,1⟩) (y:=(t:ℂ))
      all_goals simp [family,sq,Complex.ext_iff]
    · exact h₃
    apply pair (x:=⟨1,1⟩) (y:=-(t:ℂ))
    all_goals simp [family,sq,Complex.ext_iff]
  have hn : code 1 ∉ (tilts t).image tilt := by
    intro h
    obtain ⟨r,_,hr⟩ := mem_image.mp h
    exact tilt_distinct r hr.symm
  have hc := card_le_card he
  rwa [card_insert_of_notMem hn,card_image_of_injective _ tilt_inj,seven ht hu] at hc

end Sext

end Directions
