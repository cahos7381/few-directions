/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Heights.FreeHeightSparse

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Levels.Free

open Label

namespace Heights

namespace Config

variable {d n r : ℕ} {q : Fin d → ℂ} (P : Config q n r)

/-! All nonhorizontal unordered chords have pairwise distinct
directions, regardless of the assigned multiplicities. -/

variable {x y z w : Point} {f : ℂ →+ ℂ}
  (hf : ∀ i, f (P.site i).1=(weight i:ℂ))

include hf in
theorem both_anchors (hx : x∈P.template) (hy : y∈P.template)
    (hxy : x≠y) (hu : f x.1=f y.1) :
    (x=first ∧ y=P.second) ∨ (x=P.second ∧ y=first) := by
  have h₀ := P.equal_coord hf hx hy hu hxy
  have h₁ := P.zero_coord hf hx h₀
  have h₂ := P.zero_coord hf hy (hu.symm.trans h₀)
  grind

include hf in
theorem aligned (hx : x∈P.template) (hy : y∈P.template) (hz : z∈P.template)
    (hw : w∈P.template) (hxz : x.2=z.2) (hyw : y.2=w.2)
    (hxy : f x.1≠f y.1) (he : f y.1-f x.1=f w.1-f z.1) : x=z ∧ y=w := by
  obtain ⟨a,ha,ha'⟩ := P.sparse hf hx
  obtain ⟨b,hb,hb'⟩ := P.sparse hf hy
  obtain ⟨c,hc,hc'⟩ := P.sparse hf hz
  obtain ⟨e,he₀,he'⟩ := P.sparse hf hw
  rw [ha',hb',hc',he'] at he
  have hn : b≠a := fun h => hxy (ha'.trans ((congrArg _ h.symm).trans hb'.symm))
  obtain ⟨h₁,h₂⟩ := hb.equal ha he₀ hc hn (by exact_mod_cast he)
  exact ⟨P.identify hf hx hz (by rw [ha',hc',h₂]) hxz,
    P.identify hf hy hw (by rw [hb',he',h₁]) hyw⟩

theorem unique (hx : x∈P.template) (hy : y∈P.template) (hz : z∈P.template)
    (hw : w∈P.template) (hxy : x.2≠y.2) (hzw : z.2≠w.2)
    (he : ComplexGap.slope x y=ComplexGap.slope z w) :
    (x=z ∧ y=w) ∨ (x=w ∧ y=z) := by
  rw [ComplexGap.slope,ComplexGap.slope,ite_eq_right hxy,ite_eq_right hzw,Option.some.injEq,
    div_eq_div_iff (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hzw)] at he
  obtain ⟨f,hm,hf⟩ := P.projection
  obtain ⟨i,hi⟩ := P.level_of hx
  obtain ⟨j,hj⟩ := P.level_of hy
  obtain ⟨k,hk⟩ := P.level_of hz
  obtain ⟨l,hl⟩ := P.level_of hw
  have h₁ : x.2-y.2∈field q := by rw [hi,hj];exact sub_mem (ordinate_mem ..) (ordinate_mem ..)
  have h₂ : z.2-w.2∈field q := by rw [hk,hl];exact sub_mem (ordinate_mem ..) (ordinate_mem ..)
  have hu := congrArg f he
  rw [mul_comm (y.1-x.1),mul_comm (w.1-z.1),hm h₂,hm h₁,map_sub,map_sub] at hu
  by_cases h : f x.1=f y.1
  · have ht : f z.1=f w.1 := by
      rw [h,sub_self,mul_zero] at hu
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hu.symm).resolve_left (sub_ne_zero.mpr hxy))).symm
    have h₃ := P.both_anchors hf hx hy (fun he => hxy (congrArg _ he)) h
    have h₄ := P.both_anchors hf hz hw (fun he => hzw (congrArg _ he)) ht
    grind
  have h' : f z.1≠f w.1 := by
    intro he
    rw [he,sub_self,mul_zero] at hu
    exact mul_ne_zero (sub_ne_zero.mpr hzw) (sub_ne_zero.mpr (Ne.symm h)) hu
  obtain ⟨a,_,ha⟩ := P.sparse hf hx
  obtain ⟨b,_,hb⟩ := P.sparse hf hy
  obtain ⟨c,_,hc⟩ := P.sparse hf hz
  obtain ⟨e,_,hd⟩ := P.sparse hf hw
  have h₃ : k≠l := by intro h;exact hzw (by rw [hk,hl,h])
  have h₄ : i≠j := by intro h;exact hxy (by rw [hi,hj,h])
  have h₅ : b-a≠0 := sub_ne_zero.mpr (fun h₀ => h (by rw [ha,hb,h₀]))
  have h₆ : e-c≠0 := sub_ne_zero.mpr (fun h₀ => h' (by rw [hc,hd,h₀]))
  have hh := P.positive.parallel h₃ h₄ h₅ h₆ (by
    rw [←hk,←hl,←hi,←hj,Rat.cast_sub,Rat.cast_sub,←ha,←hb,←hc,←hd]
    exact hu)
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h₇ := hi.trans hk.symm
    have h₈ := hj.trans hl.symm
    rw [h₇,h₈] at hu
    exact Or.inl (P.aligned hf hx hy hz hw h₇ h₈ h (mul_left_cancel₀ (sub_ne_zero.mpr hzw) hu))
  have h₇ := hi.trans hl.symm
  have h₈ := hj.trans hk.symm
  rw [h₇,h₈,←neg_sub z.2 w.2,neg_mul,←mul_neg,neg_sub (f w.1)] at hu
  exact Or.inr (P.aligned hf hx hy hw hz h₇ h₈ h (mul_left_cancel₀ (sub_ne_zero.mpr hzw) hu))

end Config

end Heights

end Directions.Critical.ComplexGap.Levels.Free
