/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Real.CGRealProjection

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.RealModel

/-! Real baselines with the same number of directions, even with
finitely many required or forbidden real sites. -/

variable {A : Finset ℂ} {P T : Finset Point} {c : ℝ}

theorem generic_scene (P : Finset Point) (hr : ∀ p∈P, p.2.im=0) (S : Finset ℂ) :
    ∃ c : ℝ, Set.InjOn (shadow c) ↑S ∧
      (P.image (point c)).card=P.card ∧
      directions (P.image (point c))=(directions P).image (Option.map (flatten c)) ∧
      (directions (P.image (point c))).card=(directions P).card := by
  obtain ⟨c,h⟩ := generic_param
    (S ∪ (P.image Prod.fst ∪ (directions P).image (fun d => d.getD 0)))
  have hi := point_inj (P:=P) (h.mono (show (P.image Prod.fst:Set ℂ) ⊆ _ from
    fun _ hx => mem_union_right _ (mem_union_left _ hx)))
  have hj := label_inj (D:=directions P) (h.mono
    (show ((directions P).image (fun d => d.getD 0):Set ℂ) ⊆ _ from
      fun _ hx => mem_union_right _ (mem_union_right _ hx)))
  have he := directions_map hi hr
  exact ⟨c,h.mono (fun _ hx => mem_union_left _ hx),card_image_of_injOn hi,he,
    by rw [he,card_image_of_injOn hj]⟩

theorem scene_map (hT : RealTemplate T) (A : Finset ℂ) (c : ℝ) :
    (scene A T).image (point c) =
      scene ((A.image (shadow c)).image Complex.ofReal) T := by
  have he : T.image (point c)=T := by
    refine (image_congr ?_).trans image_id
    exact fun p hp => Prod.ext (fixed _ (hT p hp).1) rfl
  rw [scene,scene,image_union,he,baseline,baseline,image_image,image_image,image_image]
  rfl

theorem project_more (hT : RealTemplate T) (A : Finset ℂ) (R : Finset ℝ) :
    ∃ B : Finset ℝ, B.card=A.card ∧
      (∀ r∈R, (r:ℂ)∈A ↔ r∈B) ∧
      (directions (scene (B.image Complex.ofReal) T)).card=(directions (scene A T)).card ∧
      excess (B.image Complex.ofReal) T=excess A T := by
  have hr : ∀ p∈scene A T, p.2.im=0 := by
    intro p hp
    rcases mem_union.mp hp with hp|hp
    · obtain ⟨r,_,rfl⟩ := mem_image.mp hp
      rfl
    exact (hT p hp).2
  obtain ⟨c,hi,_,_,hd⟩ := generic_scene _ hr (A ∪ R.image Complex.ofReal)
  rw [scene_map hT] at hd
  have ha : (A.image (shadow c)).card=A.card :=
    card_image_of_injOn (hi.mono (fun _ hx => mem_union_left _ hx))
  refine ⟨A.image (shadow c),ha,?_,hd,?_⟩
  · intro r hr
    have he : shadow c (r:ℂ)=r := by simp [shadow]
    constructor
    · exact fun hx => mem_image.mpr ⟨r,hx,he⟩
    intro hx
    obtain ⟨x,hx,he'⟩ := mem_image.mp hx
    have hu : x=(r:ℂ) := hi (mem_union_left _ hx)
      (mem_union_right _ (mem_image_of_mem _ hr)) (he'.trans he.symm)
    exact hu ▸ hx
  rw [excess,excess,hd,card_image_of_injective _ Complex.ofReal_injective,ha]

theorem project (hT : RealTemplate T) (A : Finset ℂ) :
    ∃ B : Finset ℝ, B.card=A.card ∧ (0∈A → 0∈B) ∧ (1∈A → 1∈B) ∧
      excess (B.image Complex.ofReal) T=excess A T := by
  obtain ⟨B,hb,hr,_,he⟩ := project_more hT A {0,1}
  exact ⟨B,hb,by simpa using (hr 0 (by simp)).mp,by simpa using (hr 1 (by simp)).mp,he⟩

end Directions.Critical.ComplexGap.RealModel
