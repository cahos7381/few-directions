/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.Strong

/-!
# Extension from any ten matches between the five configurations
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen.Packing

open _root_.Fourteen.Torsion Chord

variable {i j : Fin 5} {w a b c : ℂ} {U : Finset ℂ} {F G : Form}

theorem left_chart (hf : F.Proper) (h : F.Holds a b)
    (h' : (compose G F).Holds a c) : G.Holds b c := by
  apply mul_left_cancel₀ (hf.den h)
  simp only [compose,Form.Holds] at *
  linear_combination h' + (G.a*c-G.c)*h

theorem right_chart (hg : G.Proper) (h : G.Holds b c)
    (h' : (compose G F).Holds a c) : F.Holds a b := by
  have hn : G.a*c-G.c ≠ 0 := by
    simpa only [swap,sub_eq_add_neg] using (swap_proper hg).den (swap_iff.mpr h)
  apply mul_left_cancel₀ hn
  simp only [compose,Form.Holds] at *
  linear_combination (F.a*a+F.b)*h - h'

theorem models (hw : IsPrimitiveRoot w 60) (hf : F.Proper)
    (hu : U ⊆ model w i) (hc : 10 ≤ U.card)
    (he : ∀ u ∈ U, ∃ v ∈ model w j, F.Holds u v) :
    Carries F (model w i) (model w j) := by
  obtain ⟨r,f,hr,hf',hs⟩ := frame hw hu hc
  obtain ⟨G,hg,he'⟩ := hf'.graph
  have h₁ : U.image f ⊆ model w i := image_subset_iff.mpr (fun _ h => hf'.closed _ (hu h))
  have h₂ : 10 ≤ (U.image f).card := by
    rwa [card_image_of_injOn (hf'.inj.mono (coe_subset.mpr hu))]
  have h₃ : ∀ t ∈ U.image f, ∃ v ∈ model w j, (compose F G).Holds t v := by
    intro t ht
    obtain ⟨u,hu',rfl⟩ := mem_image.mp ht
    obtain ⟨v,hv,hv'⟩ := he _ hu'
    have h := he' _ (hf'.closed _ (hu hu'))
    rw [hf'.twice hw _ (hu hu')] at h
    exact ⟨_,hv,compose_holds h hv'⟩
  have h₄ : ∀ t ∈ arm i r, w^t ∈ U.image f := fun t ht =>
    mem_image.mpr ⟨_,hs t ht,hf'.twice hw _
      (mem_image_of_mem _ ((arm_data i r hr).1 ((arm_data i r hr).2.1 ht)))⟩
  have H := frame_matches hw (compose_proper hg hf) hr h₁ h₂ h₃ h₄
  refine ⟨hf,H.count,?_⟩
  intro u hu'
  obtain ⟨v,hv,hv'⟩ := H.into _ (hf'.closed _ hu')
  have h := he' _ (hf'.closed _ hu')
  rw [hf'.twice hw _ hu'] at h
  exact ⟨_,hv,left_chart hg h hv'⟩

end Fourteen.Packing
