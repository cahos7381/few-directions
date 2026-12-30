/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuMaps

/-!
# The Klein four group of a maximal configuration
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord
open scoped ComplexConjugate

variable {A B C : Finset ℂ} {w u v p q : ℂ} {F : Form} {h : ℕ} {i j : Fin 5}

variable {f g : ℂ → ℂ}

theorem action_inv (hw : IsPrimitiveRoot w 60) (i : Fin 5) :
    Action (model w i) (fun x => x⁻¹) := by
  refine ⟨fun _ hx => model_inv hw hx,⟨1,0,0,1⟩,by simp [Form.Proper],?_⟩
  intro x hx
  have h := unit_ne (roots_unit (by decide) (model_roots hw i hx))
  simp [Form.Holds,h]

theorem action_chord (hw : IsPrimitiveRoot w 60) (i : Fin 5) :
    Action (model w i) (partner (radius w i)) := by
  have hg := radius_real hw i
  refine ⟨?_,_,pole_proper hg.off,fun _ hx =>
    ray_holds (roots_unit (by decide) (model_roots hw i hx)) hg.off⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := radius_cover hw i x hx
  rwa [he.partner_eq (roots_unit (by decide) (model_roots hw i hx)) hg.off]

theorem chord_one (hw : IsPrimitiveRoot w 60) (i : Fin 5) :
    partner (radius w i) 1 = -1 := by
  have g := radius_real hw i
  apply Through.partner_eq _ norm_one g.off
  rw [Through,g.real]
  ring

theorem Action.twice (hw : IsPrimitiveRoot w 60) (a : Action (model w i) f)
    (x : ℂ) (hx : x ∈ model w i) : f (f x) = x := by
  obtain ⟨F,hf,he⟩ := a.graph
  by_cases hm : F.Mixed
  · have hs := mixed_symmetry hw a (action_sample hw a hf hm he)
    exact hf.unique (he _ (a.closed x hx)) (hs x hx)
  rcases monomial_action hw a hf hm he with hv|hv
  · exact hv _ (a.closed _ hx) |>.trans (hv _ hx)
  rw [hv _ (a.closed _ hx),hv _ hx,inv_inv]

theorem Action.commutes (hw : IsPrimitiveRoot w 60) (a : Action (model w i) f)
    (b : Action (model w i) g) (x : ℂ) (hx : x ∈ model w i) : f (g x) = g (f x) := by
  have h := (b.comp a).twice hw (f x) (a.closed x hx)
  simp only [Function.comp_apply,a.twice hw x hx] at h
  exact b.inj (a.closed _ (b.closed _ hx)) (b.closed _ (a.closed _ hx))
    (h.trans (b.twice hw _ (a.closed _ hx)).symm)

theorem Action.axis (hw : IsPrimitiveRoot w 60) (a : Action (model w i) f)
    (x : ℂ) (hx : x ∈ model w i) (hv : x⁻¹ = x) : f x = 1 ∨ f x = -1 := by
  have h : f (x⁻¹) = (f x)⁻¹ := a.commutes hw (action_inv hw i) x hx
  rw [hv] at h
  have hn := unit_ne (roots_unit (by decide) (model_roots hw i (a.closed x hx)))
  exact sq_eq_one_iff.mp (by rw [sq]; exact (congrArg (f x * ·) h).trans (mul_inv_cancel₀ hn))

theorem Action.fixes (hw : IsPrimitiveRoot w 60) (a : Action (model w i) f)
    (h : f 1 = 1) : (∀ x ∈ model w i, f x = x) ∨ (∀ x ∈ model w i, f x = x⁻¹) := by
  obtain ⟨F,hf,he⟩ := a.graph
  by_cases hm : F.Mixed
  · have hs := mixed_symmetry hw a (action_sample hw a hf hm he)
    have h' : f (-1) = -1 := (a.axis hw _ (model_neg_one hw i) (by simp)).resolve_left
      (fun h' => (show (-1:ℂ) ≠ 1 by norm_num)
        (a.inj (model_neg_one hw i) (model_one w i) (h'.trans h.symm)))
    have h₁ := he _ (model_one w i)
    have h₂ := he _ (model_neg_one hw i)
    rw [h, Form.Holds] at h₁
    rw [h', Form.Holds] at h₂
    have hbc : F.b = F.c := by linear_combination (h₁ - h₂)/2
    have hb : F.b ≠ 0 := by rw [hbc]; exact hm.2.elim (fun e => hbc ▸ e) id
    left
    intro x hx
    have ha := he x hx
    have hc := hs x hx
    rw [Form.Holds,← hbc] at ha hc
    apply mul_left_cancel₀ hb
    linear_combination (ha-hc)/2
  exact monomial_action hw a hf hm he

/-- The four maps are identity, inversion, chord exchange and their
composite. Equality is on the fourteen-element set. -/
theorem symmetries (hw : IsPrimitiveRoot w 60) :
    Action (model w i) f ↔
      (∀ x ∈ model w i, f x = x) ∨
      (∀ x ∈ model w i, f x = x⁻¹) ∨
      (∀ x ∈ model w i, f x = partner (radius w i) x) ∨
      (∀ x ∈ model w i, f x = partner (radius w i) x⁻¹) := by
  have j := action_chord hw i
  have k := action_inv hw i
  have j₁ := chord_one hw i
  constructor
  · intro a
    rcases a.axis hw 1 (model_one w i) inv_one with h|h
    · rcases a.fixes hw h with h'|h'
      · exact Or.inl h'
      exact Or.inr (Or.inl h')
    right; right
    have e : (partner (radius w i) ∘ f) 1 = 1 := by
      rw [Function.comp_apply,h,← j₁,j.twice hw _ (model_one w i)]
    rcases (j.comp a).fixes hw e with h'|h'
    · left
      intro x hx
      have h'' := congrArg (partner (radius w i)) (h' x hx)
      simpa only [Function.comp_apply,j.twice hw _ (a.closed x hx)] using h''
    right
    intro x hx
    have h'' := congrArg (partner (radius w i)) (h' x hx)
    simpa only [Function.comp_apply,j.twice hw _ (a.closed x hx)] using h''
  have lift (g : ℂ → ℂ) (a : Action (model w i) g)
      (e : ∀ x ∈ model w i, f x = g x) : Action (model w i) f := by
    obtain ⟨F,hf,he⟩ := a.graph
    exact ⟨fun x hx => by rw [e x hx]; exact a.closed x hx,
      F,hf,fun x hx => by rw [e x hx]; exact he x hx⟩
  rintro (l|l|l|l)
  · exact lift id ⟨fun _ hx => hx,⟨0,1,1,0⟩,by simp [Form.Proper],
      fun _ _ => by simp [Form.Holds]⟩ l
  · exact lift _ k l
  · exact lift _ j l
  exact lift _ (j.comp k) l

end Directions.BandGap.Lift.Fu
