module

public import Directions.NearMinimum.CompleteObsCode

/-!
# Affine invariance and injectivity at each observer
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound Third
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}

def transform (F : PlaneMap) (T : ℕ → Tri) := fun i => (T i).move F

theorem color_move (F : PlaneMap) (P : Finset ℂ) (I : Finset ℕ) (T : ℕ → Tri) :
    (colors (P.image F) I (transform F T)).card = (colors P I T).card := by
  let φ : ℕ × ℂ → ℕ × ℂ := fun e => (e.1,F e.2)
  have he : sheet (P.image F) I (transform F T) = (sheet P I T).image φ := by
    ext e
    obtain ⟨i,p⟩ := e
    obtain ⟨p,rfl⟩ := F.surjective p
    simp [φ,at_row,mem_image,transform,Tri.move_pts,F.injective.eq_iff]
  rw [colors,he,image_image,colors]
  apply card_image_eq_of_fibers
  intro e he e' he'
  obtain ⟨h₁,h₂,h₃⟩ := Tri.outside (at_row.mp he).2.2
  obtain ⟨h₄,h₅,h₆⟩ := Tri.outside (at_row.mp he').2.2
  simp only [φ,transform,Function.comp_apply,label,Tri.move,ink,fan,Prod.mk.injEq,
    code_affine_iff F h₁.symm h₄.symm,code_affine_iff F h₂.symm h₅.symm,
    code_affine_iff F h₃.symm h₆.symm]

namespace Config
variable (cfg : Config P I T)
include cfg

theorem move (F : PlaneMap) : Config (P.image F) I (transform F T) := by
  refine ⟨cfg.gen.image_affine F,fun _ hi => Tri.move_proper F (cfg.proper _ hi),?_⟩
  intro i hi j hj he
  apply cfg.unique hi hj
  unfold transform at he
  revert he
  cases T i
  cases T j
  simp [Tri.move,F.injective.eq_iff]

theorem restrict (hj : J ⊆ I) : Config P J T :=
  ⟨cfg.gen,fun _ hi => cfg.proper _ (hj hi),cfg.unique.mono (coe_subset.mpr hj)⟩

theorem fixed_observer (hi : i ∈ I) (hj : j ∈ I) (hp : p ∈ P)
    (h : p ∉ (T i).pts) (h' : p ∉ (T j).pts) (he : ink (T i) p=ink (T j) p) : i=j := by
  have ha := cfg.gen.fan_injective hp (erase_subset p P) (notMem_erase _ _)
  obtain ⟨ha₁,hb₁,hc₁,_⟩ := cfg.proper i hi
  obtain ⟨ha₂,hb₂,hc₂,_⟩ := cfg.proper j hj
  obtain ⟨h₁,h₂,h₃⟩ := Tri.outside h
  obtain ⟨h₄,h₅,h₆⟩ := Tri.outside h'
  simp only [ink,Prod.mk.injEq] at he
  have hx := ha (mem_erase.mpr ⟨h₁.symm,ha₁⟩) (mem_erase.mpr ⟨h₄.symm,ha₂⟩) he.1
  have hy := ha (mem_erase.mpr ⟨h₂.symm,hb₁⟩) (mem_erase.mpr ⟨h₅.symm,hb₂⟩) he.2.1
  have hz := ha (mem_erase.mpr ⟨h₃.symm,hc₁⟩) (mem_erase.mpr ⟨h₆.symm,hc₂⟩) he.2.2
  apply cfg.unique hi hj
  revert hx hy hz
  cases T i
  cases T j
  simp
  grind

end Config

end CompleteViews

end Directions
