/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Projection.ProjectSix
public import Mathlib.LinearAlgebra.Dual.Basis

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.AffineConic

/-! Specialization to arbitrary real vector spaces. -/

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Finset E}
  {x y : E →ᵃ[ℝ] ℝ}

def forms (E : Type*) [AddCommGroup E] [Module ℝ E] : Submodule ℝ (E → ℝ) where
  carrier := {f | ∃ g : E →ᵃ[ℝ] ℝ, ⇑g = f}
  zero_mem' := ⟨0,rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨f+g,rfl⟩
  smul_mem' := by
    rintro r _ ⟨f,rfl⟩
    exact ⟨r • f,rfl⟩

def Universal (S : Finset E) : Prop :=
  ∀ f g : E →ᵃ[ℝ] ℝ, OnConic (S.image (picture f g))

def Planar (S : Finset E) (x y : E → ℝ) : Prop :=
  ∃ w u v : E, ∀ z ∈ S, z = w + x z • u + y z • v

def Opposite (S : Finset E) : Prop :=
  S.card = 6 ∧ ∃ a b c d e f, S = {a,b,c,d,e,f} ∧ a+b = c+d ∧ c+d = e+f

theorem Universal.chart (hu : Universal S) (hg : Good S x y) :
    Chart S (forms E) x y := by
  refine ⟨⟨AffineMap.const ℝ E (1:ℝ),rfl⟩,⟨x,rfl⟩,⟨y,rfl⟩,hg,?_⟩
  rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
  exact hu p q

theorem via_dual {a b : E} (h : ∀ l : E →ₗ[ℝ] ℝ, l a = l b) : a = b :=
  (Module.Free.chooseBasis ℝ E).eval_injective (LinearMap.ext h)

theorem Paired.opposite (h : Paired S (forms E)) : Opposite S := by
  obtain ⟨hc,a,b,c,d,e,f,hS,h⟩ := h
  have hv (l : E →ₗ[ℝ] ℝ) : l a+l b = l c + l d ∧ l c + l d = l e + l f :=
    h l ⟨l.toAffineMap,rfl⟩
  exact ⟨hc,a,b,c,d,e,f,hS,via_dual (fun l => by simpa only [map_add] using (hv l).1),
    via_dual (fun l => by simpa only [map_add] using (hv l).2)⟩

theorem Flat.planar (h : Flat S (forms E) x y) (hg : Good S x y) (hn : 3 ≤ S.card) :
    Planar S x y := by
  obtain ⟨a,ha,b,hb,c,hc,h₁,h₂,h₃⟩ := two_lt_card.mp hn
  have h₀ := hg _ ha _ hb _ hc h₁ h₂ h₃
  let u := (orient x y a b c)⁻¹ • ((y c-y a) • (b-a) - (y b-y a) • (c-a))
  let v := (orient x y a b c)⁻¹ • ((x b-x a) • (c-a) - (x c-x a) • (b-a))
  refine ⟨a - x a • u - y a • v,u,v,?_⟩
  intro z hz
  apply via_dual
  intro l
  obtain ⟨r,s,t,hl⟩ := h l ⟨l.toAffineMap,rfl⟩
  have hu : l u = r := by
    simp only [u,map_smul,map_sub,smul_eq_mul,hl _ ha,hl _ hb,hl _ hc]
    field_simp
    unfold orient
    ring
  have hv : l v = s := by
    simp only [v,map_smul,map_sub,smul_eq_mul,hl _ ha,hl _ hb,hl _ hc]
    field_simp
    unfold orient
    ring
  simp only [map_add,map_smul,map_sub,smul_eq_mul,hu,hv,hl _ hz,hl _ ha]
  ring

theorem good_of_picture {ι : Type*} {T : Finset ι} {u v : ι → ℝ}
    (hi : Set.InjOn (picture u v) (↑T : Set ι)) (hg : General (T.image (picture u v))) :
    Good T u v := by
  intro a ha b hb c hc hab hac hbc he
  have h₁ := hi.ne ha hb hab
  have h₂ := hi.ne ha hc hac
  apply hg _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb) _ (mem_image_of_mem _ hc)
    h₁ h₂ (hi.ne hb hc hbc)
  apply (collinear_iff_turn h₁ h₂).mpr
  change (u b-u a)*(v c-v a)-(v b-v a)*(u c-u a) = 0
  unfold orient at he
  linear_combination he

/-- If every affine projection is co-conic and one projection is injective with
no collinear triple, a configuration of at least six points lifts affinely from
that projection, except possibly for the six vertices of an affine octahedron. -/
theorem Universal.classification (hu : Universal S) (hn : 6 ≤ S.card) (hg : Good S x y) :
    Planar S x y ∨ Opposite S :=
  ((hu.chart hg).classification hn).imp
    (fun h => h.planar hg (by omega)) Paired.opposite

theorem Universal.seven (hu : Universal S) (hn : 7 ≤ S.card) (hg : Good S x y) :
    Planar S x y :=
  ((hu.chart hg).seven hn).planar hg (by omega)

end Directions.BandGap.Lift.AffineConic
