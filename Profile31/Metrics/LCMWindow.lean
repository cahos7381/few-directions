/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Metrics.LCMNorm

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Windows on the inverse ring and a finite colour cover independent of the radius. -/

namespace ComplexGap

namespace LocalSize

variable {K : Type*} [Field K] [NumberField K] {φ : Emb K} {r : K} {R T : ℝ} {x y : ℂ}

/-- Only the expanding and neutral embeddings constrain the window. -/
def Window (φ : Emb K) (r : K) (R : ℝ) (x : ℂ) : Prop :=
  ∃ t : K, φ t=x ∧ t ∈ Algebra.adjoin ℤ ({r⁻¹} : Set K) ∧
    ∀ σ : Emb K, 1≤‖σ r‖ → ‖σ t‖ ≤ R

namespace Window

theorem zero (φ : Emb K) (r : K) (h : 0≤R) : Window φ r R 0 := by
  refine ⟨0,map_zero _,Subalgebra.zero_mem _,?_⟩
  intro σ _
  simpa using h

theorem neg (h : Window φ r R x) : Window φ r R (-x) := by
  obtain ⟨t,rfl,ht,hs⟩ := h
  refine ⟨-t,map_neg _ _,Subalgebra.neg_mem _ ht,?_⟩
  intro σ hσ
  simpa using hs σ hσ

theorem mono (h : Window φ r R x) (hle : R≤T) : Window φ r T x := by
  obtain ⟨t,rfl,ht,hs⟩ := h
  exact ⟨t,rfl,ht,fun σ hσ => (hs σ hσ).trans hle⟩

theorem add (hx : Window φ r R x) (hy : Window φ r T y) : Window φ r (R+T) (x+y) := by
  obtain ⟨t,rfl,ht,hs⟩ := hx
  obtain ⟨u,rfl,hu,hv⟩ := hy
  refine ⟨t+u,map_add _ _ _,Subalgebra.add_mem _ ht hu,?_⟩
  intro σ hσ
  rw [map_add]
  exact (norm_add_le ..).trans (add_le_add (hs σ hσ) (hv σ hσ))

theorem sub (hx : Window φ r R x) (hy : Window φ r T y) : Window φ r (R+T) (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem contract (hr : r≠0) {n : ℕ} (hx : Window φ r R ((φ r)^n*x)) :
    Window φ r R x := by
  obtain ⟨t,he,ht,hs⟩ := hx
  have hn : φ r≠0 := (map_ne_zero φ).mpr hr
  refine ⟨(r⁻¹)^n*t,?_,?_,?_⟩
  · rw [map_mul,map_pow,map_inv₀,inv_pow,he,inv_mul_cancel_left₀ (pow_ne_zero _ hn)]
  · exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _
      (Algebra.subset_adjoin (Set.mem_singleton r⁻¹)) n) ht
  intro σ hσ
  rw [map_mul,map_pow,map_inv₀,norm_mul,norm_pow,norm_inv]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ hσ))).trans (hs σ hσ)

end Window

def colours (K : Type*) [Field K] [NumberField K] :=
  Fintype.card (Emb K → Grid.Colour 3)

theorem colours_pos (K : Type*) [Field K] [NumberField K] : 0<colours K :=
  Fintype.card_pos_iff.mpr ⟨fun _ => (0,0)⟩

theorem count_colours (K : Type*) [Field K] [NumberField K] :
    colours K=13^(2*Fintype.card (Emb K)) :=
  Grid.count _ _

theorem cover (φ : Emb K) (r : K) (h : 0<R) :
    ∃ f : ℂ → Fin (colours K), ∀ x, Window φ r (3*R) x →
      ∀ y, Window φ r (3*R) y → f x=f y → Window φ r R (x-y) := by
  let F : ℂ → Emb K → Grid.Colour 3 := fun z σ =>
    Grid.label 3 R (σ (Function.invFun φ z))
  refine ⟨fun z => Fintype.equivFin _ (F z),?_⟩
  intro x hx y hy he
  obtain ⟨t,rfl,ht,hs⟩ := hx
  obtain ⟨u,rfl,hu,hv⟩ := hy
  refine ⟨t-u,map_sub _ _ _,Subalgebra.sub_mem _ ht hu,?_⟩
  intro σ hσ
  have hσ' := congrFun ((Fintype.equivFin _).injective he) σ
  have hi : ∀ v, Function.invFun φ (φ v)=v := Function.leftInverse_invFun φ.injective
  simp only [F,hi] at hσ'
  rw [map_sub]
  exact (Grid.short h (by simpa using hs σ hσ) (by simpa using hv σ hσ) hσ').le

end LocalSize

end ComplexGap

end Directions.Critical
