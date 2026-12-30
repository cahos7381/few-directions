module

public import Addenda.Asymptotics.SlopeCopyRecord

/-!
# The circular order of all products is transported, including tangents
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Copy

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid
open Real (pi)
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ} {a b d r : ℝ}
    {n m i j k l N : ℕ} {F L : PlaneMap} {ι : Type}
    {f h : ι → ℝ} {p q e : ι → ℂ}


variable {f h : ℂ → ℝ}

theorem record.equal (o : record A f h) (hc : c≠0) (hg : g≠0)
    {i j k l : ℂ} (hi : i∈A) (hj : j∈A) (hk : k∈A) (hl : l∈A) :
    pair c f i j=pair c f k l ↔ pair g h i j=pair g h k l := by
  rw [pair_eq hc,pair_eq hg,le_antisymm_iff,le_antisymm_iff,
    o i hi j hj k hk l hl,o k hk l hl i hi j hj]

theorem record.triple (o : record A f h) (hc : c≠0) (hg : g≠0)
    {i j k l u v : ℂ} (hi : i∈A) (hj : j∈A) (hk : k∈A) (hl : l∈A)
    (hu : u∈A) (hv : v∈A)
    (h₁ : pair c f k l≠pair c f i j) (h₂ : pair c f u v≠pair c f i j) :
    height (pair c f i j) (pair c f k l)<height (pair c f i j) (pair c f u v) ↔
    height (pair g h i j) (pair g h k l)<height (pair g h i j) (pair g h u v) := by
  have h₃ := (o.equal hc hg hk hl hi hj).not.mp h₁
  have h₄ := (o.equal hc hg hu hv hi hj).not.mp h₂
  rw [Ne,pair_eq hc] at h₁ h₂
  rw [pair_eq hg] at h₃ h₄
  simp only [pair_height hc,pair_height hg]
  have hn (f : ℂ → ℝ) (x y : ℂ) (he : sums f x y≠sums f i j) :
      point (sums f x y)≠point (sums f i j) :=
    (point_iff (sums_mem ..) (sums_mem ..)).not.mpr he
  rw [height_arc (hn _ _ _ h₁) (hn _ _ _ h₂),height_arc (hn _ _ _ h₃) (hn _ _ _ h₄)]
  exact arc_order (sums_mem ..) (sums_mem ..) (sums_mem ..) (sums_mem ..) (sums_mem ..)
    (sums_mem ..) (o i hi j hj k hk l hl) (o i hi j hj u hu v hv) (o u hu v hv k hk l hl)

variable {U V : ℂ → ℂ}

structure Match (A : Finset ℂ) (U V : ℂ → ℂ) : Prop where
  inj : Set.InjOn U ↑A
  prod : ∀ x∈A,∀ y∈A,V (x*y)=U x*U y
  labels : Set.InjOn V ↑(A*A)
  triple : ∀ s∈A*A,∀ t∈A*A,∀ u∈A*A,t≠s → u≠s →
    (height s t<height s u ↔ height (V s) (V t)<height (V s) (V u))

theorem extend_prod (h : ∀ x∈A,∀ y∈A,∀ u∈A,∀ v∈A,x*y=u*v ↔ U x*U y=U u*U v) :
    ∃ V : ℂ → ℂ, (∀ x∈A,∀ y∈A,V (x*y)=U x*U y) ∧ Set.InjOn V ↑(A*A) := by
  have he (s : ℂ) : ∃ p : ℂ,∀ x∈A,∀ y∈A,x*y=s → p=U x*U y := by
    by_cases hs : s∈A*A
    · obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hs
      exact ⟨_,fun x hx y hy he => ((h x hx y hy u hu v hv).mp he).symm⟩
    exact ⟨0,fun x hx y hy he => (hs (he ▸ mul_mem_mul hx hy)).elim⟩
  choose V hV using he
  have hp : ∀ x∈A,∀ y∈A,V (x*y)=U x*U y := fun x hx y hy => hV _ x hx y hy rfl
  refine ⟨V,hp,?_⟩
  intro s hs t ht he
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hs
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp ht
  rw [hp _ hx _ hy,hp _ hu _ hv] at he
  exact (h _ hx _ hy _ hu _ hv).mpr he

end Turn.Copy

end Directions
