module

public import Directions.Conic.SpinExtend

/-!
# An absent square on the boundary has both antipodal owners
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring
variable {P Q V X : Finset ℂ} {A E : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z p q : ℂ} {a b c : ℝ} {i j k n m D W : ℕ} {F : PlaneMap}

open Phase
variable {r w d z₁ z₂ : ℂˣ}

structure SmallHoles (A : Finset ℂˣ) (s t : ℂˣ) : Prop where
  unit : ∀ z∈coords A, ‖z‖=1
  size : (restricted A).card+4 ≤ 2*A.card
  fst : (defect A s).card ≤ 1
  snd : (defect A t).card ≤ 1

theorem SmallHoles.flip (h : SmallHoles A s t) : SmallHoles A t s :=
  ⟨h.unit,h.size,h.snd,h.fst⟩

theorem neg_diff (v : ℂˣ) : -v≠v := by
  intro e
  exact (neg_ne_self.mpr v.ne_zero) (congrArg Units.val e)

theorem SmallHoles.twin (h : SmallHoles A s t) (hv : v∈owners A) : -v∈owners A := by
  obtain ⟨ha,hb⟩ := mem_owners.mp hv
  refine mem_owners.mpr ⟨?_,by rwa [neg_mul_neg]⟩
  by_contra hn
  have h₀ := Approximation.circle_bound h.unit ha (by
    intro x hx y hy e
    have hxy := eq_of_missing hx hy (show x*y ∈ missing A from
      mem_sdiff.mpr ⟨mul_mem_mul hx hy,by rwa [e]⟩)
    subst y
    have he := (sign.roots _ _ e).resolve_right (fun hu => hn (by simpa [hu] using hx))
    exact ⟨he,he⟩)
  have := h.size
  omega

theorem SmallHoles.both (h : SmallHoles A s t) (hn : (pairsAt A v).card=2)
    (hx : u∈pairsAt A v) : u∈owners A ∧ v*u∈owners A := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hx
  have hl := h.size
  refine ⟨mem_owners.mpr ⟨ha,fun he => ?_⟩,mem_owners.mpr ⟨hb,fun he => ?_⟩⟩
  · have := square_gain hx he
    omega
  have hv : v*u∈pairsAt A v⁻¹ := mem_filter.mpr ⟨hb,by simpa⟩
  have := square_gain hv he
  rw [←r_eq,Energy.r_inv,r_eq] at this
  omega

end Turn

end Directions
