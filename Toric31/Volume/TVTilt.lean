/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Volume.TVExposed

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Volume

open Label Module
open scoped Pointwise Topology

variable {d n m k : ℕ} {B : Finset (Grid d)}
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {A S T : Finset V} {x y v : V} {f h : V →ₗ[ℚ] ℚ}

def contacts (A : Finset V) (f : V →ₗ[ℚ] ℚ) := A.filter (fun y => f y = 0)

theorem tilt (ht : Submodule.span ℚ (A : Set V)=⊤)
    (hv : 0<f v) (hf : ∀ x∈A,f x≤0)
    (hn : Submodule.span ℚ (↑(insert v (contacts A f)) : Set V) ≠ ⊤) :
    ∃ p : V →ₗ[ℚ] ℚ, 0<p v ∧ (∀ x∈A,p x≤0) ∧ contacts A f ⊂ contacts A p := by
  let U := Submodule.span ℚ (↑(insert v (contacts A f)) : Set V)
  obtain ⟨x,hx,hxu⟩ : ∃ x∈A, x∉U := by
    by_contra! h
    apply hn
    apply top_unique
    rw [←ht]
    exact Submodule.span_le.mpr h
  obtain ⟨g,hg,hg'⟩ := split U hxu
  have hgv : g v = 0 := hg' _ (Submodule.subset_span (mem_insert_self ..))
  let P := A.filter fun y => 0 < g y
  have hp : P.Nonempty := ⟨x,mem_filter.mpr ⟨hx,by rw [hg];norm_num⟩⟩
  obtain ⟨y,hy,hmin⟩ := P.exists_min_image (fun z => -f z / g z) hp
  obtain ⟨hya,hyg⟩ := mem_filter.mp hy
  let t := -f y / g y
  have ht' : 0 ≤ t := div_nonneg (neg_nonneg.mpr (hf _ hya)) hyg.le
  let p := f+t • g
  have he (z : V) : p z = f z + t*g z := rfl
  refine ⟨p,by rw [he,hgv,mul_zero,add_zero];exact hv,?_,?_,?_⟩
  · intro z hz
    rw [he]
    by_cases hgz : 0<g z
    · have hl : t ≤ -f z / g z := hmin z (mem_filter.mpr ⟨hz,hgz⟩)
      linarith [(le_div_iff₀ hgz).mp hl]
    exact add_nonpos (hf z hz) (mul_nonpos_of_nonneg_of_nonpos ht' (le_of_not_gt hgz))
  · intro z hz
    have hgu : g z = 0 := hg' _ (Submodule.subset_span (mem_insert_of_mem hz))
    obtain ⟨hza,hzf⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hza,by rw [he,hgu,hzf,mul_zero,add_zero]⟩
  intro hs
  have hyp : p y = 0 := by
    rw [he,show t= -f y / g y from rfl,div_mul_cancel₀ _ hyg.ne',add_neg_cancel]
  have hyc : y∈contacts A f := hs (mem_filter.mpr ⟨hya,hyp⟩)
  exact hyg.ne' (hg' _ (Submodule.subset_span (mem_insert_of_mem hyc)))

end Toric.Volume

end ComplexGap


end Directions.Critical
