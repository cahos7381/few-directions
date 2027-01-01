/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Asymmetric.LowAsymEnd
public import Atlas31.Asymmetric.LowProperty
public import Critical31.Fan.CriticalFanBuild
public import Critical31.Fan.CriticalFanGaps

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

variable {P : Finset ℂ}

private theorem negative_member (C : ScaledFan P) (ht : C.T=1) {z : ℂ} (hz : z ∈ P) :
    -z ∈ P := by
  by_cases he : z=0
  · rw [he,neg_zero]
    exact C.bal.mem
  obtain ⟨i,a,ha,rfl⟩ := C.cover z hz he
  have heq : C.front i=C.back i := by
    rcases C.orient i with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂,ht]
  have hm := C.back_mem (show a / C.u i ∈ C.A i from mem_image_of_mem _ ha)
  rwa [←heq,C.forward,div_mul_cancel₀ _ (C.upos _).ne'] at hm

/-- Exact classification of all noncentrally symmetric odd-critical configurations. -/
theorem critical_asymmetric_iff :
    Critical P ∧ (¬∃ o : ℂ, ∀ z ∈ P, o+o-z ∈ P) ↔ AsymmetricModels P := by
  refine ⟨?_,fun h => ⟨h.critical,h.no_center⟩⟩
  rintro ⟨h,hn⟩
  obtain ⟨o,ho,_⟩ := h.center
  let F : PlaneMap := AffineEquiv.constVAdd ℝ ℂ (-o)
  have he : F o = 0 := neg_add_cancel o
  have hb : Balanced (P.image F) 0 := he ▸ ho.image F
  have hc := h.affine_critical F
  let B := hc.orderedFan hb
  let C : ScaledFan (P.image F) := ⟨B,hb,B.gaps hc hb⟩
  rcases C.scale.eq_or_lt with ht|ht
  · exfalso
    apply hn
    refine ⟨o,fun z hz => ?_⟩
    obtain ⟨y,hy,hy'⟩ := mem_image.mp (negative_member C ht.symm (mem_image_of_mem F hz))
    change -o+y = -(-o+z) at hy'
    have h₁ : y=o+o-z := by
      calc
        _ = o+(-o+y) := by abel
        _ = _ := by rw [hy'];abel
    rwa [←h₁]
  exact AsymmetricModels.pull F (C.asymmetric_models ht)

end Directions.Critical
