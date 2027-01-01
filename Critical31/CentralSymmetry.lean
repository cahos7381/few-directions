/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.CentrexFamilies

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

variable {P : Finset ℂ}

/-- The symmetry argument does not use the long symbolic windows. -/
theorem ScaledFan.scale_one (C : ScaledFan P) (hn : 14 ≤ P.card) : C.T = 1 := by
  have hw := C.total
  have hz : 6 < C.indexed.weight := by omega
  rcases C.two.eq_or_lt with hs|hs
  · exact C.two_scale hs.symm
  by_cases hd : ∃ i : ℤ, 1 < C.indexed.d i
  · exact C.indexed.repeated_symmetric hs hz hd
  push Not at hd
  have hu (i : ℤ) : C.indexed.d i = 1 :=
    le_antisymm (hd i) (C.indexed.d_pos i)
  rw [C.single_weight hu] at hz
  exact C.indexed.symmetric_of_single (show 6 ≤ C.s by omega) hu

theorem ScaledFan.reflected (C : ScaledFan P) (ht : C.T = 1) {z : ℂ} (hz : z ∈ P) :
    -z ∈ P := by
  by_cases h : z=0
  · rw [h,neg_zero]
    exact C.bal.mem
  obtain ⟨i,a,ha,rfl⟩ := C.cover z hz h
  have hf : C.front i = 1 := by
    rcases C.orient i with h|h
    · exact h.1
    exact h.1.trans ht
  have hu : a / C.u i ∈ C.A i := mem_image_of_mem _ ha
  have he := C.forward i (a / C.u i)
  rw [hf,one_smul,div_mul_cancel₀ _ (C.upos i).ne'] at he
  rw [←he]
  exact (C.row_members ht i hu).2

/-- Every odd direction-critical set of size at least fourteen is symmetric
about its balanced point. -/
theorem symmetric_at (h : Critical P) (hn : 14 ≤ P.card) {o : ℂ} (ho : Balanced P o)
    {z : ℂ} (hz : z ∈ P) : o+o-z ∈ P := by
  let F : PlaneMap := AffineEquiv.constVAdd ℝ ℂ (-o)
  have he : F o = 0 := neg_add_cancel o
  have hb : Balanced (P.image F) 0 := he ▸ ho.image F
  have hc := h.affine_critical F
  let B := hc.orderedFan hb
  let C : ScaledFan (P.image F) := ⟨B,hb,B.gaps hc hb⟩
  have ht := C.scale_one (by rwa [card_image_of_injective _ F.injective])
  obtain ⟨y,hy,hy'⟩ := mem_image.mp (C.reflected ht (mem_image_of_mem F hz))
  change -o+y = -(-o+z) at hy'
  have h₁ : y=o+o-z := by
    calc
      _ = o+(-o+y) := by abel
      _ = _ := by rw [hy'];abel
  rwa [← h₁]

theorem central_symmetry (h : Critical P) (hn : 14 ≤ P.card) :
    ∃ o ∈ P, ∀ z ∈ P, o+o-z ∈ P := by
  obtain ⟨o,ho,_⟩ := h.center
  exact ⟨o,ho.mem,fun _ hz => symmetric_at h hn ho hz⟩

end Directions.Critical
