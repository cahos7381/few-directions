module

public import Addenda.Limits.TransferModels

/-!
# Finiteness of complex affine classes below the collision threshold
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical
open Scale Transfer Gauge Atlas
variable {ι : Type} [Fintype ι] {x y : ι → ℂ} {o i j : ι}

theorem jamison_ratios_finite (ι : Type) [Fintype ι] :
    ∃ T : Finset ℂ, (∀ t∈T, IsAlgebraic ℚ t) ∧
      ∀ x y : ι → ℂ, sample x y → ∀ i j k l, k≠l → ∀ t, ratio x y i j k l t → t∈T := by
  refine ⟨(pool_finite ι).toFinset,?_,?_⟩
  · exact fun _ ht => pool_algebraic ((pool_finite ι).mem_toFinset.mp ht)
  exact fun x y h i j k l hn t ht => (pool_finite ι).mem_toFinset.mpr
    (pool_mem (i:=i) (j:=j) hn ⟨x,y,h,ht⟩)

theorem jamison_complex_models (o i j : ι) : (models o i j).Finite :=
  models_finite o i j

theorem jamison_normalized_algebraic (hp : sample x y) (hn : wedge x y o i j≠0) (k : ι) :
    IsAlgebraic ℚ (row₁ x y o i j k) ∧ IsAlgebraic ℚ (row₂ x y o i j k) :=
  ⟨algebraic_left (normalized hp hn) k,algebraic_right (normalized hp hn) k⟩

/-- For fixed labels, a finite list of algebraic realizations covers every
noncollinear complex configuration in general position with 2m+2 < 3n. -/
theorem jamison_complex_finite (ι : Type) [Fintype ι] :
    ∃ U : Finset (ListPair ι),
      (∀ p∈U, sample p.1 p.2 ∧ ∀ k, IsAlgebraic ℚ (p.1 k) ∧ IsAlgebraic ℚ (p.2 k)) ∧
      ∀ x y : ι → ℂ, Proper univ x y → spans univ x y →
        2*(rays univ x y).card+2 < 3*Fintype.card ι → ∃ p∈U, data x y p.1 p.2 := by
  refine ⟨(all_finite ι).toFinset,?_,?_⟩
  · intro p hp
    have h := (all_finite ι).mem_toFinset.mp hp
    refine ⟨?_,all_algebraic h⟩
    simp only [allModels,Set.mem_iUnion] at h
    obtain ⟨_,_,_,h,_⟩ := h
    exact h
  intro x y hp hs hm
  obtain ⟨p,h,hp⟩ := covers_samples (x:=x) (y:=y) ⟨hp,hs,by rw [short,card_univ]; exact hm.trans_le (Tight.base _)⟩
  exact ⟨p,(all_finite ι).mem_toFinset.mpr h,hp⟩

end Directions
