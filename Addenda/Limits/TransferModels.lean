module

public import Addenda.Limits.TransferTable

/-!
# Algebraic coordinates and a finite list of representatives for all affine classes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Transfer

open scoped Classical
open Filter Gauge Parcel Atlas Scale
variable {ι : Type} [Fintype ι] {x y : ι → ℂ} {w g : ℕ → ι → ℂ}
  {i j k l o : ι} {t : ℕ → ℂ}
variable (e : Ultra ≃+* ℂ)

theorem algebraic_left (hp : (x,y)∈models o i j) (k : ι) : IsAlgebraic ℚ (x k) := by
  let r : ListPair ι → ℂ := fun p => p.1 k
  let U := r '' (models o i j)
  have hh : ∀ (e : Ultra ≃+* ℂ) (u : ℕ → ℂ), (∀ n, u n∈U) → eval e u∈U := by
    intro e u hu
    choose p h h' using hu
    exact ⟨_,carry_models e h,eval_eq e h'⟩
  have hU : U.Finite := (models_finite _ _ _).image _
  exact (Transfer.finite hU.isBounded.exists_norm_le hh).2 _ ⟨_,hp,rfl⟩

theorem algebraic_right (hp : (x,y)∈models o i j) (k : ι) : IsAlgebraic ℚ (y k) := by
  let r : ListPair ι → ℂ := fun p => p.2 k
  let U := r '' (models o i j)
  have hh : ∀ (e : Ultra ≃+* ℂ) (u : ℕ → ℂ), (∀ n, u n∈U) → eval e u∈U := by
    intro e u hu
    choose p h h' using hu
    exact ⟨_,carry_models e h,eval_eq e h'⟩
  have hU : U.Finite := (models_finite _ _ _).image _
  exact (Transfer.finite hU.isBounded.exists_norm_le hh).2 _ ⟨_,hp,rfl⟩

def allModels (ι : Type) [Fintype ι] :=
  ⋃ o : ι, ⋃ i : ι, ⋃ j : ι, models o i j

theorem all_finite (ι : Type) [Fintype ι] : (allModels ι).Finite :=
  Set.finite_iUnion fun o => Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    models_finite o i j

theorem all_algebraic {p : ListPair ι} (h : p∈allModels ι) (k : ι) :
    IsAlgebraic ℚ (p.1 k) ∧ IsAlgebraic ℚ (p.2 k) := by
  simp only [allModels,Set.mem_iUnion] at h
  obtain ⟨_,_,_,h⟩ := h
  exact ⟨algebraic_left h k,algebraic_right h k⟩

theorem normalized (hp : sample x y) (hn : wedge x y o i j≠0) :
    (row₁ x y o i j,row₂ x y o i j)∈models o i j := by
  have hd := coordinates hn
  have hs := hd.budget hp.1
  have hb := hp.2.2
  refine ⟨⟨hd.proper hp.1,(cram hn).spans (mem_univ _) (mem_univ _) (mem_univ _),?_⟩,
    cram hn⟩
  unfold short at *
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hs) 2) hb

theorem covers_samples (h : sample x y) :
    ∃ p∈allModels ι, data x y p.1 p.2 := by
  obtain ⟨o,_,i,_,j,_,hn⟩ := h.2.1
  refine ⟨(row₁ x y o i j,row₂ x y o i j),?_,coordinates hn⟩
  simp only [allModels,Set.mem_iUnion]
  exact ⟨o,i,j,normalized h hn⟩

end Transfer

end Directions
