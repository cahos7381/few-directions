/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.FourMarks

/-!
# No finite set contains semilinear copies of all ten-point torsion graphs
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


open Complex _root_.Fourteen.Torsion

namespace TracePole
variable {q : ℕ} {z : ℂ} {X : Finset ℂ} {F : Form}

def Fits (A X : Finset ℂ) : Prop :=
  ∃ (σ : ℂ ≃+* ℂ) (F : Form), F.Proper ∧ ∀ x ∈ A, ∃ y ∈ X, F.Holds (σ x) y

theorem mark (hq : 3 ≤ q) (hz : IsPrimitiveRoot z (6*q)) (ha : Fits (vertices q z) X) :
    ∃ t : Ticket X, ∃ x F, Marked q t x F := by
  obtain ⟨σ,F,hf,h⟩ := ha
  have h₀ : -1 ∈ vertices q z := mem_image.mpr ⟨3*q,by simp [exponents],half hq hz⟩
  have h₁ : z^q*z ∈ vertices q z :=
    mem_image.mpr ⟨q+1,by simp [exponents],pow_succ _ _⟩
  obtain ⟨a,ha,ha'⟩ := h 1 (endpoints q z).1
  obtain ⟨b,hb,hb'⟩ := h (-1) h₀
  obtain ⟨c,hc,hc'⟩ := h z (endpoints q z).2
  obtain ⟨d,hd,hd'⟩ := h (z^q*z) h₁
  rw [map_one] at ha'
  rw [map_neg,map_one] at hb'
  rw [map_mul] at hd'
  have hu : σ (z^q) ∈ roots 6 := by
    rw [mem_roots (by decide),←map_pow,←pow_mul,mul_comm,hz.pow_eq_one,map_one]
  have hv : σ (z^q) ≠ 1 := fun he =>
    hz.pow_ne_one_of_pos_of_lt (by omega : q≠0) (by omega) (σ.injective (by rw [he,map_one]))
  have ho : IsPrimitiveRoot (σ z) (6*q) := by
    refine ⟨by rw [← map_pow,hz.pow_eq_one,map_one],?_⟩
    intro n hn
    exact hz.dvd_of_pow_eq_one n (σ.injective (by rw [map_pow,hn,map_one]))
  exact ⟨(⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩,⟨_,hu⟩),_,_,ho,hv,hf,ha',hb',hc',hd'⟩

theorem avoids (X : Finset ℂ) (N : ℕ) :
    ∃ q : ℕ, N<q ∧ 10<q ∧ ∀ z : ℂ, IsPrimitiveRoot z (6*q) → ¬ Fits (vertices q z) X := by
  by_contra! h
  have he (i : ℕ) : ∃ t : Ticket X, ∃ x F, Marked (N+11+i) t x F := by
    obtain ⟨z,hz,ha⟩ := h (N+11+i) (by omega) (by omega)
    exact mark (by omega) hz ha
  choose T x F hT using he
  obtain ⟨i,j,hij,ht⟩ := Finite.exists_ne_map_eq_of_infinite T
  have h₁ := hT i
  rw [ht] at h₁
  have := h₁.unique (hT j)
  omega

/-- A ten-point torsion intersection escaping every specified finite target,
even if only containment after a semilinear projectivity is required. -/
theorem infinitely_many (X : Finset ℂ) :
    ∃ (A : Finset ℂ) (F : Form), F.Proper ∧ F.Mixed ∧ torsion F = (A : Set ℂ) ∧
      A.card=10 ∧ ¬ Fits A X ∧ ¬ ∃ B, Extremal B ∧ A ⊆ B := by
  obtain ⟨q,_,hq,h⟩ := avoids X 0
  let z := Apex.edge (6*q)
  have hz : IsPrimitiveRoot z (6*q) := Apex.edge_root (by omega)
  exact ⟨_,_,proper (by omega) hz,mixed (by omega) hz,full_ten (by omega) hz (by omega),
    vertices_card (by omega) hz,h z hz,no_completion hz hq⟩

theorem no_finite_list (S : Finset (Finset ℂ)) :
    ∃ (A : Finset ℂ) (F : Form), F.Proper ∧ F.Mixed ∧ torsion F = (A : Set ℂ) ∧
      A.card=10 ∧ ∀ B ∈ S, ¬ Semilinear A B := by
  obtain ⟨A,F,hf,hg,ht,hc,hn,_⟩ := infinitely_many (S.biUnion id)
  refine ⟨A,F,hf,hg,ht,hc,?_⟩
  rintro B hb ⟨σ,_,G,hG,hs⟩
  refine hn ⟨σ,G,hG,?_⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := hs _ (mem_image_of_mem σ hx)
  exact ⟨y,mem_biUnion.mpr ⟨B,hb,hy⟩,he⟩

end TracePole

end Fourteen
