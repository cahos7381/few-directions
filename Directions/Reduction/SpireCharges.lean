module

public import Directions.Reduction.SpireTransform

/-!
# The real slope measure charged by the entire determinant
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Spire

open scoped Classical Matrix
open Wiring Jet Polynomial Plex
variable {P A : Finset ℂ} {x y t z : ℂ} {d : ℝ} {l k : ℕ} {σ ψ : ℂ → ℂ}

variable {B U : Finset ℂ}

def signs (B : Finset ℂ) (x : ℂ) : ℂ := if x ∈ B then 1 else -1

def mono (A : Finset ℂ) (σ : ℂ → ℂ) :=
  A.offDiag.filter fun e => σ e.1 + σ e.2 ≠ 0

def forward (A : Finset ℂ) (σ : ℂ → ℂ) :=
  (mono A σ).filter fun e => e.1.re < e.2.re

theorem mem_mono {e : ℂ × ℂ} :
    e ∈ mono A σ ↔ e.1 ∈ A ∧ e.2 ∈ A ∧ e.1 ≠ e.2 ∧ σ e.1 + σ e.2 ≠ 0 := by
  simp only [mono,mem_filter,mem_offDiag,and_assoc]

theorem signs_mono (h : Disjoint B U) :
    mono (B ∪ U) (signs B) = B.offDiag ∪ U.offDiag := by
  ext ⟨x,y⟩
  by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
  · have hn := disjoint_left.mp h hx
    simp [mem_mono,signs,hx,hy,hn]
  · have hn := disjoint_left.mp h hx
    simp [mem_mono,signs,hx,hy,hn]
  · have hn := disjoint_left.mp h hy
    simp [mem_mono,signs,hx,hy,hn]
  · simp [mem_mono,signs,hx,hy]

theorem links_fiber (A : Finset ℂ) (σ : ℂ → ℂ) (d : ℝ) :
    links A σ d = (forward A σ).filter (fun e => slope e.1 e.2 = d) := by
  ext ⟨x,y⟩
  simp only [links,forward,mem_filter,mem_product,mem_mono]
  by_cases he : x = y
  · simp [he]
  tauto

theorem oriented_sum (A : Finset ℂ) (σ : ℂ → ℂ) (f : ℝ → ℝ) :
    ∑ d ∈ slopeSet A, ((links A σ d).card:ℝ) * f d =
      ∑ e ∈ forward A σ, f (slope e.1 e.2) := by
  have h : ∀ e ∈ forward A σ, slope e.1 e.2 ∈ slopeSet A := by
    intro e he
    obtain ⟨hx,hy,hn,-⟩ := mem_mono.mp (mem_filter.mp he).1
    exact (show Edge A (tick A e.1 e.2) e.1 e.2 from ⟨hx,hy,hn,rfl⟩).mem
  rw [← sum_fiberwise_of_maps_to (s := forward A σ) (t:=slopeSet A) (g := fun e : ℂ × ℂ => slope e.1 e.2) h
    (fun e : ℂ × ℂ => f (slope e.1 e.2))]
  apply sum_congr rfl
  intro d _
  rw [links_fiber,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl (fun e he => congrArg f (mem_filter.mp he).2.symm)

end Spire

end Directions
