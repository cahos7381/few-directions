/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Algebraic.MixAlgPackage

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Power-growth bounds for arbitrary finite multiplier sets. -/

namespace ComplexGap

namespace MixedMahler

open Wulff Real Polynomial
open scoped Topology Pointwise

variable {d r n k h c m : ℕ} {q : Fin (d+1) → ℂˣ} {S : Finset Chart}
  {A B W : Finset ℂ} {x u : ℂ} {P : ℤ[X]}

open Shape
variable {D j f w : ℕ} {Q : Fin D → ℂˣ} {T E : Finset ℂ} {a y : ℂ} {κ : ℝ}

open IntermediateField

variable {Z : Finset ℂ} {l : ℝ}

/-- Any finite set with a specified infinite-order algebraic group element.
The actual power-growth coefficient is used, with no saturation hypothesis. -/
theorem shape_span (hd : 1≤d) (hκ : 0<κ) (hg : Asymptotic Z d κ)
    (hZ : ∀ z∈Z,z≠0) (hu : u∈generated Z) (hi : Infinite u)
    (hP : P≠0) (hz : aeval u P=0)
    (hf : 0<f) (hph : ∀ z : ℂ,z^f=1 → z∈generated Z)
    (v : Fin r → ℂ) (b : Fin w → ℂ)
    (hb : ∀ i : Fin r,∀ z∈phases f,z*v i ∈ Submodule.span ℚ⟮u⟯ (Set.range b))
    (ha : ∀ g∈S,g.1∈insert 1 Z) (ht : ∀ g∈S,g.2∈Submodule.span ℤ (Words Z v))
    (h : cost d w f P κ<l) (s : ℕ) :
    ∀ᶠ k : ℕ in atTop,∀ W : Finset ℂ,W.card≤s →
      ∃ A : Finset ℂ,W⊆A ∧ A.card=k ∧ (((Two.joint S A).card:ℝ)/k)^d*log k<l := by
  obtain ⟨q,hq⟩ := listing hZ
  have hA : Allowed S q := fun g h => mem_values.mp (by rw [hq];exact ha g h)
  rw [←hq,words_eq] at ht
  obtain ⟨F,⟨B⟩⟩ := package v b ht hb
  have hG : Growth q d κ := by
    simp only [Growth,size,levels_eq,hq]
    exact hg
  have hE : ∀ z∈insert u (phases f),z∈generated Z := by
    intro z he
    rcases mem_insert.mp he with rfl|he
    · exact hu
    exact hph z ((phase_iff hf).mp he)
  obtain ⟨m,x,hx,_,hm⟩ := uniform_denominator hZ hE
  have h₀ : x∈levels q m := by rw [levels_eq,hq];exact hx
  have hu' : x*u∈levels q m := by rw [levels_eq,hq];exact hm u (mem_insert_self ..)
  have hp : ∀ z∈phases f,x*z∈levels q m :=
    fun z h => by rw [levels_eq,hq];exact hm z (mem_insert_of_mem h)
  exact priced F B hA h₀ hu' hp hi hf hP hz hd hκ hG h s

theorem shape (hd : 1≤d) (hκ : 0<κ) (hg : Asymptotic Z d κ)
    (hZ : ∀ z∈Z,z≠0) (hu : u∈generated Z) (hi : Infinite u)
    (hP : P≠0) (hz : aeval u P=0) (v : Fin r → ℂ)
    (ha : ∀ g∈S,g.1∈insert 1 Z) (ht : ∀ g∈S,g.2∈Submodule.span ℤ (Words Z v))
    (h : r*log (Two.M P)*κ*(d:ℝ)^d<l) (s : ℕ) :
    ∀ᶠ k : ℕ in atTop,∀ W : Finset ℂ,W.card≤s →
      ∃ A : Finset ℂ,W⊆A ∧ A.card=k ∧ (((Two.joint S A).card:ℝ)/k)^d*log k<l := by
  refine shape_span hd hκ hg hZ hu hi hP hz (f:=1) one_pos (by simp) v v ?_ ha ht
    (by simpa [cost] using h) s
  intro i z hz
  have hh := (phase_iff (f:=1) one_pos).mp hz
  rw [pow_one] at hh
  rw [hh,one_mul]
  exact Submodule.subset_span ⟨i,rfl⟩

end MixedMahler

end ComplexGap

end Directions.Critical
