/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Metrics.LCMDigits
public import Profile31.Metrics.LCMIntegral

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Polynomial packing for offsets whose dilated differences belong to the window. -/

namespace ComplexGap

namespace LocalSize

variable {K : Type*} [Field K] [NumberField K] {φ : Emb K} {r : K} {H n : ℕ}
  {S : Finset ℂ}

theorem sparse_precise (hr : r≠0) (hS : S⊆offsets (φ r) H n)
    (hs : ∀ b∈S, ∀ c∈S, Window φ r (radius H n) ((φ r)^n*(b-c))) :
    S.card ≤ (4*(2*n*H)+1)^(2*Fintype.card (Emb K)) := by
  have hl : ∀ b : S,
      ∃ t : K, φ t=(φ r)^n*(b:ℂ) ∧ t ∈ Algebra.adjoin ℤ ({r} : Set K) ∧
        ∀ σ : Emb K, ‖σ r‖≤1 → ‖σ t‖ ≤ radius H n :=
    fun b => (offsets_lift hr (hS b.property)).2
  choose t he hm hb using hl
  have hi : Function.Injective t := by
    intro b c hh
    have hh' := congrArg φ hh
    rw [he b,he c] at hh'
    exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero _ ((map_ne_zero φ).mpr hr)) hh')
  apply packed φ t hi
  intro b c
  obtain ⟨x,hx,hy,hσ⟩ := hs _ b.property _ c.property
  have he' : x=t b-t c := by
    apply φ.injective
    change φ x=φ (t b-t c)
    rw [hx,map_sub,he b,he c,mul_sub]
  subst x
  refine ⟨two_sided_integral hr (Subalgebra.sub_mem _ (hm b) (hm c)) hy,?_⟩
  intro σ
  have hh : ((2*n*H:ℕ):ℝ)=radius H n+radius H n := by unfold radius;push_cast;ring
  rw [hh]
  rcases le_total ‖σ r‖ 1 with hu | hu
  · rw [map_sub]
    exact (norm_sub_le ..).trans (add_le_add (hb b σ hu) (hb c σ hu))
  exact (hσ σ hu).trans (le_add_of_nonneg_right (by unfold radius; positivity))

def exponent (K : Type*) [Field K] [NumberField K] (H : ℕ) :=
  (8*H+2)*(2*Fintype.card (Emb K))

theorem sparse (hr : r≠0) (hn : 1≤n) (hS : S⊆offsets (φ r) H n)
    (hs : ∀ b∈S, ∀ c∈S, Window φ r (radius H n) ((φ r)^n*(b-c))) :
    S.card ≤ (n+1)^exponent K H :=
  (sparse_precise hr hS hs).trans (poly _ H hn)

end LocalSize

end ComplexGap

end Directions.Critical
