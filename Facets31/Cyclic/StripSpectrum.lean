/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.StripTrichotomy

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Strip

open Real Fibres GrowthTypes
variable {d k : ℕ} {b : Bool} {T : Finset Point}

open Spectrum

theorem positive_base : ∃ t : ℝ, 0<t ∧ Transcendental ℚ (t:ℂ) := by
  obtain ⟨q,hq,hi,hp⟩ := Examples.independent 1
  refine ⟨(q 0).re,hp _,?_⟩
  have he := Complex.re_add_im (q 0)
  rw [hi,Complex.ofReal_zero,zero_mul,add_zero] at he
  rw [he]
  exact hq.transcendental _

theorem positive_examples {r D : ℕ} (hr : 3≤r) (hd : 1≤D) {t : ℝ} (ht : 0<t)
    (hx : Transcendental ℚ (t:ℂ)) :
    let T := points t D (r-2)
    T.card=r ∧ RealModel.RealTemplate T ∧ (∀ z∈T, 0<z.2.re) ∧ Admissible T ∧
      Law T 1 true ∧ Coefficient T D := by
  have hm : 0<r-2 := by omega
  have h := real t D (r-2) ht
  have hi := trans_infinite hx
  exact ⟨(cardinal hd hi).trans (Nat.sub_add_cancel (by omega)),h.1,h.2,
    active hd hm hx.ne_zero hi,law hd hm hx,coefficient hd hm hx⟩

theorem finite_spectrum (r D : ℕ) :
    (∃ T : Finset Point, T.card=r ∧ RealModel.RealTemplate T ∧
      (∀ z∈T, 0<z.2.re) ∧ Admissible T ∧ Coefficient T D) ↔ 3≤r := by
  constructor
  · rintro ⟨T,rfl,_,_,ht,_⟩
    exact external_three ht
  intro hr
  by_cases h : 1≤D
  · obtain ⟨t,ht,hx⟩ := positive_base
    obtain ⟨hc,h₁,h₂,ha,_,hh⟩ := positive_examples hr h ht hx
    exact ⟨_,hc,h₁,h₂,ha,hh⟩
  obtain rfl : D=0 := by omega
  obtain ⟨T,hc,h₁,h₂,ha,hh⟩ := (real_example_iff 1 r false).mpr ⟨by decide,by omega⟩
  exact ⟨T,hc,h₁,h₂,ha,algebraic_scale hh⟩

theorem unbounded_spectrum (r : ℕ) :
    (∃ T : Finset Point, T.card=r ∧ RealModel.RealTemplate T ∧
      (∀ z∈T, 0<z.2.re) ∧ Admissible T ∧ ∀ mark,
        Tendsto (normalized T mark) atTop atTop) ↔ 3≤r := by
  constructor
  · rintro ⟨T,rfl,_,_,ht,_⟩
    exact external_three ht
  intro hr
  obtain ⟨T,hc,h₁,h₂,ha,hh⟩ := (real_example_iff 2 r true).mpr ⟨by decide,by omega⟩
  exact ⟨T,hc,h₁,h₂,ha,larger hh le_rfl⟩


end Strip

end Levels

end ComplexGap

end Directions.Critical
