/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Fibres.FibreInvert

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Fibres

/-! A nonzero commutator can be normalized to a unit translation. -/

open Real

variable {A : Finset ℂ} {q b t : ℂ} {e : ℕ}

theorem transport {f g u : ℂ → ℂ} (hu : Function.Injective u)
    (he : ∀ x, g (u x)=u (f x)) (h : Near A e f) (hg : Function.Injective g) :
    Near (A.image u) e g := by
  refine ⟨hg,?_⟩
  rw [image_image,show g ∘ u = u ∘ f from funext he,←image_image,←image_sdiff _ _ hu,
    card_image_of_injective _ hu]
  exact h.2

theorem normalized (ha : A.Nonempty) (hq : q≠0) (ht : t≠0)
    (hd : Near A e (fun x => q*x+b)) (hu : Step A (4*e) t)
    (hs : FreeTo q (2*⌊(A.card:ℝ)/e⌋₊+1)) :
    let k := (A.card:ℝ)
    0<e ∧ k * (log (k/(4*(e:ℝ)))-1) ≤ (e:ℝ)*(1+log k) := by
  let u := fun x => x/t
  have hi : Function.Injective u := fun _ _ h => (div_left_inj₀ ht).mp h
  have h₁ : Step (A.image u) (4*e) 1 :=
    transport hi (by intro x; unfold u;rw [add_div,div_self ht]) hu
      (fun _ _ h => add_right_cancel h)
  have h₂ : Near (A.image u) e (fun x => q*x+b/t) :=
    transport hi (by intro x; unfold u;ring) hd (fun _ _ h => mul_left_cancel₀ hq (add_right_cancel h))
  have hn := ha.image u
  have hp := step_positive hn h₁
  have hv : 0<e := by omega
  have h := combined hn hq h₂ h₁ hv (by rwa [card_image_of_injective _ hi])
  rw [card_image_of_injective _ hi,Nat.cast_mul,Nat.cast_ofNat] at h
  exact ⟨hv,h⟩

theorem chart_lower {S : Finset Chart} (ha : A.Nonempty) (hs : Active S)
    (h : ∀ z∈S, Near A e (act z)) {g : Chart} (hg : g∈S)
    (ht : Transcendental ℚ g.1) :
    let k := (A.card:ℝ)
    0<e ∧ k * (log (k/(4*(e:ℝ)))-1) ≤ (e:ℝ)*(1+log k) := by
  have h₁ : g.1≠1 := fun he => ht (he.symm ▸ isAlgebraic_one)
  obtain ⟨w,hw,hn⟩ := hs.cross h₁
  exact normalized ha ht.ne_zero hn (h g hg)
    (Step.commutator (hs.regular w hw) ht.ne_zero (h g hg) (h w hw)) (of_transcendental ht _)

end Fibres

end ComplexGap

end Directions.Critical
