/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Metrics.LCMSparse

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Frames for every nonzero algebraic multiplier, including algebraic nonintegers. -/

namespace ComplexGap

namespace LocalSize

variable {K : Type*} [Field K] [NumberField K] (φ : Emb K) {r : K} {n H : ℕ}

/-- Explicit neighbourhoods in the field model. -/
def number_frame (hr : r≠0) (hH : 1≤H) (hn : 1≤n) :
    Frame (φ r) n (colours K) ((n+1)^exponent K H) (offsets (φ r) H n) := by
  have hp : 0<radius H n := by
    have h₁ : 0<H := hH
    have h₂ : 0<n := hn
    unfold radius
    positivity
  exact {
    small := Window φ r (radius H n)
    large := Window φ r (3*radius H n)
    zero := Window.zero _ _ hp.le
    neg := fun _ hx => hx.neg
    enlarge := fun _ hx => hx.mono (by linarith)
    opposite := fun _ hx => hx.neg
    cover := cover _ _ hp
    control := fun _ hb _ hc _ hx => control hr hb hc hx
    sparse := fun _ hS hs => sparse hr hn hS hs
  }

/-- The covering and polynomial constants can both be chosen in terms of the field. -/
theorem uniform_frames {q : ℂ} (hq : q≠0) (hi : IsAlgebraic ℚ q) :
    ∃ d : ℕ, ∀ H : ℕ, 1≤H → ∀ n : ℕ, 1≤n →
      Nonempty (Frame q n (13^(2*d)) ((n+1)^((8*H+2)*(2*d))) (offsets q H n)) := by
  let F := IntermediateField.adjoin ℚ ({q} : Set ℂ)
  have hF : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hi.isIntegral
  have hK : NumberField F := NumberField.of_module_finite ℚ F
  let r : F := ⟨q,IntermediateField.mem_adjoin_simple_self ℚ q⟩
  have hr : r≠0 := (map_ne_zero F.val).mp hq
  refine ⟨Fintype.card (Emb F),?_⟩
  intro H hH n hn
  rw [←count_colours]
  exact ⟨number_frame F.val hr hH hn⟩

theorem algebraic_frames {q : ℂ} (hq : q≠0) (hi : IsAlgebraic ℚ q)
    (H : ℕ) (hH : 2≤H) :
    ∃ D c : ℕ, 0<D ∧ ∀ n : ℕ, 1≤n →
      Nonempty (Frame q n D ((n+1)^c) (offsets q H n)) := by
  obtain ⟨d,h⟩ := uniform_frames hq hi
  exact ⟨13^(2*d),(8*H+2)*(2*d),by positivity,h H (by omega)⟩

end LocalSize

end ComplexGap

end Directions.Critical
