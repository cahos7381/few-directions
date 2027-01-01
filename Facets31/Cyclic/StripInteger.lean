/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.StripMain

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Strip

/-! Integrality of the leading constant throughout the first logarithmic class. -/

open IntermediateField Real LocalSize Fibres
variable {A : Finset ℂ} {T : Finset Point} {p z w : Point} {q : ℂ}
variable {V : Finset ℂ}

open GrowthTypes Cyclic
variable {N : ℕ} {x : ℂ}

def Coefficient (T : Finset Point) (D : ℕ) :=
  ∀ mark : ℕ → Bool,
    Tendsto (fun k : ℕ => (leastExcess T k (mark k):ℝ)*log k/((k:ℝ)*log (log k)))
          atTop (nhds (D:ℝ))

theorem Coefficient.unique {D D' : ℕ} (h : Coefficient T D) (h' : Coefficient T D') :
    D=D' := by
  exact_mod_cast tendsto_nhds_unique (h (fun _ => false)) (h' (fun _ => false))

theorem integral_rank (ht : Admissible T) (hl : Law T 1 true) :
    ∃ a b V, ChartData T a b V ∧ Transcendental ℚ (a.2/b.2) ∧
      1≤rank T a b V ∧ Coefficient T (rank T a b V) := by
  obtain ⟨d,g,p,h,hh⟩ := GrowthTypes.classification ht
  rcases hh with ⟨hs,hr⟩|⟨_,hr⟩
  · have he := (hr.unique hl).1
    subst d
    have eg : (fun _ : Fin 1 => g 0) = g := funext fun i =>
      congrArg g (Subsingleton.elim _ i)
    obtain ⟨a,b,N,hb,V,hv,hd,_,hlim⟩ := cyclic_limits ht h.anchor (h.nonzero ht 0)
      (by rw [eg];exact hs)
    obtain ⟨z,hz,he⟩ := h.realized 0
    have hn : Transcendental ℚ (a.2/b.2) := by
      intro hi
      apply h.independent.transcendental 0
      rw [←he]
      exact ratios hb hi _ h.anchor _ hz
    exact ⟨a,b,V,hv,hn,hd,hlim hn⟩
  have := (hr.unique hl).2
  contradiction

theorem quantized (ht : Admissible T) (hl : Law T 1 true) :
    ∃! D : ℕ, 1≤D ∧ Coefficient T D := by
  obtain ⟨_,_,_,_,_,hr,h⟩ := integral_rank ht hl
  exact ⟨_,⟨hr,h⟩,fun _ he => he.2.unique h⟩


end Strip

end Levels

end ComplexGap

end Directions.Critical
