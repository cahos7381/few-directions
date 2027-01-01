/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Cyclic.StripLimit
public import Profile31.TypeMain
public import Facets31.Cyclic.CGCyclicCanonical

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Strip

open IntermediateField Real LocalSize Fibres
variable {A : Finset ℂ} {T : Finset Point} {p z w : Point} {q : ℂ}
variable {V : Finset ℂ}

open GrowthTypes Cyclic
variable {N : ℕ} {x : ℂ}

theorem not_flat (ht : Admissible T) : ¬Flat T := by
  obtain ⟨p,hp,z,hz,w,hw,he⟩ := ht.triangle
  exact fun hh => he (hh _ hp _ hz _ hw)

theorem of_band (h : Band T p z N) :
    ChartData T p z (domain T (p.2/z.2) N) := by
  have hd : p.2≠z.2 := fun he => h.infinite.ne_one (by rw [he,div_self (h.external _ h.last)])
  exact ⟨⟨h.external,h.first,h.last,hd⟩,domain_one T _ h.pos,
    fun _ h' => ((mem_domain h.pos).mp h').1,h.step⟩

theorem ratios (h : Band T p z N) (hi : IsAlgebraic ℚ (p.2/z.2)) :
    ∀ a∈T, ∀ b∈T, IsAlgebraic ℚ (a.2/b.2) := by
  have ha (w : Point) (hw : w∈T) : IsAlgebraic ℚ (p.2/w.2) := by
    obtain ⟨j,_,hj⟩ := h.weights w hw
    exact IsAlgebraic.of_pow h.pos (hj.symm ▸ hi.pow j)
  intro a ha' b hb
  rw [←div_div_div_cancel_left₀ _ _ (h.external _ h.first)]
  rw [div_eq_mul_inv]
  exact (ha b hb).mul (ha a ha').inv

theorem cyclic_limits (ht : Admissible T) (hp : p∈T) (hx : x≠0)
    (hh : Pure T p (fun _ : Fin 1 => x)) :
    ∃ a b N, Band T a b N ∧ ∃ V : Finset ℂ, ChartData T a b V ∧
      1≤rank T a b V ∧
      (IsAlgebraic ℚ (a.2/b.2) → ∀ mark : ℕ → Bool,
        Tendsto (fun k : ℕ => (leastExcess T k (mark k):ℝ)*log k/k) atTop
          (nhds (rank T a b V*log (weightedMass (a.2/b.2))))) ∧
      (Transcendental ℚ (a.2/b.2) → ∀ mark : ℕ → Bool,
        Tendsto (fun k : ℕ => (leastExcess T k (mark k):ℝ)*log k/((k:ℝ)*log (log k)))
          atTop (nhds (rank T a b V:ℝ))) := by
  obtain ⟨a,b,N,h⟩ := Cyclic.band ht hp hx hh
  have hd := of_band h
  exact ⟨a,b,N,h,_,hd,hd.positive (not_flat ht),hd.algebraic,hd.transcendental (not_flat ht)⟩


end Strip

end Levels

end ComplexGap

end Directions.Critical
