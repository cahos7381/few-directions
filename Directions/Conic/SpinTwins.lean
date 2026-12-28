module

public import Directions.Conic.SpinTwinRows

/-!
# Attaining the second boundary for every large enough even order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring Wiring.Local Grid Phase
variable {P Q V X S : Finset ℂ} {A : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z g p q w : ℂ} {a b c : ℝ} {i j k n m h r l : ℕ} {F G L : PlaneMap}

theorem twin_trial (hk : 3≤k) (hh : 2*k-1≤h) (hg : IsPrimitiveRoot g (2*h)) :
    Trial (pairedArc g k) g (2*h) (2*k) (2*(2*k)-4) (h+(k-2)) := by
  exact ⟨paired_unit hg (by omega) _,paired_size hg (by omega),paired_count hg hk hh,
    mem_paired.mpr ⟨0,by omega,.inl (pow_zero _)⟩,
    mem_paired.mpr ⟨1,by omega,.inl (pow_one _)⟩,cross_rows hg hk (by omega)⟩

theorem two_runs (hn : 5≤n) (hh : 2*n-2≤h) (he : Even n) (hf : Even h) :
    Realized n (2*n-4) 2 h := by
  obtain ⟨k,hk⟩ := he
  obtain ⟨q,hq⟩ := hf
  have hn' : 3≤k := by omega
  have hh' : 2*k-1≤q := by omega
  rw [show n=2*k by omega,show h=2*q by omega]
  exact realize_trial (r:=q+(k-2)) (by omega) (by omega)
    (fun g hg => ⟨pairedArc g k,twin_trial hn' hh' hg⟩)

theorem gap_four (hn : 5≤n) (he : Even n) : Obstruction n (2*n-4) :=
  (two_runs hn (le_refl _) he ⟨n-1,by omega⟩).obstruction (by omega) (by omega)

end Turn

end Directions
