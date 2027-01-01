/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Volume.TVGain

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Volume

open Label Module
open scoped Pointwise Topology

variable {d n m k : ℕ} {B : Finset (Grid d)}
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {A S T : Finset V} {x y v : V} {f h : V →ₗ[ℚ] ℚ}

/-- The iterated Freiman dimension bound for a finite spanning set of
homogeneous points over the rationals. -/
theorem homogeneous [Module.Finite ℚ V] (hd : finrank ℚ V = d+1)
    (hh : ∀ x∈S,h x=1) (ht : Submodule.span ℚ (S : Set V)=⊤) (n : ℕ) :
    (n+1+d).choose d + (S.card-d-1)*(n+d).choose d ≤ ((n+1) • S).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : finrank ℚ V < S.card
    · obtain ⟨v,hv,hA,ha⟩ := gain hd he hh ht n
      have hI := ih (S.erase v) (erase_ssubset hv)
        (fun x hx => hh _ (mem_of_mem_erase hx)) hA
      have hc : S.card - d - 1 = (S.erase v).card - d - 1 + 1 := by
        rw [card_erase_of_mem hv]
        omega
      rw [hc,add_mul,one_mul,←add_assoc]
      exact (Nat.add_le_add_right hI _).trans ha
    rw [show S.card - d - 1 = 0 by omega,zero_mul,add_zero]
    exact simplex hd ht _

end Toric.Volume

end ComplexGap


end Directions.Critical
