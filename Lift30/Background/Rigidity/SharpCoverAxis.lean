module

public import Lift30.Background.Rigidity.SharpCoverWeight

/-!
# At equality all the extra pairs lie on one axis
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure.Cover

open scoped Classical Pointwise
open Energy Incidence CompleteViews.Rates
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}
variable {c d p q : G} {l i j : ℕ}
variable {H X Y U V : Finset G}
theorem Edge.axis (f : Edge A) : ∃ c, Axis A c := by
  have hl := f.depth
  have hw := f.tight
  have hh : ∃ z∈A*A, 2*lost A≤excess A z+2 := by
    by_contra! hg
    have hv (z) : excess A z≤2*lost A-4 := by
      by_cases hz : z∈A*A
      · have := hg z hz
        obtain ⟨r,hr⟩ := even_excess A z
        omega
      have hv : z∉restricted A := fun h => hz (restricted_subset _ h)
      rw [excess,empty hv,card_empty]
      omega
    have h := spread_le hv
    rw [Nat.sub_mul] at h
    have hu : 4*(2*lost A)≤2*lost A*(2*lost A) := Nat.mul_le_mul_right _ (by omega)
    have hm := Nat.sub_add_cancel hu
    nlinarith
  obtain ⟨z,hz,he⟩ := hh
  refine ⟨z,⟨by omega,?_⟩⟩
  have hv := excess_le A z
  by_contra hn
  have ht : excess A z+2=2*lost A := by
    obtain ⟨r,hr⟩ := even_excess A z
    omega
  have hc := split_spread hz
  rw [show 2*lost A-excess A z=2 by omega] at hc
  nlinarith [congrArg (·^2) ht]

theorem Edge.endpoints_all (f : Edge A) (hc : Axis A c) : endpoints A c=A := by
  refine eq_of_subset_of_card_le (filter_subset ..) ?_
  rw [hc.size,f.size]

theorem Edge.full_pair (f : Edge A) (hc : Axis A c) (hx : x∈A) : c/x∈A :=
  (paired_mem.mp (mate_mem.mp ((f.endpoints_all hc).symm.subset hx)).1).2

theorem Edge.fixed_free (f : Edge A) (hc : Axis A c) (hx : x∈A) : x*x≠c :=
  (mate_mem.mp ((f.endpoints_all hc).symm.subset hx)).2

theorem Edge.index (f : Edge A) :
    (restricted A).card=2*lost A^2+2*lost A+1 := by
  have h := budget A
  have hv := f.size
  nlinarith [congrArg (·^2) hv]

end Pressure.Cover

end Directions
