module

public import Directions.Reduction.OccupancyChargeTriangle

/-!
# A weighted direction inequality from any noncollinear triple
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

variable {w M : ℂ → ℕ} {r t : ℕ}

theorem pay_budget (hm : capacity V w M) (a b c : ℂ) (hd : d ∈ codes V) :
    ∑ x∈V, pay V w a b c d x ≤ M d := by
  by_cases h : 2 ≤ (midLine V a b c d).card
  · have hs : midLine V a b c d ⊆ V := filter_subset ..
    have hh (x : ℂ) : pay V w a b c d x =
        if x ∈ midLine V a b c d then w x else 0 := by simp [pay,h]
    simp_rw [hh]
    rw [sum_ite_mem,inter_eq_right.mpr hs]
    exact hm d hd _ hs h (fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  simp [pay,h]

theorem triangle_mass (hm : capacity V w M) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ht : turn a b c ≠ 0) :
    (∑ x∈V, w x) + (w a + w b + w c) ≤ ∑ d∈codes V, M d := by
  have hs : ({a,b,c} : Finset ℂ) ⊆ V :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have h := sum_le_sum (s:=V) (fun x hx => pay_point w ha hb hc hab hac hbc ht hx)
  rw [sum_add_distrib,sum_ite_mem,inter_eq_right.mpr hs,
    sum_insert (show a ∉ ({b,c} : Finset ℂ) by simp [hab,hac]),sum_pair hbc,
    ← add_assoc (w a),sum_comm (s:=V) (t:=codes V)] at h
  exact h.trans (sum_le_sum (fun _ hd => pay_budget hm a b c hd))

end Occupancy
end Directions
