import Directions.FieldDegree

/-!
Paper II. Explicit subsequences at two transition ratios.
The first two statements use unrestricted general position. The last one
requires convex position. The integer 1 below is a residue of n/q.
-/

noncomputable section
open Filter Directions Directions.FieldDegree Directions.Arithmetic
open scoped Topology
namespace FieldDegreeAudit

local notation "κ" => Real.exp (-Real.eulerMascheroniConstant)
variable {y : ℝ}

theorem two_mod_six :
    LimitOf (fun j : ℕ => normalized false (3/2) (2*(1+3*j))) y ↔
      y ∈ Set.Icc (3*κ/8) (κ/2) := by
  rw [normalized_general, subsequence]
  change MapClusterPt y atTop (evenDegree 3 1) ↔ _
  rw [jamison_degree_cluster_progression (by decide : 0<3), criticalConstant,
      show excluded 3 1 = 3 by
        norm_num [excluded, Nat.prime_three.primeFactors, Finset.filter_singleton],
      phiRatio, show Nat.totient 3 = 2 by decide]
  have h := Real.exp_pos (-Real.eulerMascheroniConstant)
  have he : κ/(4*(((2:ℕ):ℝ)/((3:ℕ):ℝ))) = 3*κ/8 := by push_cast; ring
  rw [he, min_eq_right (by linarith)]

theorem two_mod_four :
    LimitOf (fun j : ℕ => normalized false (3/2) (2*(1+2*j))) y ↔ y = κ/2 := by
  rw [normalized_general, subsequence]
  change MapClusterPt y atTop (evenDegree 2 1) ↔ _
  rw [jamison_degree_cluster_progression (by decide : 0<2), criticalConstant,
      show excluded 2 1 = 2 by
        norm_num [excluded, Nat.prime_two.primeFactors, Finset.filter_singleton],
      phiRatio, show Nat.totient 2 = 1 by decide]
  have he : κ/(4*(((1:ℕ):ℝ)/((2:ℕ):ℝ))) = κ/2 := by push_cast; ring
  rw [he, min_self, Set.Icc_self, Set.mem_singleton_iff]

open Directions.Arithmetic.Stair in
theorem three_mod_fifteen :
    LimitOf (fun j : ℕ => normalized true (5/3) (3*(1+5*j))) y ↔
      y ∈ Set.Icc (5*κ/24) (κ/4) := by
  rw [normalized_convex, subsequence, show (5:ℝ)/3 = edge (2+1) by norm_num [edge]]
  change MapClusterPt y atTop (atJump 2 5 1 (sequence ConvexCount (edge (2+1)))) ↔ _
  rw [(jamison_staircase_progression (x:=y) (by decide : 0<2) (by decide : 0<5) 1).1]
  have hp : Nat.Prime 5 := by decide
  have he : excluded 5 1 = 5 := by
    norm_num [excluded, hp.primeFactors, Finset.filter_singleton]
  have h := Real.exp_pos (-Real.eulerMascheroniConstant)
  have h₁ : level 2 = κ/4 := by norm_num [level]; ring
  have h₂ : base (2+1) 5 1 = 5*κ/24 := by
    rw [base, he, phiRatio, show Nat.totient 5 = 4 by decide]
    push_cast
    ring
  rw [h₁, h₂, min_eq_right (by linarith)]

end FieldDegreeAudit

#print axioms FieldDegreeAudit.two_mod_six
#print axioms FieldDegreeAudit.two_mod_four
#print axioms FieldDegreeAudit.three_mod_fifteen
#print axioms Directions.FieldDegree.staircase
#print axioms Directions.FieldDegree.finite_minimum
#print axioms Directions.FieldDegree.unrestricted
#print axioms Directions.jamison_staircase_progression
#print axioms Directions.jamison_field_conic_minimum
#print axioms Directions.jamison_lattice_convex_minimum
