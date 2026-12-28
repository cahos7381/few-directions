module

public import Directions.NearMinimum.TwinOrbit

/-!
# The perpendicular pair and the two deletion counts

The perpendicular axis meets the polygon exactly when its order
is 2 modulo 4. Both perpendicular vertices are extreme.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Twin

open Apex

variable {h r : ℕ} {x : ℂ} {D : Finset ℂ}

def perp (h r : ℕ) := I * bisector h r

theorem Admissible.square_perp (a : Admissible h r) :
    perp h r ^ 2 = -code (pole h r) := by
  rw [perp,mul_pow,I_sq,step_bisector a.pos,neg_one_mul,a.axis_eq]

theorem Admissible.unit_perp (a : Admissible h r) : ‖perp h r‖ = 1 := by
  rw [perp,norm_mul,norm_I,a.unit,one_mul]

theorem Admissible.bisector_pow (a : Admissible h r) : bisector h r ^ h = -1 := by
  have hh : (bisector h r ^ h)^2 = 1^2 := by
    rw [←pow_mul,mul_comm,pow_mul,step_bisector a.pos,
      (mem_roots a.pos).mp (edge_pow a.pos r),one_pow]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hh).resolve_left fun e =>
    no_axis_square a.pos a.even a.odd ((mem_roots a.pos).mpr e) (step_bisector a.pos)

theorem Admissible.perp_mem (a : Admissible h r) :
    perp h r ∈ roots h ↔ h%4 = 2 := by
  obtain ⟨j,hj⟩ := a.even
  have eq : h = 2*j := by omega
  have hi : I^h = (-1)^j := by rw [eq,pow_mul,I_sq]
  rw [mem_roots a.pos,perp,mul_pow,hi,a.bisector_pow]
  rcases Nat.even_or_odd j with he|ho
  · rw [he.neg_one_pow]
    rw [Nat.even_iff] at he
    norm_num;omega
  rw [ho.neg_one_pow]
  rw [Nat.odd_iff] at ho
  norm_num;omega

theorem Admissible.no_inner_perp (a : Admissible h r) :
    x ∈ innerPoints (config h (pole h r)) → x^2 ≠ -code (pole h r) := by
  intro hx he
  have hq : (perp h r * conj (pole h r)).re = 0 := by
    rw [Short.projection,perp,mul_assoc,unit_conj a.unit,mul_one,I_re,zero_div]
  have hx' : (x * conj (pole h r)).re = 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (he.trans a.square_perp.symm) with e|e
    · rwa [e]
    rw [e,neg_mul,neg_re,hq,neg_zero]
  rw [a.valid.inner_eq,mem_union,mem_arc,mem_arc,map_neg,mul_neg,neg_re,hx'] at hx
  norm_num at hx

theorem Admissible.perp_count (a : Admissible h r) :
    ((roots h).filter (fun x => x^2 = -code (pole h r))).card =
      if h%4 = 2 then 2 else 0 := by
  let z := perp h r
  have hx (x : ℂ) : x^2 = -code (pole h r) ↔ x = z ∨ x = -z := by
    rw [←a.square_perp];exact sq_eq_sq_iff_eq_or_eq_neg
  split
  next hs =>
    have hm := a.perp_mem.mpr hs
    have he : (roots h).filter (fun x => x^2 = -code (pole h r)) = {z,-z} := by
      ext x
      rw [mem_filter,hx,mem_insert,mem_singleton]
      refine and_iff_right_of_imp ?_
      rintro (rfl|rfl)
      · exact hm
      exact a.valid.neg hm
    rw [he,pair_card a.unit_perp]
  next hs =>
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro x h'
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h'
    apply hs
    apply a.perp_mem.mp
    rcases (hx x).mp h₂ with rfl|rfl
    · exact h₁
    simpa [z] using a.valid.neg h₁


def outer (h : ℕ) (p : ℂ) := roots h \ innerPoints (config h p)

open scoped Classical in
theorem Admissible.inside_count (a : Admissible h r) (hh : 8 ≤ h) :
    4 * ((innerPoints (config h (pole h r))).image (deletion h (pole h r))).card =
      2*(r-1) := by
  let p := pole h r
  have hs : ∀ x ∈ innerPoints (config h p), orbit p x ⊆ innerPoints (config h p) := by
    intro x hx y hy
    have h₁ := a.valid.inner_sub hx
    have h₂ := a.valid.orbit_sub h₁ hy
    exact (a.valid.same_interior h₁ h₂ ((a.valid.deletion_iff hh h₁).mpr hy)).mp hx
  have he : ((innerPoints (config h p)).filter (fun x => x^2 = -code p)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    exact a.no_inner_perp (mem_filter.mp hx).1 (mem_filter.mp hx).2
  rw [a.orbit_count hh a.valid.inner_sub hs,he,card_empty,a.inner a.valid,add_zero]

open scoped Classical in
theorem Admissible.outside_count (a : Admissible h r) (hh : 8 ≤ h) :
    4 * ((outer h (pole h r)).image (deletion h (pole h r))).card =
      h - 2*(r-1) + (if h%4 = 2 then 2 else 0) := by
  let p := pole h r
  have hs : ∀ x ∈ outer h p, orbit p x ⊆ outer h p := by
    intro x hx y hy
    obtain ⟨h₁,h₃⟩ := mem_sdiff.mp hx
    have h₂ := a.valid.orbit_sub h₁ hy
    refine mem_sdiff.mpr ⟨h₂,?_⟩
    exact fun h => h₃ ((a.valid.same_interior h₁ h₂ ((a.valid.deletion_iff hh h₁).mpr hy)).mpr h)
  have he : (outer h p).filter (fun x => x^2 = -code p) =
      (roots h).filter (fun x => x^2 = -code p) := by
    ext x
    rw [outer,mem_filter,mem_sdiff,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun hx => a.no_inner_perp hx h.2⟩,h.2⟩⟩
  rw [a.orbit_count (D := outer h p) hh sdiff_subset hs,he,a.perp_count,outer,
    card_sdiff_of_subset a.valid.inner_sub,card_roots a.pos,a.inner a.valid]

end Twin

end Directions
