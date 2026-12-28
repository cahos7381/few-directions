module

public import Directions.Reduction.LancetEnvelope

/-!
# A family of perturbed cubic moments at a sublinear sampling scale
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Lancet

open scoped Classical Matrix
open Wiring Jet Polynomial Plex
variable {P S A B : Finset ℂ} {x y t z : ℂ} {d : ℝ} {m n l k r : ℕ}

open Filter

/-- Different choices of the perturbation yield different polynomials, but
all perturbations in the family are constant in the complex parameter. -/
structure Sample where
  points : Finset ℂ
  size : ℕ
  factors : Fin size → Fin size → ℂ
  allowed : Set (Matrix (Fin size) (Fin size) ℂ)

def family (u : Sample) : Set ℂ[X] :=
  (fun Z => (table u.points u.size u.factors Z).det) '' u.allowed

def scale (u : Sample) : ℝ := (u.size : ℝ)*u.points.card

def good (u : Sample) :=
  Regular u.points ∧ 0 < u.points.card ∧ 0 < u.size ∧ ∀ Z ∈ u.allowed, Z.rank < u.size

theorem scale_pos {u : Sample} (hg : good u) : 0 < scale u := by
  exact mul_pos (Nat.cast_pos.mpr hg.2.2.1) (Nat.cast_pos.mpr hg.2.1)

theorem necessary_size {u : Sample} (hg : good u)
    {p : ℂ[X]} (hu : p ∈ family u) (ht : t.im ≠ 0) (hv : 0 < ‖p.eval t‖) :
    3*u.points.card ≤ 2*u.size + 2*(lines u.points).card+1 := by
  obtain ⟨Z,hZ,rfl⟩ := hu
  change 0 < ‖(evalRingHom t) (table u.points u.size u.factors Z).det‖ at hv
  rw [RingHom.map_det,table_eval hg.1 ht] at hv
  exact nonzero_bound hg.1 ht (hg.2.2.2 Z hZ) (norm_pos_iff.mp hv)

theorem degree_excess {u : Sample} (hg : good u)
    {p : ℂ[X]} (hu : p ∈ family u) {δ : ℝ} (hd : 0 < δ)
    (h : (u.size:ℝ) ≤ δ*u.points.card)
    (he : 2*((lines u.points).card:ℝ)+3 ≤ (3+δ)*u.points.card) :
    (p.natDegree : ℝ) ≤ 2*δ*scale u := by
  obtain ⟨Z,hZ,rfl⟩ := hu
  have hs : ((u.size-1:ℕ):ℝ) ≤ δ*u.points.card :=
    le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) h
  have hx : ((2*(lines u.points).card+3-3*u.points.card:ℕ):ℝ) ≤ δ*u.points.card := by
    by_cases hn : 3*u.points.card ≤ 2*(lines u.points).card+3
    · rw [Nat.cast_sub hn]
      push_cast
      linarith
    · rw [Nat.sub_eq_zero_of_le (not_le.mp hn).le,Nat.cast_zero]
      positivity
  apply (Nat.cast_le (α:=ℝ)).mpr (degree hg.1 hg.2.1 u.factors Z) |>.trans
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  unfold scale
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) u.size),
    mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) u.size)]

end Lancet

end Directions
