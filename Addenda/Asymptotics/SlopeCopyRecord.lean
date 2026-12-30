module

public import Addenda.Asymptotics.SlopeCopyArc

/-!
# Preserving equality and every relative comparison of circle labels
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Copy

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid
open Real (pi)
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ} {a b d r : ℝ}
    {n m i j k l N : ℕ} {F L : PlaneMap} {ι : Type}
    {f h : ι → ℝ} {p q e : ι → ℂ}


def record (A : Finset ℂ) (f h : ℂ → ℝ) :=
  ∀ i∈A,∀ j∈A,∀ k∈A,∀ l∈A, sums f i j ≤ sums f k l ↔ sums h i j ≤ sums h k l

def turns (c x : ℂ) := Int.fract (Approximation.phase (x/c))

theorem turns_self (hc : ‖c‖=1) : turns c c=0 := by
  simp [turns,div_self (unit_ne hc),Approximation.phase]

theorem turns_point (hc : ‖c‖=1) (hx : ‖x‖=1) : c*point (turns c x)=x := by
  rw [turns,point_fract,point,Approximation.phase_turn (by rw [norm_div,hx,hc,div_one]),
    mul_div_cancel₀ _ (unit_ne hc)]

theorem record_exists (hu : UnitSet A) (hc : c∈A) :
    ∃ N : ℕ,0<N ∧ N≤ceilingSize A.card ∧
    ∃ z : ℂ → ℤ,record A (turns c) (fractions N z) := by
  let a : A := ⟨c,hc⟩
  have hf : normalized a (fun x : A => turns c x) :=
    ⟨turns_self (hu c hc),fun _ => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩⟩
  obtain ⟨N,hN,hb,z,_,h⟩ := finite_model hf
  rw [Fintype.card_coe] at hb
  refine ⟨N,hN,hb,fun x => if hx : x∈A then z ⟨x,hx⟩ else 0,?_⟩
  intro i hi j hj k hk l hl
  simpa only [sums,fractions,dite_eq_left hi,dite_eq_left hj,dite_eq_left hk,dite_eq_left hl] using
    h ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ ⟨l,hl⟩

def ray (c : ℂ) (f : ι → ℝ) (i : ι) := c*point (f i)

def pair (c : ℂ) (f : ι → ℝ) (i j : ι) := ray c f i*ray c f j

theorem pair_sums (c : ℂ) (f : ι → ℝ) (i j : ι) :
    pair c f i j=c^2*point (sums f i j) := by
  rw [pair,ray,ray,sums,point_fract,point_add];ring

theorem sums_mem (f : ι → ℝ) (i j : ι) : sums f i j∈Set.Ico (0:ℝ) 1 :=
  ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

theorem pair_eq (hc : c≠0) (f : ι → ℝ) (i j k l : ι) :
    pair c f i j=pair c f k l ↔ sums f i j=sums f k l := by
  rw [pair_sums,pair_sums,mul_right_inj' (pow_ne_zero 2 hc),point_iff (sums_mem ..) (sums_mem ..)]

theorem pair_height (hc : c≠0) (f : ι → ℝ) (i j k l : ι) :
    height (pair c f i j) (pair c f k l)=height (point (sums f i j)) (point (sums f k l)) := by
  rw [pair_sums,pair_sums,height,height,mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

end Turn.Copy

end Directions
