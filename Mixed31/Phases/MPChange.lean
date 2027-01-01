/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Phases.MPMean
public import Mixed31.Phases.MPTwists
public import Mixed31.Boundary.MNBudget
public import Mixed31.Boundary.MNTransport

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed.Neigh

/-! The input and output statistics average over all bases.
After a measured move the output is indexed by the permuted basis. -/

open Real
open Label (Grid mono unit corner)
variable {d r C L e m c D H : ℕ} {q : Fin d → ℂ} {ι : Type*} {v : ι → Fin r → ℂ} {τ γ : ℂ}
  {B : Finset (Grid (d+1))} {A T : Finset ℂ}
  {K : IntermediateField ℚ ℂ} {u : ℂ} {ρ σ R : ℝ}

variable [Fintype ι] [Nonempty ι]

def averageScore (S : Set ℂ) (u : ℂ) (m : ℕ) (q : Fin d → ℂ)
    (v : ι → Fin r → ℂ) (A : Finset ℂ) (n : Grid (d+1)) (x : ℂ) :=
  mean (fun i => score S u m q (v i) A n x)

theorem average_nonneg (hT : Cover K u ρ D c m T) (q : Fin d → ℂ) (v : ι → Fin r → ℂ)
    (n : Grid (d+1)) {x : ℂ} (hx : x∈A) : 0≤averageScore hT.S u m q v A n x :=
  mean.nonnegative fun _ => score_nonneg hT _ _ _ hx

theorem average_budget (hT : Cover K u ρ D c m T) (hu : u≠0) (hk : u∈K)
    (hi : AlgebraicIndependent K q)
    (hv : ∀ i, LinearIndependent (IntermediateField.adjoin K (Set.range q)) (v i))
    (A : Finset ℂ) (U : Finset (Grid (d+1))) (z : Grid (d+1)) :
    ∑ n∈U, ∑ x∈A, averageScore hT.S u m q v A (n-z) x ≤ (m:ℝ)*(A.card:ℝ)*log A.card := by
  let f := fun i n x => score hT.S u m q (v i) A (n-z) x
  refine le_trans (le_of_eq ?_) (mean.bound (fun i => budget hT hu hk hi (hv i) A U z))
  exact (sum_congr rfl fun n _ => mean.comm A (fun i => f i n)).trans
    (mean.comm U (fun i n => ∑ x∈A, f i n x))

namespace PhaseFrame

variable (h : PhaseFrame B K u q v A C L e)

def move (w : B) (x : ℂ) := (h.twist w*mono (factors u q) w.val)*x+h.offset w

omit [Fintype ι] [Nonempty ι] in
theorem move_inj (hu : u≠0) (w : B) : Function.Injective (h.move w) :=
  fun _ _ he => mul_left_cancel₀ (mul_ne_zero (h.stable w).1
    (mono_nonzero hu h.independent _)) (add_right_cancel he)

omit [Fintype ι] [Nonempty ι] in
theorem move_diff (w : B) (y x : ℂ) :
    h.move w y-h.move w x=(h.twist w*mono (factors u q) w.val)*(y-x) := by
  rw [move,move,add_sub_add_right_eq_sub,mul_sub]

omit [Fintype ι] [Nonempty ι] in
theorem permuted_change (hT : Cover K u ρ D c m T) (hu : u≠0)
    (w : B) (n : Grid (d+1)) (i i' : ι) (he : ∀ j, h.twist w*v i j=v i' j) :
    (∑ x∈A, |score hT.S u m q (v i') h.target (n+w.val) (h.move w x)-
      score hT.S u m q (v i) A n x|) ≤ 2*(D:ℝ)*r*e := by
  have hv (j : Fin r) := gain_transport hT (h.move_inj hu w) (h.move_diff w)
    (mul_ne_zero (h.stable w).1 (mono_nonzero hu h.independent _)) (h.into w)
    (mono (factors u q) n*v i j)
  have hh : (h.target.card:ℝ)-A.card ≤ e := by
    rw [sub_le_iff_le_add,add_comm]
    exact_mod_cast h.bound
  have hx (j : Fin r) :
      mono (factors u q) (n+w.val)*v i' j =
        (h.twist w*mono (factors u q) w.val)*(mono (factors u q) n*v i j) := by
    rw [mono_plus hu h.independent,←he j]
    ring
  simp only [score,hx,←sum_sub_distrib]
  refine (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun j _ => (hv j).trans
    (mul_le_mul_of_nonneg_left hh (show (0:ℝ)≤2*D by positivity))).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem change (hT : Cover K u ρ D c m T) (hu : u≠0) (w : B) (n : Grid (d+1)) :
    (∑ x∈A, |averageScore hT.S u m q v h.target (n+w.val) (h.move w x)-
      averageScore hT.S u m q v A n x|) ≤ 2*(D:ℝ)*r*e := by
  obtain ⟨_,E,hE⟩ := h.stable w
  exact mean.change E (fun i x => score hT.S u m q (v i) h.target (n+w.val) (h.move w x))
    (fun i x => score hT.S u m q (v i) A n x)
    (fun i => h.permuted_change hT hu w n i (E i) (hE i))

end PhaseFrame

end Directions.Critical.ComplexGap.Mixed.Neigh
