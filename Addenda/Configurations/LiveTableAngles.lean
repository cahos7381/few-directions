module

public import Addenda.Results.JamisonAngleRay
public import Addenda.Results.JamisonMissed

/-!
# A normalized angular type with a marked point outside every finite grid
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Ranging

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid AngleRay Turn.Copy Cardinal
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ}
    {n m i j k l N J : ℕ} {F L : PlaneMap} {U V : ℂ → ℂ} {D : ℝ → ℝ}
    {ι : Type} {a : ι} {f h : ι → ℝ}


def anchor (ho : 1∈A) : A := ⟨1,ho⟩
def angles (A : Finset ℂ) (x : A) := Copy.turns 1 x

theorem normal (ho : 1∈A) : AngleGrid.normalized (anchor ho) (angles A) :=
  ⟨turns_self (by simp : ‖(1:ℂ)‖=1),fun _ => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩⟩

theorem read_angle (hu : UnitSet A) (i : A) : Copy.point (angles A i)=i.val := by
  simpa only [one_mul,angles] using turns_point (by simp : ‖(1:ℂ)‖=1) (hu _ i.property)

theorem angles_inj (hu : UnitSet A) : Function.Injective (angles A) := by
  intro i j he
  exact Subtype.ext ((read_angle hu i).symm.trans ((congrArg Copy.point he).trans (read_angle hu j)))

theorem free_point {a : ℝ} (ha : a∉AngleRay.lattice) : Moduli.Free (Copy.point a) := by
  refine ⟨point_unit a,fun N hN he => ?_⟩
  rw [point_pow,←point_zero] at he
  obtain ⟨k,hk⟩ := Approximation.turn_eq.mp he
  rw [zero_add] at hk
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  exact ha ⟨(N,k),by dsimp only;rw [div_eq_iff hn,mul_comm];exact hk.symm⟩

theorem small_roots (hu : UnitSet A) (ho : 1∈A)
    (hf : ¬mobile (anchor ho) (angles A)) :
    ∃ N,0<N ∧ N≤tinyCost A.card ∧ A⊆roots N := by
  obtain ⟨N,hN,hb,z,hz⟩ := AngleRay.fixed (normal ho) hf
  rw [Fintype.card_coe] at hb
  refine ⟨N,hN,hb,?_⟩
  intro x hx
  change (⟨x,hx⟩ : A).val∈roots N
  rw [←read_angle hu,hz]
  exact point_root hN _

def extendAngle (g : A → ℝ) (x : ℂ) : ℝ := if hx : x∈A then g ⟨x,hx⟩ else 0

theorem copy_angles (hu : UnitSet A) (ho : 1∈A) {g : A → ℝ}
    (hg : AngleGrid.normalized (anchor ho) g) (hc : comparisons (angles A) g) :
    ∃ U V,Copy.Match A U V ∧ UnitSet (A.image U) ∧ 1∈A.image U ∧
      ∀ i : A,U i=Copy.point (g i) := by
  have hr : Copy.record A (Copy.turns 1) (extendAngle g) := by
    intro i hi j hj k hk l hl
    simpa only [sums,angles,extendAngle,dite_eq_left hi,dite_eq_left hj,dite_eq_left hk,
      dite_eq_left hl] using
      hc.ordered (normal ho) hg ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ ⟨l,hl⟩
  obtain ⟨V,hV⟩ := hr.transport hu ho
  have hh (i : A) : Copy.ray 1 (extendAngle g) i=Copy.point (g i) := by
    simp [Copy.ray,extendAngle,i.property]
  refine ⟨_,_,hV,?_,?_,hh⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    simp [Copy.ray,point_unit]
  refine mem_image.mpr ⟨1,ho,?_⟩
  exact (hh (anchor ho)).trans (by rw [hg.1,point_zero])

end Turn.Ranging

end Directions
