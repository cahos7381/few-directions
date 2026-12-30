module

public import Addenda.Angles.Grid28Formula

/-!
# An exact formula for any prescribed set of sufficiently few direction orbits
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}


namespace LatticeGrid

variable {A V U B : Finset ℂ} {q j : ℕ}

open Critical

variable {D : Finset ℂ}

/-- Input is the set of labels and the exact rotation order. -/
def evaluate (T : Finset ℂ) (h n : ℕ) :=
  let k := half T
  if ¬Odd T.card ∨ k*h+1<n then 0
  else if Narrow T k then gridCount k h n
  else if n≤k*h then score k h n (count T,Critical.mirror T) else 0

theorem fibre_void (ht : UnitSet T) (hr : RigidChoice T) (hh : 0<h)
    (hn : large n T.card) (hw : T.card*h+7≤2*n)
    (hz : ¬Odd T.card ∨ half T*h+1<n ∨ (half T*h<n ∧ ¬Narrow T (half T))) :
    fibre T h n=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨P,hg,hp,hc,-⟩
  obtain ⟨ho,X,hx,he⟩ := (realization hh ht hr hn hw).mp ⟨_,hg,hp,hc⟩
  have f := (in_catalogue ht ho).mp hx
  have hs : half T=X.card := by unfold half;have := f.width;omega
  rw [hs] at hz
  rcases hz with h|h|⟨h,h'⟩
  · exact h ho
  · rcases he with he|⟨he,-⟩ <;> omega
  obtain ⟨-,ht'⟩ := he.resolve_left h.not_ge
  exact h' ((narrow_test ht f.width).mpr (f.central hr ht').2.2)

theorem evaluate_correct (ht : UnitSet T) (hr : RigidChoice T) (hh : 0<h)
    (hn : large n T.card) (hw : T.card*h+7≤2*n) :
    (fibre T h n).ncard=evaluate T h n := by
  unfold evaluate
  dsimp only
  split
  next hz =>
    rw [fibre_void ht hr hh hn hw (by tauto),Set.ncard_empty]
  next h₁ =>
    have ho := of_not_not ((not_or.mp h₁).1)
    have hl := le_of_not_gt (not_or.mp h₁).2
    have he : 2*half T=T.card+1 := by unfold half;obtain ⟨_,h⟩ := ho;omega
    have hp : 0<half T := by omega
    split
    next hs =>
      have hq := (narrow_test ht he).mp hs
      rw [hq.fibre hh,←grid_realizations hp hh]
      rw [←show 2*half T-1=T.card by omega] at hn hw
      exact grid_formula hp hh hl hn hw
    next hs =>
      split
      next ha =>
        exact fibre_score ht hr hh (wide_rank ht he hs) he hn hw ((narrow_test ht he).not.mp hs)
          ha |>.trans (by rw [count_correct ht hr ho])
      next ha =>
        rw [fibre_void ht hr hh hn hw (Or.inr (Or.inr ⟨by omega,hs⟩)),Set.ncard_empty]

theorem rigid_labels (hd : UnitSet D) (hh : 0<h) (he : Exact D h) (hp : 0<D.card) :
    RigidChoice (Corona.labels D h) := by
  intro c hc
  obtain ⟨x,hx⟩ := card_pos.mp hp
  have hv : (-x)^h∈Corona.labels D h := mem_image_of_mem _ (mem_image_of_mem _ hx)
  have hn := left_ne_zero_of_mul (unit_ne (labels_unit hd _ _ (hc _ hv)))
  have hu : UnitSet (D.image (-·)) := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    rw [norm_neg,hd _ hw]
  exact (exact_neg he).trivial hh hu hn hc

theorem directions_evaluate (hd : UnitSet D) (hh : 0<h) (he : Exact D h)
    (hp : 0<D.card) (hn : large n (D.card/h)) (hw : D.card+7≤2*n) :
    (realizations D n).ncard=evaluate (Corona.labels D h) h n := by
  have hc := labels_count hd he.periodic hh
  have hr := rigid_labels hd hh he hp
  have hu := labels_unit hd h
  have hs : (Corona.labels D h).card=D.card/h := by rw [←hc,Nat.mul_div_cancel _ hh]
  have hf : Palette h (Corona.labels D h)=D := labels_inverse hd he.periodic hh
  rw [←hs] at hn
  have ht := evaluate_correct hu hr hh hn (by rwa [hc])
  change (realizations (Palette h (Corona.labels D h)) n).ncard=_ at ht
  rwa [hf] at ht

end LatticeGrid

end Bands
end Directions
