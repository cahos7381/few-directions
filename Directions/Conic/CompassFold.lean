module

public import Directions.Conic.CompassSuffice

/-!
# The folded angle is intrinsic to the paired affine class
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}

open Real (pi)
variable {α β δ : ℝ}

theorem Attained.move (h : Attained A k) (he : affineClass A=affineClass S) :
    Attained S k := by
  obtain ⟨P,F,i,rfl,hp,hv⟩ := h
  rw [affineClass_image] at he
  obtain ⟨L,hl⟩ := affineClass_eq_iff.mp he
  exact ⟨_,L,i,hl,hp,hv⟩

def fold (g : ℂ) := Real.arccos |g.re|

def DoubleWindow (n : ℕ) (g : ℂ) := (((n+1)/2-1:ℕ):ℝ)*fold g<pi

theorem double_window (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct (g^2) (n-1)) :
    Attained (doubleArc g n) 2 ↔ DoubleWindow n g := by
  obtain ⟨w,hw,he,hr⟩ : ∃ w : ℂ, ‖w‖=1 ∧ w^2=g^2 ∧ w.re=|g.re| := by
    by_cases hh : 0≤g.re
    · exact ⟨g,hg,rfl,(abs_of_nonneg hh).symm⟩
    exact ⟨-g,by rwa [norm_neg],neg_sq _,by rw [neg_re,abs_of_neg (by linarith)]⟩
  have hv : Distinct (w^2) (n-1) := by rwa [he]
  have hp := (paired_class hn hg hw hd hv).mpr (.inl he.symm)
  obtain ⟨ha,hb⟩ := hv.weaken.range hw (by omega)
  have hh : fold g=angle w := by
    rw [fold,←hr,←cos_angle hw,Real.arccos_cos ha.le hb.le]
  rw [DoubleWindow,hh]
  exact ⟨fun h => double_bound hn hw hv rfl (by rw [hr];exact abs_nonneg _) (h.move hp),
    fun h => (double_witness hn hw hv rfl h).move hp.symm⟩

end Turn.Shapes

end Directions
