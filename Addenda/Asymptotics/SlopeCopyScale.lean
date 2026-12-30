module

public import Addenda.Asymptotics.SlopeCopyPole

/-!
# The transferred slopes increase strictly in the original order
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


def profile (F : PlaneMap) (V : ℂ → ℂ) (a r : ℝ) (d : ℝ) :=
  Shapes.scale (V (label F a)) (orient F) r (V (label F d))

def project (F : PlaneMap) (U : ℂ → ℂ) (L : PlaneMap) (x : ℂ) := L (U (F x))

theorem project_image (P : Finset ℂ) (F : PlaneMap) (U : ℂ → ℂ) (L : PlaneMap) :
    P.image (project F U L)=((P.image F).image U).image L := by
  simp only [image_image,Function.comp_def]
  rfl

variable {U V : ℂ → ℂ} (o : Layout P F U V a b w r L)
include o

theorem Layout.mem (hd : d∈slopeSet P) : (label F d:ℂ)∈products (P.image F) :=
  at_label o.old o.unit (at_iff.mpr ⟨hd,rfl⟩)

theorem Layout.target (hd : d∈slopeSet P) :
    V (label F d)∈products ((P.image F).image U) := by
  rw [←o.copy.image_eq o.unit o.cut.unit]
  exact mem_image_of_mem _ (o.mem hd)

theorem Layout.away (hd : d∈slopeSet P) (hn : a<d) : V (label F d)≠V (label F a) := by
  intro he
  have ht := o.copy.labels (to_full o.unit (o.mem hd))
    (to_full o.unit (o.mem (at_iff.mp o.first).1)) he
  exact hn.ne' (label_inj F (Units.ext ht))

theorem Layout.strict : StrictMonoOn (profile F V a r) (slopeSet P : Set ℝ) := by
  intro x hx y hy hxy
  have hx' := first_le o.first hx
  have hy' := hx'.trans_lt hxy
  rcases hx'.eq_or_lt with rfl|hx'
  · have h₀ := o.cut.positive (o.target hy) (o.away hy hy')
    simpa only [profile,Shapes.scale,ite_true] using h₀
  have h₁ : (label F x:ℂ)≠label F a :=
    fun he => hx'.ne' (label_inj F (Units.ext he))
  have h₂ : (label F y:ℂ)≠label F a :=
    fun he => hy'.ne' (label_inj F (Units.ext he))
  have ht := (o.copy.signed (to_full o.unit (o.mem (at_iff.mp o.first).1))
    (to_full o.unit (o.mem hx)) (to_full o.unit (o.mem hy)) h₁ h₂ (orient F)).mp
      (chart_order F hx' (Or.inr hxy))
  rw [profile,profile,Shapes.scale,Shapes.scale,ite_eq_right (o.away hx hx'),
    ite_eq_right (o.away hy hy')]
  exact one_div_lt_one_div_of_lt (sub_pos.mpr (o.cut.bound _ (o.target hy)))
    (sub_lt_sub_left ht r)

end Turn.Copy

end Directions
