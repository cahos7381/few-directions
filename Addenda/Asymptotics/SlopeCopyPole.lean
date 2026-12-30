module

public import Addenda.Asymptotics.SlopeCopySigned

/-!
# Moving the least slope and fixing the direction of traversal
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


variable {U V : ℂ → ℂ}

def orient (F : PlaneMap) := det (F.linear 1) (F.linear I)

theorem orient_ne (F : PlaneMap) : orient F≠0 := by
  have h : det (vec F 0) (vec F 1)≠0 :=
    fun he => zero_ne_one (Turn.injective F
      ((code_eq_iff_det (vec_ne F 0) (vec_ne F 1)).mpr he))
  rwa [vec_det,sub_zero,one_mul] at h

theorem first_le (ha : At P 0 a) (hb : b∈slopeSet P) : a≤b := by
  obtain ⟨h,h₀⟩ := at_iff.mp ha
  by_contra! hn
  exact hn.ne (Grid.rank_inj _ hb h (le_antisymm (Grid.rank_mono _ hn.le) (by omega)))

theorem after_first (hP : Regular P) (F : PlaneMap)
    (ha : At P 0 a) (hb : At P 1 b) :
    ∀ z∈products (P.image F),z≠label F a → z≠label F b →
    orient F*height (label F a) (label F b)<orient F*height (label F a) z := by
  intro z hz hs ht
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  obtain ⟨j,d,hc,rfl⟩ := represented hP hw
  apply chart_order F (ha.less hb (by omega))
  exact ha.outer hb hc (fun h => hs (by rw [h];rfl)) (fun h => ht (by rw [h];rfl))

structure Layout (P : Finset ℂ) (F : PlaneMap) (U V : ℂ → ℂ) (a b : ℝ)
    (w : ℂ) (r : ℝ) (L : PlaneMap) : Prop where
  old : Regular P
  unit : UnitSet (P.image F)
  copy : Match (P.image F) U V
  first : At P 0 a
  second : At P 1 b
  cut : Cut ((P.image F).image U) (V (label F a)) (V (label F b)) w (orient F) r L

theorem layout_exists (hP : Regular P) (hu : UnitSet (P.image F)) (hn : 3≤P.card)
    (o : Match (P.image F) U V) (hv : UnitSet ((P.image F).image U)) :
    ∃ a b w r L,Layout P F U V a b w r L := by
  have hm := n_lower hP hn
  obtain ⟨a,ha⟩ := at_exists (i:=0) hP (by omega)
  obtain ⟨b,hb⟩ := at_exists (i:=1) hP (by omega)
  have he : (label F a:ℂ)≠label F b :=
    fun h => (ha.less hb (by omega)).ne (label_inj F (Units.ext h))
  obtain ⟨w,r,L,h⟩ := o.cut hu hv (at_label hP hu ha) (at_label hP hu hb)
    he (orient_ne F) (after_first hP F ha hb)
  exact ⟨a,b,w,r,L,hP,hu,o,ha,hb,h⟩

end Turn.Copy

end Directions
