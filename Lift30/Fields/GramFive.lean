/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.GramChord
/-!
# The direction field of any five or more cocircular points
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}


theorem rescale {t u v D : ℝ} (ht : t∈K) (hu : u∈K) (hv : v∈K) (hD : D≠0)
    (ha : t*D≠0) (hb : u*D≠0) (hc : v*D≠0)
    (he : (t*D+u*D+v*D)^2-2*((t*D)^2+(u*D)^2+(v*D)^2)=t*D*(u*D)*(v*D)) :
    D∈K := by
  have hn := mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul ha)
    (left_ne_zero_of_mul hb)) (left_ne_zero_of_mul hc)
  have h₁ : D=((t+u+v)^2-2*(t^2+u^2+v^2))/(t*u*v) := by
    apply (eq_div_iff hn).mpr
    apply mul_right_cancel₀ (pow_ne_zero 2 hD)
    linear_combination -he
  rw [h₁]
  have sq {x : ℝ} (hx : x∈K) : x^2∈K := by rw [pow_two];exact K.mul_mem hx hx
  exact K.div_mem (K.sub_mem (sq (K.add_mem (K.add_mem ht hu) hv))
    (K.mul_mem (by norm_num) (K.add_mem (K.add_mem (sq ht) (sq hu))
      (sq hv)))) (K.mul_mem (K.mul_mem ht hu) hv)

theorem recover_five (hu : UnitSet P) (hp : Over K P)
    (hx : x∈P) (hy : y∈P) (hz : z∈P) (ha : a∈P) (hb : b∈P)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) (hab : a≠b)
    (hxa : x≠a) (hxb : x≠b) (hya : y≠a) (hyb : y≠b) (hza : z≠a) (hzb : z≠b) :
    chord x y∈K := by
  obtain ⟨t,ht,he⟩ := disjoint_chords hu hp hx hy ha hb hxa hxb hya hyb hab
  obtain ⟨u,hu',hf⟩ := disjoint_chords hu hp hy hz ha hb hya hyb hza hzb hab
  obtain ⟨v,hv,hg⟩ := disjoint_chords hu hp hx hz ha hb hxa hxb hza hzb hab
  rw [he]
  refine K.mul_mem ht (rescale ht hu' hv (chord_ne (hu _ ha) (hu _ hb) hab) ?_ ?_ ?_ ?_)
  · rw [←he];exact chord_ne (hu _ hx) (hu _ hy) hxy
  · rw [←hf];exact chord_ne (hu _ hy) (hu _ hz) hyz
  · rw [←hg];exact chord_ne (hu _ hx) (hu _ hz) hxz
  rw [←he,←hf,←hg]
  exact circumcircle (hu _ hx) (hu _ hy) (hu _ hz)

def RealParts (K : IntermediateField ℚ ℝ) (P : Finset ℂ) : Prop :=
  ∀ x∈P, ∀ y∈P, (x/y).re∈K

theorem real_parts (hu : UnitSet P) (hp : Over K P) (hn : 5≤P.card) : RealParts K P := by
  intro x hx y hy
  by_cases he : x=y
  · rw [he,div_self (unit_ne (hu _ hy)),Complex.one_re];exact K.one_mem
  have hs : ({x,y} : Finset ℂ)⊆P := insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
  have hc : 2<(P\{x,y}).card := by rw [card_sdiff_of_subset hs,card_pair he];omega
  obtain ⟨z,hz,a,ha,b,hb,hza,hzb,hab⟩ := two_lt_card.mp hc
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hz ha hb
  have hd := recover_five hu hp hx hy hz.1 ha.1 hb.1 he (Ne.symm hz.2.1)
    (Ne.symm hz.2.2) hab (Ne.symm ha.2.1) (Ne.symm hb.2.1) (Ne.symm ha.2.2)
    (Ne.symm hb.2.2) hza hzb
  have h₂ : (2:ℝ)∈K := by norm_num
  rw [show (x/y).re=(2-chord x y)/2 by unfold chord;ring]
  exact K.div_mem (K.sub_mem h₂ hd) h₂

end Directions.BandGap.Lift.Drop.Gram
