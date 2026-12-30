/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticThird

/-!
# Recovering an actual step and the roots from the dense alternatives
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase



theorem ratio_pool (hu : UnitSet P) (hx : x∈P) (hy : y∈P) : x/y∈pool P :=
  mem_div.mpr ⟨_,mul_mem_mul hx hy,_,mul_mem_mul hy hy,mul_div_mul_right _ _ (unit_ne (hu _ hy))⟩

namespace RichRows
variable (o : RichRows P A M B α β h)
include o

theorem fullAB (ha : InOrbit A h) (hb : InOrbit B h) : (A*B).card=h := by
  have := o.bound
  have := o.pos
  exact ha.full_card hb o.unA o.unB o.pos o.left o.right (by omega)

theorem roots (ha : InOrbit A h) (hb : InOrbit B h) :
    Directions.roots h⊆pool P := by
  obtain ⟨a,hx⟩ := o.left
  obtain ⟨b,hy⟩ := o.right
  have h₁ := mul_mem_mul hx hy
  have h₂ := unit_ne (unit_mul o.unA o.unB _ h₁)
  have hv : Directions.layer h (a*b)=A*B := by
    have ht : A*B⊆Directions.layer h (a*b) := fun _ hz =>
      (mem_layer o.pos h₂).mpr (ha.mul hb _ hz _ h₁)
    exact (eq_of_subset_of_card_le ht (by rw [card_layer o.pos h₂,o.fullAB ha hb])).symm
  have hs : A*B⊆P*P := mul_subset_mul o.subA o.subB
  intro z hz
  have ht : (a*b)*z∈A*B := hv ▸ mem_image_of_mem (a*b*·) hz
  exact mem_div.mpr ⟨_,hs ht,_,hs h₁,mul_div_cancel_left₀ _ h₂⟩

theorem pack_two (hM : M=∅) (hA : InOrbit A h) (hB : InOrbit B h) :
    ∃ a w, Packed P a w h 1 := by
  obtain ⟨a,ha⟩ := o.left
  obtain ⟨b,hb⟩ := o.right
  have ha' := o.unA _ ha
  have hb' := o.unB _ hb
  have ht := (span_rows o.toRows ha hb).normalized
  have hr : a*(b/a)^1=b := by rw [pow_one,mul_div_cancel₀ _ (unit_ne ha')]
  refine ⟨a,b/a,⟨ha',ht.step,(aperiodic_iff ht.step).mpr ht.pos.ne',o.pos,by decide⟩,
    ?_,o.subA ha,⟨b,o.subB hb,?_⟩,ratio_pool o.unit (o.subB hb) (o.subA ha),o.roots hA hB,?_⟩
  · intro z hz
    rw [o.join,hM,union_empty] at hz
    rcases mem_union.mp hz with hz|hz
    · exact mem_stack.mpr ⟨0,by decide,by rw [pow_zero,mul_one,mem_layer o.pos (unit_ne ha')];exact hA _ hz _ ha⟩
    exact mem_stack.mpr ⟨1,by decide,by rw [hr,mem_layer o.pos (unit_ne hb')];exact hB _ hz _ hb⟩
  · rw [hr,mem_layer o.pos (unit_ne hb')]
  have := o.base
  have := o.fullAB hA hB
  rw [o.card,hM,card_empty,prod_card,one_mul]
  omega

end RichRows

theorem Middle.pack (o : Middle P A M B α β h)
    (ha : a∈A) (hx : x∈M) (hb : b∈B) (he : (x*x)^h=(a*b)^h) :
    Packed P a (x/a) h 2 := by
  have ha' := o.unA _ ha
  have hx' := o.unM _ hx
  have hb' := o.unB _ hb
  have hn := unit_ne ha'
  have hg : ‖x/a‖=1 := by rw [norm_div,hx',ha',div_one]
  have hi : φ (x/a)≠0 := by
    rw [phase_div hx' ha',o.low _ ha]
    exact (sub_pos.mpr (o.mid _ hx).1).ne'
  have hr : a*(x/a)^1=x := by rw [pow_one,mul_div_cancel₀ _ hn]
  have hv : ∀ z∈B,z∈Directions.layer h (a*(x/a)^2) := by
    intro z hz
    rw [mem_layer o.pos (mul_ne_zero hn (pow_ne_zero _ (unit_ne hg))),
      show a*(x/a)^2=x*x/a by field_simp,div_pow,he,mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero _ hn)]
    exact o.orbitB _ hz _ hb
  refine ⟨⟨ha',hg,(aperiodic_iff hg).mpr hi,o.pos,by decide⟩,?_,o.subA ha,⟨b,o.subB hb,hv _ hb⟩,
    ratio_pool o.unit (o.subM hx) (o.subA ha),o.roots o.orbitA o.orbitB,?_⟩
  · intro z hz
    rw [o.join] at hz
    simp only [mem_union] at hz
    rcases hz with ((hz|hz)|hz)
    · exact mem_stack.mpr ⟨0,by decide,by rw [pow_zero,mul_one,mem_layer o.pos hn];exact o.orbitA _ hz _ ha⟩
    · exact mem_stack.mpr ⟨1,by decide,by rw [hr,mem_layer o.pos (unit_ne hx')];exact o.orbitM _ hz _ hx⟩
    exact mem_stack.mpr ⟨2,by decide,hv _ hz⟩
  have := o.card
  have := o.orbitA.card o.pos o.unA
  have := o.orbitM.card o.pos o.unM
  have := o.orbitB.card o.pos o.unB
  have := card_le_card o.fan_sub
  have := o.large_fan
  omega

end Directions.BandGap.Lift.Drop.Gram.Window
