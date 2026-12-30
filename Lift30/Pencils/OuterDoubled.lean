/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.OuterPhases
/-!
# Folding opposite pairs by the square map
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


def doubled (P : Finset ℂ) := P.image (·^2)

theorem doubled_mul (hxy : z∈A*B) : z^2∈doubled A*doubled B := by
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hxy
  rw [mul_pow]
  exact mul_mem_mul (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

theorem Rows.double (o : Rows P A M B α β) :
    Rows (doubled P) (doubled A) (doubled M) (doubled B) (α+α) (β+β) := by
  refine ⟨power_unit o.unit _,by linarith [o.less],o.left.image _,o.right.image _,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    rw [pow_two,phase_mul (o.unA _ ha) (o.unA _ ha),o.low _ ha]
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    rw [pow_two,phase_mul (o.unM _ ha) (o.unM _ ha)]
    exact ⟨add_lt_add (o.mid _ ha).1 (o.mid _ ha).1,add_lt_add (o.mid _ ha).2 (o.mid _ ha).2⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    rw [pow_two,phase_mul (o.unB _ ha) (o.unB _ ha),o.high _ ha]
  simp only [o.join,doubled,image_union]

theorem two_pair (hu : UnitSet A) (ha : A.card=2) (hs : Symmetric A)
    (hx : x∈A) : A={x,-x} := by
  have hn : x≠-x := fun he => unit_ne (hu _ hx) (neg_eq_self.mp he.symm)
  exact (eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr (hs _ hx)))
    (by rw [ha,card_pair hn])).symm

theorem doubled_one (hu : UnitSet A) (ha : A.card=2) (hs : Symmetric A) :
    (doubled A).card=1 := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<A.card by omega)
  rw [doubled,two_pair hu ha hs hx]
  simp

theorem doubled_holes (hu : UnitSet A) (ha : A.card=2) (hs : Symmetric A) :
    (holes A).card≤1 := by
  have ho : InOrbit A 2 := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<A.card by omega)
    rw [two_pair hu ha hs hx]
    intro a ha b hb
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp
  have := (ho.mul ho).card (by decide) (unit_mul hu hu)
  have := holes_card hu
  have := small_two hu ha
  omega

theorem doubled_lift (hu : UnitSet P) (hs : Symmetric P)
    (hx : x^2∈products (doubled P)) : x∈products P := by
  obtain ⟨a,ha₀,b,hb₀,hne,he⟩ := (mem_products (power_unit hu 2)).mp hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp ha₀
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hb₀
  rw [←mul_pow] at he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact h ▸ included hu ha hb (by rintro rfl;exact hne rfl)
  exact (mem_products hu).mpr ⟨-a,hs _ ha,b,hb,by
    rintro rfl
    exact hne (neg_sq _).symm,by rw [neg_mul,h,neg_neg]⟩

theorem singleton_rows (o : Rows P A M B α β) (ha : A.card=1) (hb : B.card=1)
    (hs : products P ⊆ Rows.fan A M B) : Tight P A M B α β := by
  refine ⟨o,Subset.antisymm hs o.fan_sub,?_,?_⟩
  · obtain ⟨x,rfl⟩ := card_eq_one.mp ha
    exact le_antisymm (by have := card_mul_le (s:={x}) (t:=M);simpa using this) o.left_le
  obtain ⟨x,rfl⟩ := card_eq_one.mp hb
  exact le_antisymm (by have := card_mul_le (s:={x}) (t:=M);simpa using this) o.right_le

theorem Walk.diagonal (o : Walk P A M B α β a b x y) (hz : z∈M) : z*z∈products P := by
  obtain ⟨i,hi,hφ⟩ := o.index hz
  have ht : z∈cell M (φ y+i*φ (a/x)) := mem_cell.mpr ⟨hz,hφ⟩
  rw [o.cell_eq hi] at ht
  exact o.border.mid_sub ((mid_mem o.frame).mpr ⟨i+1+(i+1),by omega,by omega,
    layer_mul_mem o.cross_pos (unit_ne o.unR) (unit_ne o.step) ht ht⟩)

end Directions.BandGap.Lift.Drop.Gram.Three
