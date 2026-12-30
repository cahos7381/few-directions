/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.ThirdRows
/-!
# Parity of restricted products when the angular fibres are dense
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
local notation "φ" => Corona.phase


theorem left_defect (hu : UnitSet A) (hm : UnitSet M) (ha : A.Nonempty)
    (he : ∀ y∈A, φ y=α) (hx : x∈M) :
    M.card+A.card≤(A*M).card+(cell M (φ x)).card := by
  obtain ⟨a,ha⟩ := ha
  let X := cell M (φ x)
  have hi : Disjoint (A.image (·*x)) ((M\X).image (a*·)) := by
    rw [disjoint_left]
    intro z hz hw
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,ht⟩ := mem_image.mp hw
    obtain ⟨hy,hne⟩ := mem_sdiff.mp hy
    have hv := congrArg φ ht
    rw [phase_mul (hu _ ha) (hm _ hy),phase_mul (hu _ hb) (hm _ hx),he _ ha,he _ hb] at hv
    exact hne (mem_cell.mpr ⟨hy,add_left_cancel hv⟩)
  have hs := card_le_card (show A.image (·*x) ∪ (M\X).image (a*·)⊆A*M from union_subset
    (image_subset_iff.mpr fun _ hb => mul_mem_mul hb hx)
    (image_subset_iff.mpr fun _ hy => mul_mem_mul ha (mem_sdiff.mp hy).1))
  have hsub : X⊆M := fun _ h => (mem_cell.mp h).1
  have := card_le_card hsub
  rw [card_union_of_disjoint hi,card_image_of_injective _
    (show Function.Injective (·*x) from fun _ _ => mul_right_cancel₀ (unit_ne (hm _ hx))),
    card_image_of_injective _ (show Function.Injective (a*·) from
      fun _ _ => mul_left_cancel₀ (unit_ne (hu _ ha))),card_sdiff_of_subset hsub] at hs
  unfold X at *
  omega

namespace Thin
variable (o : Thin P h)
include o

theorem dense_same (hx : x∈P) (hy : y∈P) (he : φ x=φ y) (hn : 5≤(cell P (φ x)).card) :
    -(x*y)∈products P := by
  have h₁ := unit_ne (o.unit _ hx)
  have h₂ := mul_ne_zero h₁ h₁
  have hs := o.at_point hx
  have hu : UnitSet (cell P (φ x)) := fun _ ht => o.unit _ (mem_cell.mp ht).1
  have hi : products (cell P (φ x))=Directions.layer h (x*x) := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨a,ha,b,hb,_,rfl⟩ := (mem_products hu).mp hz
      rw [mem_layer o.pos h₂,mul_pow,mul_pow,
        (mem_layer o.pos h₁).mp (hs ha),(mem_layer o.pos h₁).mp (hs hb)]
    rw [card_layer o.pos h₂,dense (o.unit _ hx) o.pos hs (by have := o.small;omega)]
  have hz : -(x*y)∈products (cell P (φ x)) := by
    rw [hi,mem_layer o.pos h₂,o.parity.neg_pow,mul_pow,mul_pow,o.align _ hx _ hy he]
  obtain ⟨a,ha,b,hb,hab,e⟩ := (mem_products hu).mp hz
  exact (mem_products o.unit).mpr ⟨a,(mem_cell.mp ha).1,b,(mem_cell.mp hb).1,hab,e⟩

theorem dense_diff (hx : x∈P) (hy : y∈P) (he : φ x≠φ y)
    (hn : 5≤(cell P (φ x)).card) (hm : 5≤(cell P (φ y)).card) :
    -(x*y)∈products P := by
  have h₁ := unit_ne (o.unit _ hx)
  have h₂ := mul_ne_zero h₁ (unit_ne (o.unit _ hy))
  have hq : ‖y/x‖=1 := by rw [norm_div,o.unit _ hx,o.unit _ hy,div_one]
  have hu := layer_full (i:=0) (j:=1) (a:=x) (g:=y/x)
    (A:=cell P (φ x)) (B:=cell P (φ y)) o.pos (o.unit _ hx) hq
    (by simpa using o.at_point hx)
    (by simpa [mul_div_cancel₀ _ h₁] using o.at_point hy)
    (by have := o.small;omega)
  have ht : x^2*(y/x)^(0+1)=x*y := by
    rw [zero_add,pow_one,pow_two,mul_assoc,mul_div_cancel₀ _ h₁]
  have hz : -(x*y)∈cell P (φ x)*cell P (φ y) := by
    rw [hu,ht,mem_layer o.pos h₂,o.parity.neg_pow]
  obtain ⟨a,ha,b,hb,e⟩ := mem_mul.mp hz
  obtain ⟨ha,ea⟩ := mem_cell.mp ha
  obtain ⟨hb,eb⟩ := mem_cell.mp hb
  exact (mem_products o.unit).mpr ⟨a,ha,b,hb,
    fun h => he (ea.symm.trans ((congrArg φ h).trans eb)),e⟩

theorem dense_even (hn : ∀ x∈P, 5≤(cell P (φ x)).card) : Even (products P).card := by
  apply paired_even (unit_restricted o.unit)
  intro z hz
  obtain ⟨x,hx,y,hy,_,rfl⟩ := (mem_products o.unit).mp hz
  by_cases he : φ x=φ y
  · exact o.dense_same hx hy he (hn _ hx)
  exact o.dense_diff hx hy he (hn _ hx) (hn _ hy)

theorem uniform (hx : x∈P) (hh : (cell P (φ x)).card=6) : -x∈P := by
  have h₁ := unit_ne (o.unit _ hx)
  have he := eq_of_subset_of_card_le (o.at_point hx)
    (by rw [card_layer o.pos h₁,hh];exact o.small)
  exact (mem_cell.mp (show -x∈cell P (φ x) by rw [he,mem_layer o.pos h₁,o.parity.neg_pow])).1

end Thin

theorem Rows.dense_even (o : Rows P A M B α β) (t : Thin P h)
    (ha : 5≤A.card) (hb : 5≤B.card)
    (he : (A*M).card+(B*M).card+9≤2*M.card+A.card+B.card) :
    Even (products P).card := by
  apply t.dense_even
  intro x hx
  rw [o.join] at hx
  rcases mem_union.mp hx with hx|hx
  · rcases mem_union.mp hx with hx|hx
    · exact ha.trans (card_le_card (show A⊆cell P (φ x) from fun y hy =>
        mem_cell.mpr ⟨o.subA hy,(o.low _ hy).trans (o.low _ hx).symm⟩))
    have h₁ := left_defect o.unA o.unM o.left o.low hx
    have h₂ := left_defect o.unB o.unM o.right o.high hx
    have h₃ := card_le_card (show cell M (φ x)⊆cell P (φ x) from fun y hy =>
      mem_cell.mpr ⟨o.subM (mem_cell.mp hy).1,(mem_cell.mp hy).2⟩)
    omega
  exact hb.trans (card_le_card (show B⊆cell P (φ x) from fun y hy =>
    mem_cell.mpr ⟨o.subB hy,(o.high _ hy).trans (o.high _ hx).symm⟩))

end Directions.BandGap.Lift.Drop.Gram.Three
