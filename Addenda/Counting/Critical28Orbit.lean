module

public import Addenda.Counting.Critical28Split

/-!
# The torsion-free part of the reduced case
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


namespace Critical

variable {A B C U V E W : Finset ℂ} {q p j : ℕ}

/-- At least one unoccupied step even after completing the support. -/
def LongRun (A : Finset ℂ) : Prop :=
  ∃ a g : ℂ, ‖a‖=1 ∧ ‖g‖=1 ∧ Distinct g (2*A.card+1) ∧ A=shift a (arc g A.card)

theorem irr_run (s : Solution A T) (hred : Reduced A) (hcl : 2≤Corona.classes A) :
    LongRun A := by
  obtain ⟨a,g,q,f⟩ := (product_classification A (Corona.classes A)).mp
    ⟨s.unit,rfl,hcl,by rw [s.labels];have := s.width;omega⟩
  have he := fill_card f.unit f.frame.pos
  rw [f.fill_eq,f.frame.stack_card] at he
  have hb : Corona.classes A=(proj q A).card := Nat.eq_of_mul_eq_mul_right f.frame.pos he
  have fl : Low A q := by
    refine ⟨f.frame.pos,hb ▸ hcl,?_⟩
    have h₁ := f.point_count
    have h₂ := f.tip_large
    have h₃ := f.tip_size
    rw [←hb,←Nat.sub_add_cancel (show 1≤Corona.classes A by omega),add_mul,one_mul]
    omega
  have hq := hred _ fl
  have ha : Corona.classes A=A.card := by rw [hb,hq,one_proj]
  have hd : Distinct g (2*A.card+1) := fun i hi _ => f.frame.infinite i hi
  refine ⟨a,g,f.frame.anchor,f.frame.step,hd,?_⟩
  have hv : A=stack a g q (Corona.classes A) :=
    eq_of_subset_of_card_le f.sub (by rw [f.frame.stack_card,hq,mul_one,ha])
  ext x
  rw [ha.symm,mem_shift]
  conv => lhs;rw [hv,mem_stack]
  constructor
  · rintro ⟨i,hi,hx⟩
    have hj := (mem_layer f.frame.pos (unit_ne (f.frame.coord_unit i))).mp hx
    rw [hq,pow_one,pow_one] at hj
    exact ⟨_,mem_arc.mpr ⟨i,hi,rfl⟩,hj.symm⟩
  rintro ⟨y,hy,rfl⟩
  obtain ⟨i,hi,rfl⟩ := mem_arc.mp hy
  exact ⟨i,hi,(mem_layer f.frame.pos (unit_ne (f.frame.coord_unit i))).mpr rfl⟩

theorem common_order (hu : UnitSet A) (hcl : Corona.classes A≤1) (ha : a∈A) :
    ∃ q:ℕ, 0<q ∧ shift a⁻¹ A⊆roots q := by
  have he (x : ℂ) (hx : x∈A) : ∃ j:ℕ, 0<j ∧ (a⁻¹*x)^j=1 := by
    have hh : Corona.phase x=Corona.phase a :=
      card_le_one_iff.mp hcl (mem_image_of_mem Corona.phase hx) (mem_image_of_mem Corona.phase ha)
    obtain ⟨j,hj,he⟩ := (phase_eq (hu _ hx) (hu _ ha)).mp hh
    exact ⟨j,hj,by rw [mul_pow,inv_pow,he,inv_mul_cancel₀ (pow_ne_zero _ (unit_ne (hu _ ha)))]⟩
  choose! f hf hg using he
  have hp := Finset.prod_pos hf
  refine ⟨_,hp,fun x hx => (mem_roots hp).mpr ?_⟩
  obtain ⟨y,hy,rfl⟩ := mem_shift.mp hx
  obtain ⟨m,hm⟩ := dvd_prod_of_mem f hy
  change (a⁻¹*y)^(∏ x∈A, f x)=1
  rw [hm,pow_mul,hg _ hy,one_pow]

theorem proj_shift (a : ℂ) (A : Finset ℂ) (h : ℕ) :
    proj h (shift a A)=shift (a^h) (proj h A) := by
  simp only [proj,shift,image_image,Function.comp_def,mul_pow]

theorem Reduced.shifted (f : Reduced A) (ha : a≠0) : Reduced (shift a A) := by
  intro q hj
  have hm := hj.many
  have hc := hj.cost
  rw [proj_shift,shift_size (pow_ne_zero _ ha)] at hm hc
  rw [shift_size ha] at hc
  exact f _ ⟨hj.pos,hm,hc⟩

theorem LongRun.shifted (f : LongRun A) (ha : ‖a‖=1) : LongRun (shift a A) := by
  obtain ⟨u,g,hu,hg,hd,he⟩ := f
  refine ⟨a*u,g,by rw [norm_mul,ha,hu,one_mul],hg,by rwa [shift_size (unit_ne ha)],?_⟩
  rw [shift_size (unit_ne ha),←shift_comp,←he]

end Critical

end Bands
end Directions
