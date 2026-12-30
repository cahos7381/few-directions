module

public import Addenda.Counting.Corona28ReflectionNode
public import Lift30.Background.Groups.ChainFormula

/-!
# Rotation and reflection for densely sampled supports
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {P Q U V X Y C D T S A B : Finset ℂ} {h q k r n m e : ℕ} {a b c d g v z x y : ℂ}


open Symmetry

/-- The quotient has been rotated so that inversion preserves it and any
fixed phase is 1. This applies to normalized arcs of either parity. -/
structure Axis (X : Finset ℂ) : Prop where
  unit : UnitSet X
  rigid : RigidChoice X
  inverse : X⁻¹=X
  middle : Odd X.card → 1∈X
  fixed : ∀ x∈X, x^2=1 → Odd X.card ∧ x=1

def sampleClasses (X : Finset ℂ) (h n : ℕ) :=
  ((Phase.lift h X).powersetCard n).image affineClass

theorem sampleClasses_turn (hh : 0<h) (ha : a≠0) :
    sampleClasses X h n⊆sampleClasses (shift a X) h n := by
  obtain ⟨c,hc⟩ := root_exists hh ha
  have hn : c≠0 := by
    intro h
    rw [h,zero_pow hh.ne'] at hc
    exact ha hc.symm
  intro C hC
  obtain ⟨P,hp,rfl⟩ := mem_image.mp hC
  obtain ⟨hp,hk⟩ := mem_powersetCard.mp hp
  refine mem_image.mpr ⟨shift c P,mem_powersetCard.mpr ⟨?_,by rw [shift_size hn,hk]⟩,?_⟩
  · rw [←hc,←lift_scale hh hn]
    exact image_mono _ hp
  rw [shift_rotate hn,affineClass_image]

theorem sampleClasses_rotate (hh : 0<h) (ha : a≠0) :
    sampleClasses (shift a X) h n=sampleClasses X h n := by
  refine Subset.antisymm ?_ (sampleClasses_turn hh ha)
  have he := sampleClasses_turn (X:=shift a X) (n:=n) hh (inv_ne_zero ha)
  rwa [Turn.Neck.shift_back ha] at he

theorem only_pair_classes (ht : UnitSet T) (hr : RigidChoice T)
    (f : Solution X T) (hc : (catalogue T).card=2) (hh : 0<h) (n : ℕ) :
    circular T h n=sampleClasses X h n := by
  have hp : catalogue T={-X,X} := by
    symm
    refine eq_of_subset_of_card_le ?_
      (by rw [card_pair (solution_rigid hr f).not_neg,hc])
    exact insert_subset ((in_catalogue ht f.odd).mpr f.neg)
      (singleton_subset_iff.mpr ((in_catalogue ht f.odd).mpr f))
  rw [circular,samples,hp,biUnion_insert,singleton_biUnion,image_union]
  change sampleClasses (-X) h n∪sampleClasses X h n=_
  rw [←Turn.Neck.turned,sampleClasses_rotate hh (neg_ne_zero.mpr one_ne_zero),union_self]

theorem lift_projection (hu : UnitSet X) (hh : 0<h) (hw : (2*X.card-1)*h<2*n)
    (hp : P∈(Phase.lift h X).powersetCard n) : proj h P=X := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hp
  have hv : UnitSet P := fun _ hx => hu.lifted hh _ (hs hx)
  have ht : P⊆Phase.lift h (proj h P) :=
    fun _ hx => (mem_lift hh).mpr (in_proj.mpr ⟨_,hx,rfl⟩)
  apply eq_of_subset_of_card_le (image_subset_iff.mpr
    (fun _ hx => (mem_lift hh).mp (hs hx)))
  by_contra! hz
  have hm := card_le_card ht
  rw [proj,card_lift hh (power_unit hv h),hc] at hm
  change (proj h P).card<X.card at hz
  change n≤(proj h P).card*h at hm
  have := Nat.mul_le_mul_right h (show 2*(proj h P).card≤2*X.card-1 by omega)
  rw [mul_assoc] at this
  omega

namespace Axis

variable (s : Axis X)
include s

theorem lift_inverse (hh : 0<h) : (Phase.lift h X)⁻¹=Phase.lift h X := by
  ext z
  rw [Finset.mem_inv',mem_lift hh,mem_lift hh,inv_pow,←Finset.mem_inv',s.inverse]

theorem maps (hh : 0<h) {F : PlaneMap} (hf : F∈Turn.Brace.group h) :
    (Phase.lift h X).image F=Phase.lift h X := by
  have ht (c) (hc : c∈roots h) : shift c (Phase.lift h X)=Phase.lift h X := by
    rw [lift_scale hh (unit_ne (roots_unit hh hc)),(mem_roots hh).mp hc,shift_one]
  rcases Turn.Brace.group_mem.mp hf with ⟨c,hc,rfl⟩|⟨c,hc,rfl⟩
  · rw [←shift_rotate (unit_ne (roots_unit hh hc)),ht c hc]
  rw [←Turn.Neck.shift_reflect (s.unit.lifted hh) (unit_ne (roots_unit hh hc)),
    s.lift_inverse hh,ht c hc]

theorem equiv (hh : 0<h) (hn : 5≤n) (hw : (2*X.card-1)*h<2*n)
    (hp : P∈(Phase.lift h X).powersetCard n) (hq : Q∈(Phase.lift h X).powersetCard n) :
    affineClass P=affineClass Q ↔ ∃ F∈Turn.Brace.group h, P.image F=Q := by
  have hu : UnitSet P := fun _ hx => s.unit.lifted hh _ ((mem_powersetCard.mp hp).1 hx)
  have hv : UnitSet Q := fun _ hx => s.unit.lifted hh _ ((mem_powersetCard.mp hq).1 hx)
  have hp' := lift_projection s.unit hh hw hp
  have hq' := lift_projection s.unit hh hw hq
  have key (z : ℂ) (he : shift (z^h) X=X) : z∈roots h :=
    (mem_roots hh).mpr (s.rigid _ (fun x hx => he.subset (mem_shift.mpr ⟨_,hx,rfl⟩)))
  refine ⟨?_,fun ⟨F,_,he⟩ => by rw [←he,affineClass_image]⟩
  intro he
  obtain ⟨z,hz,hz'|hz'⟩ := (Turn.Neck.affine_iff hu hv
    (by rwa [(mem_powersetCard.mp hp).2])).mp he
  · have ht := congrArg (proj h) hz'
    rw [proj_shift,hp',hq'] at ht
    refine ⟨_,Turn.Brace.group_mem.mpr (.inl ⟨_,key z ht,rfl⟩),?_⟩
    rwa [←shift_rotate hz]
  rw [←flip_eq] at hz'
  have ht := congrArg (proj h) hz'
  rw [projected_flip,hp',hq',flip_eq,s.inverse] at ht
  refine ⟨_,Turn.Brace.group_mem.mpr (.inr ⟨_,key z ht,rfl⟩),?_⟩
  rwa [←Turn.Neck.shift_reflect hu hz,←flip_eq]

theorem burnside (hh : 5≤h) (hn : 5≤n) (hw : (2*X.card-1)*h<2*n) :
    (sampleClasses X h n).card*(2*h)=
      ∑ F∈Turn.Brace.group h, (Phase.fixedSets (Phase.lift h X) n F).card := by
  have hp : 0<h := by omega
  rw [←Turn.Brace.size_group hp]
  refine Turn.Neck.orbits (powersetCard n (Phase.lift h X)) (Turn.Brace.group h)
    (fun F : PlaneMap => fun D => D.image F) affineClass ?_
    (fun _ ha _ hb => s.equiv hp hn hw ha hb) (fun S _ _ hf => Turn.Brace.transports hh hf S)
  intro F hf S hs
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
  exact mem_powersetCard.mpr ⟨(image_mono _ hs).trans (s.maps hp hf).subset,
    by rw [card_image_of_injective _ F.injective,hc]⟩

end Axis

end Directions.Corona
