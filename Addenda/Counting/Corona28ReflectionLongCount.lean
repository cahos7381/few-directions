module

public import Addenda.Counting.Corona28ReflectionLongMirror

/-!
# An exact formula for the affine fibres of progression supports
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {P Q U V X Y C D T S A B : Finset ℂ} {h q k r n m e : ℕ} {a b c d g v z x y : ℂ}


open Symmetry

theorem sample_rotation_sum (hh : 0<h) (hu : UnitSet X) (n : ℕ) :
    (∑ c∈roots h, (Phase.fixedSets (Phase.lift h X) n (rotation c)).card)=
      h*Bands.turns (X.card*h) h n := by
  have hc : ∀ i∈roots h, ∀ A∈(Phase.lift h X).powersetCard n,
      shift i A∈(Phase.lift h X).powersetCard n := by
    intro i hi A hA
    obtain ⟨hs,hA⟩ := mem_powersetCard.mp hA
    exact mem_powersetCard.mpr ⟨image_subset_iff.mpr (fun x hx => lift_period hh _ _ hi _ (hs hx)),
      by rw [shift_size (unit_ne (roots_unit hh hi)),hA]⟩
  have hB := Turn.Neck.orbits _ _ shift (spin h) hc
    (fun _ _ _ _ => spin_eq hh) (fun X _ _ hi => spin_transport hh hi X)
  rw [card_roots hh,count_spins hh hu n,mul_comm] at hB
  rw [hB]
  apply sum_congr rfl
  intro c hc
  simp only [Phase.fixedSets,shift_rotate (unit_ne (roots_unit hh hc))]

theorem Axis.count (s : Axis X) (hh : 5≤h) (hn : 5≤n) (hw : (2*X.card-1)*h<2*n) :
    (sampleClasses X h n).card=longCount X.card h n := by
  have hp : 0<h := by omega
  have he := s.burnside hh hn hw
  rw [Turn.Brace.group,sum_union (Turn.Brace.separated hp),
    sum_image (Symmetry.rotation_inj hp),sum_image (Turn.Brace.reflect_inj hp),
    sample_rotation_sum hp s.unit,s.mirror_sum hp (by omega)] at he
  rw [longCount,←he,Nat.mul_div_cancel _ (by omega)]

theorem arc_axis (hv : ‖v‖=1) (hd : Distinct v (2*k+1)) (hk : 0<k) :
    ∃ a:ℂ, ‖a‖=1 ∧ Axis (shift a (arc v k)) := by
  obtain ⟨w,hw,hw'⟩ := Bands.square_root hv
  let a := (w^(k-1))⁻¹
  have ha : ‖a‖=1 := by rw [show a=(w^(k-1))⁻¹ from rfl,norm_inv,norm_pow,hw,one_pow,inv_one]
  have hn := unit_ne ha
  have hg := unit_ne hv
  have hc : (shift a (arc v k)).card=k := by rw [shift_size hn,hd.card hg (by omega)]
  have he : a^2*v^(k-1)=1 := by
    unfold a
    rw [inv_pow,←pow_mul,mul_comm (k-1) 2,pow_mul,hw',inv_mul_cancel₀ (pow_ne_zero _ hg)]
  have mid (i : ℕ) (hi : 2*i=k-1) : a*v^i=1 := by
    unfold a
    rw [←hw',←pow_mul,hi,inv_mul_cancel₀ (pow_ne_zero _ (unit_ne hw))]
  refine ⟨a,ha,unit_shift ha (arc_unit_set hv _),
    rigid_shift hn (arc_aperiodic hk hg (fun i hi hj => hd _ hi (by omega))),?_,?_,?_⟩
  · refine eq_of_subset_of_card_le ?_ (by rw [card_inv])
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_inv.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_shift.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp hy
    refine mem_shift.mpr ⟨_,mem_arc.mpr ⟨k-1-i,by omega,rfl⟩,?_⟩
    have hne := mul_ne_zero hn (pow_ne_zero i hg)
    apply mul_right_cancel₀ hne
    rw [inv_mul_cancel₀ hne,mul_mul_mul_comm,←pow_add,show k-1-i+i=k-1 by omega,←pow_two,he]
  · rw [hc,Nat.odd_iff]
    intro hp
    exact mem_shift.mpr ⟨_,mem_arc.mpr ⟨k/2,by omega,rfl⟩,mid _ (by omega)⟩
  intro x hx hp
  obtain ⟨y,hy,rfl⟩ := mem_shift.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_arc.mp hy
  have hindex : 2*i=k-1 := by
    apply hd.inj hg (by omega) (by omega)
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    rw [mul_comm 2 i,pow_mul,←mul_pow,hp,he]
  exact ⟨by rw [hc,Nat.odd_iff];omega,mid _ hindex⟩

/-- One formula depending only on the three integer parameters. The
step and the phase of the long arc do not enter. -/
theorem affine_long (ht : UnitSet T) (hr : RigidChoice T) (hh : 0<h)
    (hk : 2*k=T.card+1) (hn : large n T.card) (hw : T.card*h+7≤2*n)
    (hs : ¬Punctured T k) (hl : n≤k*h) (hsupp : LongTest T k) :
    (Bands.fibre T h n).ncard=longCount k h n := by
  have hk' := wide_rank ht hk (fun he => hs ((narrow_test ht hk).mp he))
  have hc := hsupp.count ht hr hk hk'
  obtain ⟨x,hx,v,hv,hd,he⟩ := hsupp
  obtain ⟨a,ha,hx'⟩ := Bands.square_root (ht _ hx)
  rw [←hx'] at he
  have hu := ratio_unit ht _ hv
  have f := solution_arc ha hu (fun _ h₁ h₂ => hd _ h₁ (by omega)) (by omega : 0<k) he
  obtain ⟨b,hb,s⟩ := arc_axis hu hd (by omega)
  have hp := congrArg (·*h) hk
  rw [mul_assoc,Nat.add_mul,one_mul] at hp
  have hh' : 5≤h := by omega
  have hn' : 5≤n := by have := hn.1;omega
  have hy : (shift b (arc v k)).card=k := by
    rw [shift_size (unit_ne hb),hd.card (unit_ne hu) (by omega)]
  have hz : (2*(shift b (arc v k)).card-1)*h<2*n := by
    rw [hy,show 2*k-1=T.card by omega]
    omega
  rw [fibre_circular ht hr hh hk hn hw (fun h => hs h.2.2),Set.ncard_coe_finset,
    only_pair_classes ht hr f hc hh n,sampleClasses_rotate hh (unit_ne ha),
    ←sampleClasses_rotate hh (unit_ne hb),s.count hh' hn' hz,hy]

end Directions.Corona
