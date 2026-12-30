module

public import Addenda.Counting.Critical28Spectrum

/-!
# Checking a progression by its first two terms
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

variable {D : Finset ℂ} {g : ℕ}

theorem proj_arc (g : ℂ) (k h : ℕ) :
    proj h (arc g k) = arc (g^h) k := by
  ext z
  rw [in_proj,mem_arc]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp hx
    exact ⟨i,hi,by rw [←pow_mul,mul_comm h,pow_mul]⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨_,mem_arc.mpr ⟨i,hi,rfl⟩,by rw [←pow_mul,mul_comm i,pow_mul]⟩

theorem reduced_arc (hv : v≠0) (hd : Distinct v (2*k)) : Reduced (arc v k) := by
  intro h f
  have hp := f.pos
  have ht := f.many
  have hc := f.cost
  by_contra he
  rw [hd.card hv (by omega)] at hc
  let m := (proj h (arc v k)).card
  change m*h<k+h at hc
  change 2≤m at ht
  have hm : m<k := by
    have he := Nat.mul_le_mul_left m (by omega : 2≤h)
    have hy := Nat.mul_le_mul_right (h-2) ht
    have ht' := Nat.mul_le_mul_left m (by omega : 2≤h)
    rw [Nat.mul_sub m] at hy
    omega
  have hh : m*h<2*k := by have := Nat.mul_le_mul_right h ht;omega
  have hq : Distinct (v^h) (m+1) := by
    intro i hi hi'
    rw [←pow_mul]
    exact hd _ (Nat.mul_pos hp hi) ((Nat.mul_le_mul_left h (show i≤m by omega)).trans_lt
      (by rwa [mul_comm h]))
  have hs : arc (v^h) (m+1)⊆proj h (arc v k) := by
    rw [proj_arc]
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp hx
    exact mem_arc.mpr ⟨_,by omega,rfl⟩
  have hc' := card_le_card hs
  rw [hq.card (pow_ne_zero _ hv) le_rfl] at hc'
  exact (Nat.not_succ_le_self m) hc'

theorem reduced_runform (r : RunForm A k) : Reduced A := by
  obtain ⟨a,v,ha,hv,hd,rfl⟩ := r
  exact (reduced_arc (unit_ne hv) hd).shifted (unit_ne ha)

theorem arc_unit_set (hv : ‖v‖=1) (k : ℕ) : UnitSet (arc v k) := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_arc.mp hz
  rw [norm_pow,hv,one_pow]

theorem solution_arc (hu : ‖u‖=1) (hv : ‖v‖=1) (hd : Distinct v (2*k))
    (hk : 0<k) (he : T=shift (u^2) (arc v (2*k-1))) :
    Solution (shift u (arc v k)) T := by
  refine ⟨unit_shift hu (arc_unit_set hv k),by rw [shift_product,arc_products hk,he],?_⟩
  rw [he,shift_size (unit_ne hu),shift_size (pow_ne_zero _ (unit_ne hu)),
    hd.card (unit_ne hv) (by omega),hd.card (unit_ne hv) (by omega)]
  omega

/-- Only the direction support and its ratios need to be searched. -/
def LongTest (T : Finset ℂ) (k : ℕ) : Prop :=
  ∃ x∈T, ∃ v∈T/T, Distinct v (2*k+1) ∧ T=shift x (arc v (2*k-1))

theorem first_terms (hk : 2≤k) (ha : a≠0) (he : T=shift a (arc v (2*k-1))) :
    a∈T ∧ v∈T/T := by
  have hu : a∈T := by
    rw [he]
    exact mem_shift.mpr ⟨_,mem_arc.mpr ⟨0,by omega,pow_zero _⟩,mul_one _⟩
  have hv : a*v∈T := by
    rw [he]
    exact mem_shift.mpr ⟨_,mem_arc.mpr ⟨1,by omega,pow_one _⟩,rfl⟩
  exact ⟨hu,mem_div.mpr ⟨_,hv,_,hu,mul_div_cancel_left₀ _ ha⟩⟩

theorem LongRun.test (r : LongRun A) (f : Solution A T) (hk : 2≤A.card) :
    LongTest T A.card := by
  obtain ⟨a,v,ha,-,hd,he⟩ := r
  have ht := f.labels.symm
  conv at ht => rhs;rw [he,shift_product,arc_products (by omega)]
  obtain ⟨hq,hv⟩ := first_terms hk (pow_ne_zero _ (unit_ne ha)) ht
  exact ⟨_,hq,_,hv,hd,ht⟩

theorem LongTest.count (f : LongTest T k) (ht : UnitSet T) (hr : RigidChoice T)
    (hw : 2*k=T.card+1) (hk : 2≤k) : (catalogue T).card=2 := by
  obtain ⟨x,hx,v,hv,hd,he⟩ := f
  obtain ⟨a,ha,hx'⟩ := square_root (ht _ hx)
  rw [←hx'] at he
  have hu := ratio_unit ht _ hv
  have s := solution_arc ha hu (fun i hi hj => hd _ hi (by omega)) (by omega : 0<k) he
  have hc : (shift a (arc v k)).card=k := by have := s.width;omega
  apply LongRun.pair _ s hr (by omega)
  exact ⟨a,v,ha,hu,by rwa [hc],by rw [hc]⟩

end Critical

end Bands
end Directions
