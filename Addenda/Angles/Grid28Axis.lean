module

public import Addenda.Results.JamisonSupportSpectrum

/-!
# Which primitive words carry a reflection of the lifted sample?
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


namespace LatticeGrid

variable {A V U B : Finset ℂ} {q j : ℕ}

theorem reflection_iff (s : Choice X k d) (hr : RigidChoice X) :
    Reflected X ↔ AntipodeFree X := by
  have hk := s.positive
  have hd := s.omitted
  have hn := unit_ne (roots_unit (by omega : 0<2*k) hd)
  rw [←s.fixed]
  have he : flip (-d) X= -flip d X := by rw [flip_eq,Turn.Neck.shift_neg,←flip_eq]
  refine ⟨?_,fun hf => ⟨-d,neg_ne_zero.mpr hn,he.trans hf⟩⟩
  rintro ⟨a,ha,hh⟩
  have hm := ((solution_hole hk s.sign).mpr ⟨s,hr⟩).labels
  have ht : flip (a^2) (hole k d)=hole k d := by rw [←hm,←flip_pair,hh]
  have hf := flip_hole hk hd
  rw [flip_eq] at ht hf
  have hw := same_shift (hole_rigid hk hd) (pow_ne_zero 2 hn) ht hf
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw with rfl|h
  · exact (s.not_fixed hh).elim
  rwa [←he,←h]

theorem point_axis (s : Choice X k d) :
    ∃ a:ℂ, ‖a‖=1 ∧ a^2= -d ∧ (Odd k → a∈X) := by
  have hk := s.positive
  obtain ⟨u,hu,he⟩ := square_root (show ‖-d‖=1 by
    rw [norm_neg,roots_unit (by omega : 0<2*k) s.omitted])
  by_cases hp : Odd k
  · have hw : u∈roots (2*k) := by
      rw [mem_roots (by omega),pow_mul,he,hp.neg_pow,s.sign,neg_neg]
    by_cases hv : u∈X
    · exact ⟨u,hu,he,fun _ => hv⟩
    have hm := (s.toggle hw).mpr hv
    have hf : d/u= -u := by
      apply (div_eq_iff (unit_ne hu)).mpr
      rw [neg_mul,←pow_two,he,neg_neg]
    exact ⟨-u,by rw [norm_neg,hu],by rw [neg_sq,he],fun _ => hf ▸ hm⟩
  exact ⟨u,hu,he,fun ho => (hp ho).elim⟩

theorem normalized (s : Choice X k d) (hr : RigidChoice X) (hs : AntipodeFree X) :
    ∃ a:ℂ, ‖a‖=1 ∧ Axis (shift a X) := by
  obtain ⟨u,hu,he,hm⟩ := point_axis s
  have hn := unit_ne hu
  have ha : ‖u⁻¹‖=1 := by rw [norm_inv,hu,inv_one]
  have hv := inv_ne_zero hn
  have hk := s.positive
  have hy := ((solution_hole hk s.sign).mpr ⟨s,hr⟩).unit
  have hx : shift (-d) X⁻¹=X := by rw [Turn.Neck.shift_neg,←flip_eq,s.fixed.mpr hs]
  refine ⟨_,ha,unit_shift ha hy,rigid_shift hv hr,?_,?_,?_⟩
  · refine eq_of_subset_of_card_le ?_ (by rw [card_inv])
    intro z hz
    obtain ⟨x,hx',rfl⟩ := mem_inv.mp hz
    obtain ⟨y,hy',rfl⟩ := mem_shift.mp hx'
    have hm' : -d*y⁻¹∈X := hx.subset (mem_shift.mpr ⟨_,inv_mem_inv hy',rfl⟩)
    refine mem_shift.mpr ⟨_,hm',?_⟩
    rw [←he,pow_two,←mul_assoc,inv_mul_cancel_left₀ hn,mul_inv,inv_inv]
  · rw [shift_size hv,s.size]
    exact fun hf => mem_shift.mpr ⟨_,hm hf,inv_mul_cancel₀ hn⟩
  intro x hx' hx''
  obtain ⟨y,hy',rfl⟩ := mem_shift.mp hx'
  have he' : y^2=u^2 := by
    rw [mul_pow,inv_pow,inv_mul_eq_one₀ (pow_ne_zero _ hn)] at hx''
    exact hx''.symm
  have hf : Odd k := by
    by_contra hh
    have hq : Even k := Nat.not_odd_iff_even.mp hh
    have h := (mem_roots (by omega : 0<2*k)).mp (s.sub hy')
    rw [pow_mul,he',he,hq.neg_pow,s.sign] at h
    norm_num at h
  rw [shift_size hv,s.size]
  refine ⟨hf,?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he' with h|h
  · rw [h,inv_mul_cancel₀ hn]
  exact (hs _ (hm hf) (h ▸ hy')).elim

theorem reflected_count (s : Choice X k d) (hr : RigidChoice X) (hs : AntipodeFree X)
    (hh : 5≤h) (hn : 5≤n) (hw : (2*k-1)*h<2*n) :
    (sampleClasses X h n).card=longCount k h n := by
  obtain ⟨a,ha,hu⟩ := normalized s hr hs
  have he : (shift a X).card=k := by rw [shift_size (unit_ne ha),s.size]
  have := hu.count hh hn (by rwa [he])
  rwa [sampleClasses_rotate (by omega) (unit_ne ha),he] at this

end LatticeGrid

end Bands
end Directions
