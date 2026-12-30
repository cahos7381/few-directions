module

public import Addenda.Counting.Critical28Rules

/-!
# The order forced by a cut and the role of the missing orbit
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

variable {e i l : ℕ} {o : Bool}

theorem whole_order (ht : UnitSet S) (hz : z∈S) (hs : S=layer S.card z)
    (ho : InOrbit S n) : S.card∣n := by
  by_cases hn : n=0
  · rw [hn];exact dvd_zero _
  have hp := card_pos.mpr (show S.Nonempty from ⟨_,hz⟩)
  apply (down_roots hp (by omega : 0<n)).mp
  intro x hx
  have he := ho _ (hs.symm.subset (mem_image.mpr ⟨_,hx,rfl⟩)) _ hz
  rw [mul_pow] at he
  exact (mem_roots (by omega : 0<n)).mpr (mul_left_cancel₀
    (pow_ne_zero _ (unit_ne (ht _ hz))) (he.trans (mul_one _).symm))

namespace Node

variable (s : Node T h z) (ht : UnitSet T)
include s ht

theorem period (ho : InOrbit T n) : h∣n := by
  by_cases hn : n=0
  · rw [hn];exact dvd_zero _
  apply (down_roots s.pos (by omega : 0<n)).mp
  intro v hv
  have hp : 0<((proj h T).erase z).card := by
    rw [card_erase_of_mem s.key];have := s.wide;omega
  obtain ⟨c,hc⟩ := card_pos.mp hp
  obtain ⟨hc',hc⟩ := mem_erase.mp hc
  obtain ⟨x,hx,rfl⟩ := in_proj.mp hc
  have hm : x*v∈T := by
    apply s.join.subset
    rw [in_assemble s.pos,mul_pow,(mem_roots s.pos).mp hv,mul_one]
    exact Or.inl ⟨hc',in_proj.mpr ⟨_,hx,rfl⟩⟩
  have he := ho _ hm _ hx
  rw [mul_pow] at he
  exact (mem_roots (by omega : 0<n)).mpr (mul_left_cancel₀
    (pow_ne_zero _ (unit_ne (ht _ hx))) (he.trans (mul_one _).symm))

omit s ht in
theorem down (ho : InOrbit T (h*q)) : InOrbit (proj h T) q := by
  rintro u hu v hv
  obtain ⟨x,hx,rfl⟩ := in_proj.mp hu
  obtain ⟨y,hy,rfl⟩ := in_proj.mp hv
  rw [←pow_mul,←pow_mul]
  exact ho _ hx _ hy

theorem period_full (ho : InOrbit T n) (hw : Whole T h z) :
    (proj h T).card*h∣n := by
  obtain ⟨q,hq⟩ := s.period ht ho
  rw [hq] at ho ⊢
  rw [mul_comm _ h]
  exact mul_dvd_mul_left h (whole_order (power_unit ht _) s.key hw.eqn (down ho))

theorem period_arc (ho : InOrbit T n) (hw : ArcTest (proj h T) z) :
    n=0 ∨ (proj h T).card*h<n := by
  by_cases hn : n=0
  · exact Or.inl hn
  right
  obtain ⟨q,hq⟩ := s.period ht ho
  rw [hq] at ho hn ⊢
  have hp : 0<q := Nat.pos_of_ne_zero (fun hd => hn (by rw [hd,mul_zero]))
  have hu := power_unit ht h
  have he := down ho
  have hl := he.card hp hu
  rw [mul_comm _ h]
  apply Nat.mul_lt_mul_of_pos_left _ s.pos
  refine lt_of_le_of_ne hl ?_
  intro hf
  have hz := unit_ne (hu z s.key)
  refine layer_not_rigid (by have := s.wide;omega) hz ?_ (hw.rigid hu s.odd)
  refine eq_of_subset_of_card_le ?_ (by rw [card_layer (by omega) hz])
  intro x hx
  rw [mem_layer (by omega) hz,hf]
  exact he _ hx _ s.key

omit ht in
theorem inner_room (hw : Whole T h z) : Room (slice h T z) h true := by
  refine ⟨slice_orbit _ _ _,fun _ => ⟨s.group,?_⟩⟩
  intro u hu i hi ho
  obtain ⟨x,hx,rfl⟩ := in_proj.mp hu
  rw [(in_slice.mp hx).2] at ho
  have he : missingOrbit (slice h T z) h z=missingOrbit T h z := by
    ext a
    simp only [missingOrbit,mem_sdiff,mem_lift s.pos,mem_singleton,in_slice]
    tauto
  rw [he] at ho
  exact le_of_not_gt (fun hil => hw.minimal i (mem_range.mpr hil) hi ho)

theorem outside (ho : Room T n true) (hw : Whole T h z) :
    (proj h T).card*h<n := by
  have hn := ho.2 rfl
  have he := s.period_full ht ho.1 hw
  have hp : 0<(proj h T).card := by have := s.wide;omega
  refine lt_of_le_of_ne (Nat.le_of_dvd (by have := hn.1;omega) he) ?_
  intro hf
  obtain ⟨x,hx,hx'⟩ := in_proj.mp s.key
  have hs : InOrbit (missingOrbit T n (x^n)) h := by
    have once (a : ℂ) (ha : a∈missingOrbit T n (x^n)) : a^h=z := by
      obtain ⟨ha,ha'⟩ := mem_sdiff.mp ha
      rw [mem_lift (by have := hn.1;omega),mem_singleton,←hf,mul_comm _ h,pow_mul,pow_mul,hx'] at ha
      by_contra hh
      apply ha'
      apply s.join.subset
      rw [in_assemble s.pos]
      exact Or.inl ⟨hh,hw.eqn.symm.subset ((mem_layer hp (unit_ne (s.norm ht))).mpr ha)⟩
    exact fun _ ha _ hb => (once _ ha).trans (once _ hb).symm
  have hl := hn.2 _ (in_proj.mpr ⟨_,hx,rfl⟩) _ s.pos hs
  have hd := Nat.mul_le_mul_right h s.wide
  have := s.group
  omega

end Node


end Critical

end Bands
end Directions
