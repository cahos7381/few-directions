module

public import Addenda.Counting.Corona28ReflectionModels

/-!
# Where reflection symmetry survives at a recursive cut
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {P Q U V X Y C D T S A B : Finset ℂ} {h q k r n m e : ℕ} {a b c d g v z x y : ℂ}


theorem reflect_pin (f : Solution X T) (hb : Alone X b) :
    Alone (Bands.flip (b*b) X) b := by
  have hn := unit_ne (f.unit _ hb.1)
  refine ⟨(flip_at (mul_ne_zero hn hn)).mpr (by rw [mul_self_div_self]; exact hb.1),?_⟩
  intro x hx y hy hxy
  have hz : (b*b)/x*( (b*b)/y)=b*b := by
    rw [←mul_div_mul_comm,hxy,mul_self_div_self]
  have hp := hb.2 _ ((flip_at (mul_ne_zero hn hn)).mp hx)
    _ ((flip_at (mul_ne_zero hn hn)).mp hy) hz
  have hg := congrArg (fun u => (b*b)/u) hp
  simpa only [div_div_cancel₀ (mul_ne_zero hn hn),mul_self_div_self] using hg

theorem single_pin_no_axis (ht : UnitSet T) (ho : Odd T.card) (hw : 3≤T.card)
    (hp : (pinned T b).card=1) : Bands.flip ((b*b)^2) T≠T := by
  intro he
  obtain ⟨X,hx⟩ := card_pos.mp (show 0<(pinned T b).card by omega)
  obtain ⟨f,hb⟩ := (in_pinned ht ho).mp hx
  have hu := f.unit _ hb.1
  have g := reflected_root f (by rw [norm_mul,hu,one_mul] : ‖b*b‖=1) he
  have hf : Bands.flip (b*b) X=X :=
    card_le_one_iff.mp hp.le ((in_pinned ht ho).mpr ⟨g,reflect_pin f hb⟩) hx
  have hs : X⊆{b} := by
    intro x hx
    exact mem_singleton.mpr (hb.2 _ hx _ (hf.subset (mem_image_of_mem ((b*b)/·) hx))
      (mul_div_cancel₀ _ (unit_ne (f.unit _ hx))))
  have hc := card_le_card hs
  rw [card_singleton] at hc
  have := f.width
  omega

/-- Inverse symmetry of the exceptional slice lifts across a full quotient. No
minimality of the cut, root, or aperiodicity assumption is needed. -/
theorem lift_inner_reflection (hh : 0<h) (ht : UnitSet T) (hz : z∈proj h T)
    (hj : Critical.assemble h (proj h T) z (slice h T z)=T)
    (he : proj h T=layer (proj h T).card z) (hi : Reflected (slice h T z)) :
    Reflected T := by
  obtain ⟨a,ha,hf⟩ := hi
  have hq := card_pos.mpr (show (proj h T).Nonempty from ⟨z,hz⟩)
  have hn := unit_ne (power_unit ht h _ hz)
  have hc : a^h=z*z := by
    obtain ⟨u,hu⟩ := in_fibre hz
    have hw := (in_slice.mp (hf.subset (mem_image_of_mem (a/·) hu))).2
    rw [div_pow,(in_slice.mp hu).2] at hw
    exact (div_eq_iff hn).mp hw
  refine ⟨_,ha,eq_of_subset_of_card_le ?_
    (by rw [Bands.flip,card_image_of_injective _ (reflect_injective ha)])⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  by_cases hx' : x^h=z
  · exact slice_sub (hf.subset (mem_image_of_mem (a/·) (in_slice.mpr ⟨hx,hx'⟩)))
  apply hj.subset
  rw [in_assemble hh,div_pow,hc]
  left
  have hp := (mem_layer hq hn).mp (he.subset (in_proj.mpr ⟨x,hx,rfl⟩))
  refine ⟨fun h => hx' ?_,he.symm.subset ((mem_layer hq hn).mpr ?_)⟩
  · exact (mul_left_cancel₀ hn ((div_eq_iff (pow_ne_zero _ (unit_ne (ht _ hx)))).mp h)).symm
  rw [div_pow,mul_pow,hp,mul_self_div_self]

end Directions.Corona

namespace Directions.Bands.Critical.Node

open Corona Phase Turn Turn.Petals Turn.Shapes Turn.Rim

variable {T : Finset ℂ} {h : ℕ} {z a : ℂ} (s : Node T h z) (ht : UnitSet T)
include s ht

theorem reflection_axis (ha : a≠0) (hf : Bands.flip a T=T) : a^h=z*z := by
  obtain ⟨w,hw,hn⟩ := s.absent ht
  have he : Bands.flip (a^h) (proj h T)=proj h T := by rw [←projected_flip,hf]
  have hp := he.subset (mem_image_of_mem (a^h/·) s.key)
  apply (div_eq_iff (unit_ne (s.norm ht))).mp
  by_contra hz
  apply hn
  apply hf.subset
  apply (flip_at ha).mpr
  apply s.join.subset
  rw [in_assemble s.pos,div_pow,hw]
  exact .inl ⟨hz,hp⟩

theorem arc_asymmetric (hc : ArcTest (proj h T) z) : ¬Reflected T := by
  rintro ⟨a,ha,hf⟩
  obtain ⟨b,-,hb⟩ := square_root (s.norm ht)
  rw [pow_two] at hb
  have he := congrArg (proj h) hf
  rw [projected_flip,s.reflection_axis ht ha hf,←pow_two,←hb] at he
  rw [←hb] at hc
  exact single_pin_no_axis (power_unit ht h) s.odd s.wide
    (hc.pins (power_unit ht h) s.odd s.wide) he

theorem whole_symmetric (hc : Whole T h z) : Reflected T ↔ Reflected (slice h T z) := by
  refine ⟨?_,lift_inner_reflection s.pos ht s.key s.join hc.eqn⟩
  rintro ⟨a,ha,hf⟩
  have he := s.reflection_axis ht ha hf
  refine ⟨_,ha,eq_of_subset_of_card_le ?_
    (by rw [Bands.flip,card_image_of_injective _ (reflect_injective ha)])⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨hx,hz⟩ := in_slice.mp hx
  exact in_slice.mpr ⟨hf.subset (mem_image_of_mem (a/·) hx),
    by rw [div_pow,he,hz,mul_self_div_self]⟩

end Directions.Bands.Critical.Node
