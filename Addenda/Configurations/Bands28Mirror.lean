module

public import Addenda.Configurations.Bands28Recovery

/-!
# The endpoint of the allowed arc is a fixed-point-free pairing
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
    {x y z a b c v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}

/-- Pick exactly half the phases and avoid one specified product, including
diagonal products. Together these requirements select one point of every pair. -/
structure Choice (Y : Finset ℂ) (k : ℕ) (d : ℂ) : Prop where
  positive : 0<k
  omitted : d∈roots (2*k)
  sub : Y⊆roots (2*k)
  size : Y.card=k
  avoids : d∉Y*Y

theorem full_arc_roots (hk : 0<k) (hd : Distinct v (2*k)) (hp : v^(2*k)=1) :
    arc v (2*k)=roots (2*k) := by
  have hh : 0<2*k := by omega
  have hv : v≠0 := by rintro rfl; rw [zero_pow hh.ne'] at hp; exact zero_ne_one hp
  refine eq_of_subset_of_card_le ?_ (by rw [card_roots hh,hd.card hv le_rfl])
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_arc.mp hz
  exact power_root hh hp _

theorem end_arc (hk : 0<k) (hd : Distinct v (2*k)) (hp : v^(2*k)=1) :
    arc v (2*k-1)=(roots (2*k)).erase (v^(2*k-1)) := by
  have hh : 0<2*k := by omega
  have hv : v≠0 := by rintro rfl; rw [zero_pow hh.ne'] at hp;exact zero_ne_one hp
  refine eq_of_subset_of_card_le ?_ (by
    rw [card_erase_of_mem (power_root hh hp _),card_roots hh,hd.card hv (by omega)])
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_arc.mp hz
  exact mem_erase.mpr ⟨fun h => hi.ne (hd.inj hv (by omega) (by omega) h),power_root hh hp _⟩

theorem anchor_even {A : Finset ℕ} {r : ℕ} (g : Gap A L r) (h : L+1≤2*A.card) : Even r := by
  have hl := g.short _ g.base
  let i := r/2
  by_contra hn
  have he : i+i+1=r := by
    have := Nat.not_even_iff_odd.mp hn
    unfold i
    obtain ⟨k,hk⟩ := this
    omega
  have hm : mirror L r i=i := by unfold mirror;split <;> omega
  have hi := g.either h (i:=i) (by omega)
  rw [hm,or_self] at hi
  exact (g.avoids i hi i hi).1 he

theorem end_choice (hu : UnitSet X) (hc : X.card=k) (hk : 0<k)
    (ha : ‖a‖=1) (hv : ‖v‖=1) (hd : Distinct v (2*k))
    (hs : X*X⊆shift a (arc v (2*k-1))) (hp : v^(2*k)=1) :
    ∃ (b : ℂ) (Y : Finset ℂ), ‖b‖=1 ∧ b^2=a ∧ X=shift b Y ∧ Choice Y k (v^(2*k-1)) := by
  have hn := unit_ne hv
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<X.card)
  obtain ⟨A,r,f⟩ := chart hu hx (unit_ne ha) hn hs
  have hg := f.gap (by rwa [show 2*k-1+1=2*k by omega])
  obtain ⟨j,hj⟩ := anchor_even hg (by rw [f.exact_size];omega)
  let b := x/v^j
  have hb : ‖b‖=1 := by unfold b;rw [norm_div,norm_pow,hv,one_pow,hu _ hx,div_one]
  have hb' := unit_ne hb
  have e : b^2=a := by
    unfold b
    rw [div_pow,pow_two x,f.square,hj,pow_add,←pow_two,mul_div_cancel_right₀ _
      (pow_ne_zero _ (pow_ne_zero _ hn))]
  let Y := shift b⁻¹ X
  have he : X=shift b Y := by unfold Y;rw [shift_comp,mul_inv_cancel₀ hb',shift_one]
  have hh : 0<2*k := by omega
  refine ⟨b,Y,hb,e,he,hk,power_root hh hp _,?_,by
    unfold Y;rw [shift_size (inv_ne_zero hb'),hc],?_⟩
  · intro y hy
    obtain ⟨p,hp',rfl⟩ := mem_shift.mp hy
    obtain ⟨w,hw,hm⟩ := mem_shift.mp (hs (mul_mem_mul hx hp'))
    obtain ⟨l,hl,rfl⟩ := mem_arc.mp hw
    have hbx : x=b*v^j := (div_mul_cancel₀ _ (pow_ne_zero j hn)).symm
    have ht : b⁻¹*p=v^l/v^j := by
      apply (eq_div_iff (pow_ne_zero j hn)).mpr
      apply mul_left_cancel₀ (unit_ne ha)
      rw [hm,hbx,←e]
      field_simp
    rw [ht,div_eq_mul_inv]
    exact mul_mem_roots hh (power_root hh hp _) (inv_mem_roots hh (power_root hh hp _))
  intro hm
  rw [he,shift_product,e,end_arc hk hd hp] at hs
  obtain ⟨z,hz,h⟩ := mem_shift.mp (hs (mem_shift.mpr ⟨_,hm,rfl⟩))
  exact (mem_erase.mp hz).1 (mul_left_cancel₀ (unit_ne ha) h)

namespace Choice
variable (u : Choice Y k d)
include u

theorem pos : 0<2*k := by have := u.positive;omega

theorem unit : UnitSet Y := fun _ hx => roots_unit u.pos (u.sub hx)

theorem mirror_image :
    Y.image (d/·) = roots (2*k) \ Y := by
  have hn := unit_ne (roots_unit u.pos u.omitted)
  have hf : Function.Injective (d/·) := by
    intro a b h
    apply inv_injective
    change d/a=d/b at h
    rw [div_eq_mul_inv,div_eq_mul_inv] at h
    exact mul_left_cancel₀ hn h
  refine eq_of_subset_of_card_le ?_ (by
    rw [card_sdiff_of_subset u.sub,card_roots u.pos,card_image_of_injective _ hf,u.size];omega)
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  refine mem_sdiff.mpr ⟨?_,?_⟩
  · rw [div_eq_mul_inv]
    exact mul_mem_roots u.pos u.omitted (inv_mem_roots u.pos (u.sub hy))
  intro h
  apply u.avoids
  exact mem_mul.mpr ⟨_,h,_,hy,div_mul_cancel₀ _ (unit_ne (u.unit _ hy))⟩

theorem toggle (hz : z∈roots (2*k)) : d/z∈Y ↔ z∉Y := by
  have hn := unit_ne (roots_unit u.pos hz)
  refine ⟨fun h h' => u.avoids (mem_mul.mpr ⟨_,h,_,h',div_mul_cancel₀ _ hn⟩),?_⟩
  intro h
  obtain ⟨v,hv,he⟩ := mem_image.mp (u.mirror_image.symm.subset (mem_sdiff.mpr ⟨hz,h⟩))
  rw [←he,div_div_cancel₀ (unit_ne (roots_unit u.pos u.omitted))]
  exact hv

theorem missing (hz : z∈roots (2*k)) :
    z∉Y*Y ↔ ∀ y∈Y, z/d*y∈Y := by
  have hd := unit_ne (roots_unit u.pos u.omitted)
  constructor
  · intro h y hy
    let q : Choice Y k z := ⟨u.positive,hz,u.sub,u.size,h⟩
    have hw := q.mirror_image.trans u.mirror_image.symm
    have hall : Y⊆shift (z/d) Y := by
      intro w hwy
      obtain ⟨t,ht',he'⟩ := mem_image.mp (hw.subset (mem_image_of_mem (z/·) hwy))
      have htw := (div_eq_div_iff (unit_ne (u.unit _ ht')) (unit_ne (u.unit _ hwy))).mp he'
      exact mem_shift.mpr ⟨t,ht',by rw [div_mul_eq_mul_div,←htw,mul_comm,mul_div_cancel_right₀ _ hd]⟩
    have eq := eq_of_subset_of_card_le hall
      (by rw [shift_size (div_ne_zero (unit_ne (roots_unit u.pos hz)) hd)])
    exact eq.symm.subset (mem_shift.mpr ⟨y,hy,rfl⟩)
  intro h ht
  have hsub : shift (z/d) Y⊆Y := image_subset_iff.mpr h
  have eq := eq_of_subset_of_card_le hsub
    (by rw [shift_size (div_ne_zero (unit_ne (roots_unit u.pos hz)) hd)])
  obtain ⟨x,hx,y,hy,he⟩ := mem_mul.mp ht
  obtain ⟨p,hp,he'⟩ := mem_shift.mp (eq.symm.subset hx)
  rw [←he',mul_assoc,div_mul_eq_mul_div] at he
  have hn := unit_ne (roots_unit u.pos hz)
  have he'' := (div_eq_iff hd).mp he
  exact u.avoids (mem_mul.mpr ⟨p,hp,y,hy,mul_left_cancel₀ hn he''⟩)

end Choice

end Bands
end Directions
