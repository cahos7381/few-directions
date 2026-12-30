module

public import Addenda.Configurations.Bands28Fibre

/-!
# The four ways to identify two solutions at the one-hole support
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

def flip (d : ℂ) (X : Finset ℂ) := X.image (d/·)

theorem flip_eq (d : ℂ) (X : Finset ℂ) : flip d X=shift d X⁻¹ := by
  rw [flip,shift,Finset.inv_def,image_image]
  exact image_congr fun _ _ => div_eq_mul_inv _ _

theorem flip_at (hd : d≠0) : z∈flip d X ↔ d/z∈X := by
  rw [flip,mem_image]
  constructor
  · rintro ⟨p,hp,rfl⟩
    rwa [div_div_cancel₀ hd]
  exact fun h => ⟨_,h,div_div_cancel₀ hd⟩

theorem flip_flip (hd : d≠0) (X) : flip d (flip d X)=X := by
  ext z
  rw [flip_at hd,flip_at hd,div_div_cancel₀ hd]

theorem flip_sign (hd : d≠0) (X) : flip d (-X) = -flip d X := by
  ext z
  rw [flip_at hd,mem_neg',mem_neg',flip_at hd,div_neg_eq_neg_div]

theorem flip_pair (d : ℂ) (X) :
    flip d X * flip d X = flip (d^2) (X*X) := by
  ext z
  rw [mem_mul,flip,flip,mem_image]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    exact ⟨_,mul_mem_mul hs ht,by rw [pow_two,mul_div_mul_comm]⟩
  rintro ⟨a,ha,rfl⟩
  obtain ⟨s,hs,t,ht,rfl⟩ := mem_mul.mp ha
  exact ⟨_,mem_image_of_mem _ hs,_,mem_image_of_mem _ ht,by rw [pow_two,mul_div_mul_comm]⟩

theorem flip_hole (hk : 0<k) (hd : d∈roots (2*k)) :
    flip (d^2) (hole k d) = hole k d := by
  have hp : 0<2*k := by omega
  have hn := unit_ne (roots_unit hp hd)
  refine eq_of_subset_of_card_le ?_
    (by rw [flip,card_image_of_injective _ (reflect_injective (pow_ne_zero _ hn))])
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  obtain ⟨hy',hy⟩ := mem_erase.mp hy
  rw [pow_two]
  refine mem_erase.mpr ⟨?_,div_root hp (mul_mem_roots hp hd hd) hy⟩
  intro he
  exact hy' (mul_left_cancel₀ hn ((div_eq_iff (unit_ne (roots_unit hp hy))).mp he).symm)

theorem Solution.neg (s : Solution X T) : Solution (-X) T := by
  have h := s.scale (show ‖(-1 : ℂ)‖=1 by simp)
  rwa [Turn.Neck.turned,neg_sq,one_pow,shift_one] at h

theorem Solution.flip (s : Solution X (hole k d)) (hk : 0<k) (hd : d∈roots (2*k)) :
    Solution (Bands.flip d X) (hole k d) := by
  have hu := roots_unit (by omega : 0<2*k) hd
  refine ⟨?_,by rw [flip_pair,s.labels,flip_hole hk hd],?_⟩
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    rw [norm_div,hu,s.unit _ hy,div_one]
  rw [Bands.flip,card_image_of_injective _ (reflect_injective (unit_ne hu)),s.width]

theorem same_shift (hr : RigidChoice T) (hb : b≠0)
    (he : shift a S=T) (hf : shift b S=T) : a=b := by
  apply (div_eq_one_iff_eq hb).mp
  apply hr
  have ht : shift (a/b) T=T := by
    conv => lhs;rw [←hf,shift_comp,div_mul_cancel₀ _ hb,he]
  exact fun z hz => ht.subset (mem_shift.mpr ⟨_,hz,rfl⟩)

theorem same_label (hh : 0<h) (hk : 0<k) (hd : d∈roots (2*k))
    (s : Solution X (hole k d)) (t : Solution Y (hole k d))
    (hn : 5≤k*h) :
    label h X=label h Y ↔ X=Y ∨ -X=Y ∨ flip d X=Y ∨ -flip d X=Y := by
  have hr := hole_rigid hk hd
  have hv := unit_ne (roots_unit (by omega : 0<2*k) hd)
  have he : X.card=k := by have := s.width;have := hole_size hk hd;omega
  rw [label_eq hh s.unit t.unit (by rwa [he])]
  constructor
  · rintro ⟨a,ha,h|h⟩
    · have hw := t.labels
      rw [←h,shift_product,s.labels] at hw
      have hm := same_shift hr one_ne_zero hw (shift_one _)
      rw [←one_pow 2] at hm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hm with rfl|rfl
      · exact .inl (by rwa [shift_one] at h)
      exact .inr (.inl (by rwa [Turn.Neck.turned] at h))
    have hw := t.labels
    rw [←h,shift_product] at hw
    have hm := (s.flip hk hd).labels
    rw [flip_eq,shift_product] at hm
    have hs := same_shift hr (pow_ne_zero _ hv) hw hm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he|he
    · exact .inr (.inr (.inl (by rw [flip_eq,←he,h])))
    exact .inr (.inr (.inr (by rw [flip_eq,←Turn.Neck.shift_neg,←he,h])))
  rintro (he|he|he|he)
  · exact ⟨1,one_ne_zero,.inl (by rw [shift_one,he])⟩
  · exact ⟨-1,by simp,.inl (by rw [Turn.Neck.turned,he])⟩
  · exact ⟨d,hv,.inr (by rw [←flip_eq,he])⟩
  exact ⟨-d,neg_ne_zero.mpr hv,.inr (by rw [Turn.Neck.shift_neg,←flip_eq,he])⟩

end Bands
end Directions
