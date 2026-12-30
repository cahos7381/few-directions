module

public import Addenda.Configurations.Bands28Interval
public import Lift30.Background.Orders.Corona28Frame

/-!
# From a family of equally spaced direction sets to a finite phase problem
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

/-- A prescribed set of directions. Multiplication by −1 converts codes to chord products. -/
def Palette (h : ℕ) (T : Finset ℂ) : Finset ℂ := (Phase.lift h T).image (-·)

def large (n d : ℕ) := 2000≤n ∧ (2*d)^3*Sight.constant<n

theorem mem_palette (hh : 0<h) : z∈Palette h T ↔ (-z)^h∈T := by
  rw [Palette,mem_image]
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [neg_neg]
    exact (mem_lift hh).mp hp
  intro hz
  exact ⟨-z,(mem_lift hh).mpr hz,neg_neg _⟩

theorem palette_size (hh : 0<h) (ht : UnitSet T) :
    (Palette h T).card=T.card*h := by
  rw [Palette,card_image_of_injective _ neg_injective,card_lift hh ht]

theorem small_bands (hh : 0<h) (hs : codes P⊆Palette h T) : bands P h ≤ T.card := by
  have he : (codes P).image (·^h)⊆shift ((-1)^h) T := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    refine mem_shift.mpr ⟨_,(mem_palette hh).mp (hs hp),?_⟩
    rw [←mul_pow,neg_one_mul,neg_neg]
  unfold bands
  simpa only [shift_size (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]
    using card_le_card he

theorem projection (hh : 0<h) (hu : UnitSet X) :
    (Phase.lift h X).image (·^h)=X := by
  ext x
  rw [mem_image]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (mem_lift hh).mp hv
  intro hx
  obtain ⟨v,hv⟩ := root_exists hh (unit_ne (hu _ hx))
  exact ⟨v,(mem_lift hh).mpr (hv ▸ hx),hv⟩

theorem palette_power (hh : 0<h) (hu : UnitSet X) :
    (Palette h X).image (·^h)=shift ((-1)^h) X := by
  rw [Palette,image_image,shift]
  conv => rhs; rw [←projection hh hu,image_image]
  exact image_congr fun x _ => by simp only [Function.comp_apply, ←mul_pow,neg_one_mul]

theorem palette_mono (h : ℕ) (hs : X⊆Y) : Palette h X⊆Palette h Y := by
  exact image_mono _ (biUnion_subset_biUnion_of_subset_left _ hs)

theorem disc_products (hh : 0<h) (hD : codes P=(S*S).image (-·))
    (hs : codes P⊆Palette h T) :
    S.image (·^h) * S.image (·^h) ⊆ T := by
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have he := (mem_palette hh).mp (hs (hD.symm.subset
    (mem_image_of_mem _ (mul_mem_mul hx hy))))
  rwa [neg_neg,mul_pow] at he

theorem packed_labels (s : Packed S X h) (hD : codes P=(S*S).image (-·)) :
    codes P=Palette h (X*X) := by
  have he : S*S=products S := by
    refine Subset.antisymm ?_ ?_
    · intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
      exact s.coset ((mem_lift s.pos).mp (s.inside hx))
        ((mem_lift s.pos).mp (s.inside hy)) (mul_pow ..)
    intro z hz
    obtain ⟨x,hx,y,hy,-,rfl⟩ := (mem_products s.norm).mp hz
    exact mul_mem_mul hx hy
  rw [hD,he,s.labels,Palette]

theorem arc_norm (hv : ‖v‖=1) (k : ℕ) : UnitSet (arc v k) := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_arc.mp hz
  rw [norm_pow,hv,one_pow]

/-- The coordinate change preserves the actual directions. The selected
vertices are the nonzero points after this change. -/
structure Reading (P : Finset ℂ) (h k : ℕ) (F : PlaneMap) (X : Finset ℂ) : Prop where
  disc : DiscType (P.image F)
  keeps : codes (P.image F) = codes P
  phase : ((P.image F).erase 0).image (·^h)=X
  size : X.card=k
  sample : Packed ((P.image F).erase 0) X h
  actual : codes P=Palette h (X*X)

/-- The directions may omit some of the allowed palette. -/
theorem read (hg : General P) (hh : 0<h) (hk : 2≤k)
    (ha : ‖a‖=1) (hv : ‖v‖=1) (hd : Distinct v (2*k))
    (hs : codes P⊆Palette h (shift a (arc v (2*k-1))))
    (hn : large P.card (2*k-1)) (hc : (2*k-1)*h+7≤2*P.card) :
    ∃ F X, Reading P h k F X ∧ X*X⊆shift a (arc v (2*k-1)) := by
  have ht := unit_shift ha (arc_norm hv (2*k-1))
  have hq : (shift a (arc v (2*k-1))).card=2*k-1 := by
    rw [shift_size (unit_ne ha),hd.card (unit_ne hv) (by omega)]
  have hm := card_le_card hs
  rw [palette_size hh ht,hq,←card_lines] at hm
  have hl := small_bands hh hs
  rw [hq] at hl
  have he := Nat.mul_le_mul_right Sight.constant
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hl) 3)
  obtain ⟨F,hf,hf',hD⟩ := bands_frame hg hn.1 (by omega) hh (he.trans_lt hn.2)
  let S := (P.image F).erase 0
  let X := S.image (·^h)
  have hu : UnitSet X := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rw [norm_pow,disc_units hf _ hz,one_pow]
  have hp : X*X⊆shift a (arc v (2*k-1)) := disc_products hh hD hs
  have hle := (interval hu (unit_ne ha) (unit_ne hv) hd hp (by omega)).1
  have hsub : S⊆Phase.lift h X :=
    fun _ hx => (mem_lift hh).mpr (mem_image_of_mem _ hx)
  have hsize := card_le_card hsub
  rw [card_lift hh hu] at hsize
  have hr : P.card-1≤S.card := by
    rw [←card_image_of_injective P F.injective];exact pred_card_le_card_erase
  rw [Nat.sub_mul,one_mul,mul_assoc] at hc
  have heq : X.card=k := by
    refine le_antisymm hle (le_of_not_gt ?_)
    intro hj
    have hl' := Nat.mul_le_mul_right h (show X.card+1≤k by omega)
    rw [Nat.succ_mul] at hl'
    omega
  have hs' : Packed S X h := by
    refine ⟨hu,hsub,?_⟩
    rw [card_lift hh hu]
    rw [heq] at hsize ⊢
    omega
  exact ⟨F,X,⟨hf,hf',rfl,heq,hs',packed_labels hs' hD⟩,hp⟩

end Bands
end Directions
