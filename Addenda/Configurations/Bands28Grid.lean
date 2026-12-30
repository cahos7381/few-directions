module

public import Addenda.Configurations.Bands28Ambiguity

/-!
# Statements for the original direction circle, before passing to any quotient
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

variable {D : Finset ℂ}

/-- The input is a finite set of directions coded by z / conjugate z. -/
def realizations (D : Finset ℂ) (n : ℕ) : Set (Set (Finset ℂ)) :=
  {C | ∃ P, General P ∧ P.card=n ∧ codes P=D ∧ affineClass P=C}

/-- All equally spaced directions except one equally spaced orbit. -/
def grid (k h : ℕ) : Finset ℂ := roots (2*k*h) \ roots h

def GridForm (D : Finset ℂ) (k h : ℕ) : Prop :=
  ∃ c, ‖c‖=1 ∧ D=shift c (grid k h)

theorem quotient_label (hd : UnitSet D) (hh : 0<h) (he : Exact D h)
    (hn : 0<D.card) :
    ∃ T, UnitSet T ∧ RigidChoice T ∧ D=Palette h T ∧ D.card=T.card*h := by
  let B := D.image (-·)
  have hs : Exact B h := exact_neg he
  have hu : UnitSet B := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    rw [norm_neg,hd _ hv]
  let T := B.image (·^h)
  have ht : UnitSet T := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    rw [norm_pow,hu _ hv,one_pow]
  have hf : D=Palette h T := by
    unfold Palette T
    rw [hs.periodic.fill hh hu]
    simp [B,image_image]
  refine ⟨T,ht,?_,hf,by rw [hf,palette_size hh ht]⟩
  intro c hc
  obtain ⟨x,hx⟩ := card_pos.mp hn
  have hv : (-x)^h∈T := mem_image_of_mem _ (mem_image_of_mem _ hx)
  have hn' := (mul_ne_zero_iff.mp (unit_ne (ht _ (hc _ hv)))).1
  exact hs.trivial hh hu hn' hc

theorem grid_palette (hh : 0<h) (k : ℕ) :
    Palette h (hole k 1)=shift (-1) (grid k h) := by
  have he : Phase.lift h (hole k 1)=grid k h := by
    ext z
    rw [mem_lift hh,hole,mem_erase,grid,mem_sdiff,mem_roots hh]
    by_cases hk : 0<k
    · rw [mem_roots (by omega : 0<2*k),mem_roots (Nat.mul_pos (by omega : 0<2*k) hh),
        ←pow_mul,mul_comm h,and_comm]
    simp [show k=0 by omega,roots]
  rw [Palette,he,Turn.Neck.turned,neg_def]

theorem standard_rotate (hk : 0<k) :
    standard k=shift (Phase.target k) (hole k 1) := by
  have hp : 0<2*k := by omega
  have he := double_root hk (Phase.target_pow hk)
  have hn := unit_ne (roots_unit hp he)
  symm
  refine eq_of_subset_of_card_le ?_ (by
    rw [shift_size hn]
    have := hole_size hk he
    have := hole_size hk (one_mem_roots hp)
    unfold standard;omega)
  intro z hz
  obtain ⟨w,hw,rfl⟩ := mem_shift.mp hz
  obtain ⟨hw',hw⟩ := mem_erase.mp hw
  exact mem_erase.mpr ⟨fun h => hw' (mul_left_cancel₀ hn (h.trans (mul_one _).symm)),
    mul_mem_roots hp he hw⟩

theorem palette_turn (hh : 0<h) (ha : a≠0) (T) :
    shift a (Palette h T)=Palette h (shift (a^h) T) := by
  rw [Palette,Palette,←lift_scale hh ha,shift,shift,image_image,image_image]
  exact image_congr fun _ _ => mul_neg ..

theorem grid_shift (hk : 0<k) (hh : 0<h) (hc : ‖c‖=1) :
    ∃ T, UnitSet T ∧ Punctured T k ∧ shift c (grid k h)=Palette h T := by
  have hv := double_root hk (Phase.target_pow hk)
  have ht := roots_unit (by omega : 0<2*k) hv
  let a := (-c)^h/Phase.target k
  have ha : ‖a‖=1 := by unfold a;rw [norm_div,norm_pow,norm_neg,hc,one_pow,ht,div_one]
  refine ⟨_,unit_shift ha (standard_info hk).1,⟨a,ha,rfl⟩,?_⟩
  rw [standard_rotate hk,shift_comp,show a*Phase.target k=(-c)^h from
      div_mul_cancel₀ _ (unit_ne ht),
      ←palette_turn hh (neg_ne_zero.mpr (unit_ne hc)),grid_palette hh,shift_comp]
  simp

theorem grid_iff (hk : 0<k) (hh : 0<h) (ht : UnitSet T) :
    GridForm (Palette h T) k h ↔ Punctured T k := by
  constructor
  · rintro ⟨c,hc,he⟩
    obtain ⟨U,hu,hs,hf⟩ := grid_shift hk hh hc
    rwa [(palette_injective hh ht hu).mp (he.trans hf)]
  rintro ⟨a,ha,rfl⟩
  have hv := roots_unit (by omega : 0<2*k) (double_root hk (Phase.target_pow hk))
  have he : ‖a*Phase.target k‖=1 := by rw [norm_mul,ha,hv,one_mul]
  obtain ⟨z,hz⟩ := root_exists hh (unit_ne he)
  have hu : ‖z‖=1 := (pow_left_inj₀ (norm_nonneg z) zero_le_one hh.ne').mp
    (by rw [←norm_pow,hz,he,one_pow])
  refine ⟨-z,by rw [norm_neg,hu],?_⟩
  change Palette h (shift a (standard k))=_
  rw [standard_rotate hk,shift_comp,←hz,←palette_turn hh (unit_ne hu),grid_palette hh,shift_comp]
  simp

theorem grid_realizations (hk : 0<k) (hh : 0<h) (n) :
    realizations (grid k h) n=fibre (standard k) h n := by
  obtain ⟨T,_,hs,he⟩ := grid_shift hk hh (c:=1) norm_one
  rw [shift_one] at he
  rw [he,←hs.fibre hh n]
  rfl

end Bands
end Directions
