module

public import Directions.Arithmetic.Corona28Period

public import Directions.Arithmetic.Corona28Patterns
public import Lift30.Background.Orders.Corona28Bands
public import Directions.Conic.PetalPeriod
public import Directions.Conic.SpinFill

/-!
# The intrinsic rotational order of the directions of an ellipse sample

For directions below 2n−4, every missing diagonal is covered. The
maximal rotation order in coordinates on the circle therefore gives
exactly twice the size of the saturated rim minus the direction count.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn.Petals

variable {P Q R S D : Finset ℂ} {q r h k n m N : ℕ} {a b c p z : ℂ} {F G : PlaneMap}
    {A B H X : Finset ℂˣ}

/-- Diagonal products and the whole code support, with an intrinsic order
and a capacity bound. No assumption of a failure to embed is needed. -/
theorem unit_frame (hu : UnitSet P) (hm : (lines P).card+5 ≤ 2*P.card) :
    codes P = (P*P).image (-·) ∧ ∃ h, Exact (codes P) h ∧ 2*P.card ≤ (lines P).card+h := by
  obtain ⟨A,rfl⟩ := exists_lift hu
  have hP : (lines (coords A)).card=(restricted A).card := by
    rw [card_lines,card_codes_units hu]
  rw [hP,card_coords] at hm
  have hall := Turn.has_all hu hm
  have hA : A.Nonempty := card_pos.mp (by omega)
  let H := (A*A).mulStabilizer
  have hx : Completion A H (A*H) := ⟨hA,rfl,rfl,by rw [hall];omega⟩
  have ht := hx.balance
  have hb := card_le_card hx.contain
  rw [codes_units hu,←hall,hP,←hall,card_coords]
  have hs : coords A * coords A = coords (A*A) :=
    (image_mul (Units.coeHom ℂ) (s:=A) (t:=A)).symm
  rw [hs]
  exact ⟨rfl,H.card,exact_neg (full_order (hA.mul hA)),by omega⟩

theorem disc_erase (hg : General P) (hd : DiscType P) (hm : (lines P).card+7 ≤ 2*P.card) :
    codes (P.erase 0)=codes P := by
  by_cases hz : 0∈P
  · have he : CentredEllipse P 0 :=
      ⟨AffineEquiv.refl _ _,rfl,fun x hx hn => (hd _ hx).resolve_left hn⟩
    obtain ⟨q,h,hs,_⟩ := centred_cyclic hg hz he hm
    have hc := (erase_aligned hs).card
    rw [card_lines,card_lines] at hc
    exact eq_of_subset_of_card_le (codes_mono (erase_subset ..)) hc.ge
  rw [erase_eq_of_notMem hz]

theorem disc_units (hd : DiscType P) : UnitSet (P.erase 0) :=
  fun _ hx => (hd _ (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1

theorem disc_frame (hg : General P) (hd : DiscType P) (hm : (lines P).card+7 ≤ 2*P.card) :
    codes P = ((P.erase 0)*(P.erase 0)).image (-·) ∧
      ∃ h, Exact (codes P) h ∧ 2*(P.erase 0).card ≤ (lines P).card+h := by
  have hc : P.card-1 ≤ (P.erase 0).card := pred_card_le_card_erase
  have he := disc_erase hg hd hm
  have hf := unit_frame (disc_units hd) (by rw [card_lines,he,←card_lines];omega)
  rwa [card_lines,he,←card_lines] at hf

theorem intrinsic (hg : General P) (he : EllipseOrCentre P)
    (hm : (lines P).card+7 ≤ 2*P.card) :
    ∃ (F : PlaneMap) (h : ℕ), DiscType (P.image F) ∧ Exact (codes (P.image F)) h ∧
      2*P.card ≤ (lines P).card+h+2 := by
  obtain ⟨F,hF⟩ := he
  have hd : DiscType (P.image F) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hF _ hy
  have hc := card_image_of_injective P F.injective
  have hl := card_lines_affine F P
  obtain ⟨_,h,hs,hb⟩ := disc_frame (hg.image_affine F) hd (by omega)
  have hh : (P.image F).card-1 ≤ ((P.image F).erase 0).card := pred_card_le_card_erase
  exact ⟨F,h,hd,hs,by omega⟩

theorem intrinsic_ellipse (he : OnEllipse P) (hm : (lines P).card+5 ≤ 2*P.card) :
    ∃ (F : PlaneMap) (h : ℕ), UnitSet (P.image F) ∧ Exact (codes (P.image F)) h ∧
      2*P.card ≤ (lines P).card+h := by
  obtain ⟨F,hF⟩ := he
  have hd : UnitSet (P.image F) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hF _ hy
  have hc := card_image_of_injective P F.injective
  have hl := card_lines_affine F P
  obtain ⟨_,h,hs,hb⟩ := unit_frame hd (by omega)
  exact ⟨F,h,hd,hs,by omega⟩

theorem Periodic.bands (hp : Periodic (codes P) h) (hh : 0<h) :
    Corona.bands P h * h = (lines P).card := by
  rw [card_lines]
  exact (hp.count hh (fun _ hz => codes_unit hz)).symm

/-- A fixed projective class of low-direction sets has an upper capacity.
The possible centre accounts for the extra two on the right. -/
theorem ellipse_capacity (he : OnEllipse P) (hh : 4≤h) (hq : Exact (codes Q) h)
    (ha : Aligned P Q) : 2*P.card ≤ (lines Q).card+h := by
  by_contra! e
  have hm := ha.card
  by_cases hb : (lines P).card+5 ≤ 2*P.card
  · obtain ⟨F,k,_,hk,hn⟩ := intrinsic_ellipse he hb
    have hx := ha.change F (AffineEquiv.refl _ _)
    change Aligned _ (Q.image id) at hx
    rw [image_id] at hx
    have := hx.order (by omega : 2≤k) (by omega : 2≤h) hk hq
    omega
  omega

end Directions.Corona

