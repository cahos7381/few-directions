/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticPoleReduction
public import Lift30.Thresholds.ThirdCoordinates

/-!
# Extending a fixed quadratic coordinate system across the entire sample
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase



namespace External
open Chord _root_.Directions.Polar
variable {p : ℂ} {V : Finset ℂ}

theorem axes_neg (hx : Axes K u x) : Axes K u (-x) := by
  obtain ⟨hr,r,hr',hi⟩ := hx
  exact ⟨by rw [Complex.neg_re];exact K.neg_mem hr,-r,K.neg_mem hr',by rw [Complex.neg_im,hi,neg_mul]⟩

theorem axes_add (hx : Axes K u x) (hy : Axes K u y) : Axes K u (x+y) := by
  obtain ⟨hr,r,hr',hi⟩ := hx
  obtain ⟨hs,s,hs',hj⟩ := hy
  exact ⟨K.add_mem hr hs,r+s,K.add_mem hr' hs',by rw [Complex.add_im,hi,hj,add_mul]⟩

theorem axes_smul (ha : α∈K) (hx : Axes K u x) : Axes K u (α • x) := by
  obtain ⟨hr,r,hr',hi⟩ := hx
  exact ⟨by rw [Complex.smul_re,smul_eq_mul];exact K.mul_mem ha hr,α*r,K.mul_mem ha hr',by rw [Complex.smul_im,smul_eq_mul,hi,mul_assoc]⟩

theorem det_repr (hd : det x y≠0) (z : ℂ) : z=(det z y/det x y) • x+(det x z/det x y) • y := by
  apply Complex.ext <;> simp only [Complex.add_re,Complex.smul_re,Complex.add_im,Complex.smul_im,smul_eq_mul]
    <;> field_simp <;> unfold det <;> ring

theorem coeff (hg : General P) (hp : Over K P) (hn : 2≤P.card)
    (hx : x∈P) (hy : y∈P) (hz : z∈P) (hw : w∈P) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    ∃ α∈K, ∃ β∈K, w-x=α • (y-x)+β • (z-x) := by
  obtain ⟨F,hF⟩ := (Three.coordinates hg hn).mp hp
  have hh (p : ℂ) (h : p∈P) : PointOver K (F p-F x) :=
    point_sub (hF _ (mem_image_of_mem _ h)) (hF _ (mem_image_of_mem _ hx))
  have hd : det (F y-F x) (F z-F x)≠0 := by
    intro h
    have he := F.injective.ne hxy
    have hf := F.injective.ne hxz
    have hc := (code_eq_iff_det (sub_ne_zero.mpr he.symm) (sub_ne_zero.mpr hf.symm)).mpr h
    exact hg.image_affine F _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
      _ (mem_image_of_mem _ hz) he hf (F.injective.ne hyz) ((collinear_iff_code he hf).mpr hc)
  have hs := (hh _ hy).det_mem (hh _ hz)
  refine ⟨_,K.div_mem ((hh _ hw).det_mem (hh _ hz)) hs,
    _,K.div_mem ((hh _ hy).det_mem (hh _ hw)) hs,?_⟩
  apply F.linear.injective
  rw [map_add,map_smul,map_smul,←affine_sub,←affine_sub,←affine_sub]
  exact det_repr hd _

theorem extend (hg : General P) (hp : Over K P) (hs : A⊆P) (hn : 3≤A.card)
    (hu : ∀ x∈A, Axes K u x) : ∀ x∈P, Axes K u x := by
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hn
  intro w hw
  obtain ⟨α,hα,β,hβ,he⟩ := coeff hg hp (by have := card_le_card hs;omega)
    (hs hx) (hs hy) (hs hz) hw hxy hxz hyz
  rw [←sub_add_cancel w x,he,sub_eq_add_neg,sub_eq_add_neg]
  exact axes_add (axes_add (axes_smul hα (axes_add (hu _ hy) (axes_neg (hu _ hx))))
    (axes_smul hβ (axes_add (hu _ hz) (axes_neg (hu _ hx))))) (hu _ hx)

theorem dense_ratio (hh : 0<h) (ha : OneLayer A h) (hx : x∈Directions.roots h) : x∈A/A := by
  let V := A.image (x*·)
  have hi : V.card=A.card := card_image_of_injective _ (mul_right_injective₀ (root_nz hh hx))
  have hs : A∪V⊆Directions.roots h := union_subset ha.sub
    (image_subset_iff.mpr fun _ hy => mul_mem_roots hh hx (ha.sub hy))
  have hc := card_le_card hs
  rw [card_roots hh] at hc
  have hm := card_union_add_card_inter A V
  obtain ⟨y,hy⟩ := card_pos.mp (show 0<(A∩V).card by have := ha.dense;omega)
  obtain ⟨hy,hv⟩ := mem_inter.mp hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
  exact mem_div.mpr ⟨_,hy,_,hz,mul_div_cancel_right₀ _ (root_nz hh (ha.sub hz))⟩

end External

end Directions.BandGap.Lift.Drop.Gram.Window
