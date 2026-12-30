/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.GramHyperRun
/-!
# Counting the signed run and reading its trace from four directions
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Hyper

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

variable {α β γ δ : ℝ} {X₀ Y₀ D : Finset ℝ}


theorem projected_ratio (a b c d : ℝ) :
    Arithmetic.ratio (-wrap a) (-wrap b) (-wrap c) (-wrap d) =
      Arithmetic.ratio (a:ℂ) b c d := by
  have he := ratio_formula (AffineEquiv.refl ℝ ℂ) (a:=Directions.axis a) (b:=Directions.axis b)
    (c:=Directions.axis c) (d:=Directions.axis d) (axis_ne _) (axis_ne _) (axis_ne _) (axis_ne _)
  change Arithmetic.ratio (wrap a) (wrap b) (wrap c) (wrap d)=_ at he
  have hi : ∀ p q r s : ℂ, Arithmetic.ratio (-p) (-q) (-r) (-s)=Arithmetic.ratio p q r s := by
    intro p q r s
    rw [Arithmetic.ratio,Arithmetic.ratio,show -r - -p= -(r-p) by ring,
      show -s - -q= -(s-q) by ring,show -q - -p= -(q-p) by ring,show -s - -r= -(s-r) by ring,
      neg_mul_neg,neg_mul_neg]
  rw [hi,he,Arithmetic.ratio]
  simp only [det,axis_re,axis_im,mul_one,one_mul]
  push_cast
  congr 1 <;> ring

namespace Run

variable (o : Run P α β k)
include o

theorem upper (hk : 2≤k) : (codes P).card+4≤2*P.card := by
  let U := (range (2*k-1)).image (fun i : ℕ => -wrap (-(α^2*β^i)))
  let V := (Icc 1 (2*k-3)).image (fun i : ℕ => -wrap (α^2*β^i))
  have hs : codes P⊆U∪V := by
    intro z hz
    obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_codes.mp hz
    rw [chord_code (o.hyp _ hx) (o.hyp _ hy) hne]
    obtain ⟨i,hi,hx'⟩ := (o.mem _).mp hx
    obtain ⟨j,hj,hy'⟩ := (o.mem _).mp hy
    have hu : -wrap (-(α^2*β^(i+j)))∈U :=
      mem_image.mpr ⟨i+j,mem_range.mpr (by omega),rfl⟩
    have hv : i≠j → -wrap (α^2*β^(i+j))∈V := fun h =>
      mem_image.mpr ⟨i+j,mem_Icc.mpr (by omega),rfl⟩
    have he : (point α β i).re*(point α β j).re=α^2*β^(i+j) := by
      rw [point_re,point_re,pow_add];ring
    rcases hx' with rfl|rfl <;> rcases hy' with rfl|rfl
    · rw [he];exact mem_union_right _ (hv (by rintro rfl;contradiction))
    · rw [Complex.neg_re,mul_neg,he];exact mem_union_left _ hu
    · rw [Complex.neg_re,neg_mul,he];exact mem_union_left _ hu
    rw [Complex.neg_re,Complex.neg_re,neg_mul_neg,he]
    exact mem_union_right _ (hv (by rintro rfl;contradiction))
  have hh := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add
    (show U.card≤(range (2*k-1)).card from card_image_le)
    (show V.card≤(Icc 1 (2*k-3)).card from card_image_le)))
  rw [card_range,Nat.card_Icc] at hh
  rw [o.size]
  omega

theorem count (hk : 2≤k) : (lines P).card+4=2*P.card :=
  (card_lines P).symm ▸ le_antisymm (o.upper hk) (hyper_lower o.hyp)

theorem trace (ho : Over K P) (hk : 4≤k) : β+β⁻¹∈K := by
  let F := AffineEquiv.refl ℝ ℂ
  let c := -(α^2)
  have hf : P.image F=P := by simp [F]
  have hx : ∀ i<k, -wrap (c*β^i)∈codes (P.image F) := by
    intro i hi
    have hn : point α β 0≠-point α β i := fun he =>
      (neg_neg_of_pos (point_pos o.scale o.step i)).not_gt
        (by rw [←Complex.neg_re,←he];exact point_pos o.scale o.step 0)
    have hy := code_sub_mem (o.positive (by omega : 0<k)) (o.negative hi) hn
    rw [chord_code (o.hyp _ (o.positive (by omega))) (o.hyp _ (o.negative hi)) hn,
      Complex.neg_re,point_re,point_re] at hy
    rwa [hf,show c*β^i=α*β^0 * -(α*β^i) by unfold c;ring]
  obtain ⟨t,ht,he⟩ := ho.cross F (hx 0 (by omega)) (hx 1 (by omega))
    (hx 2 (by omega)) (hx 3 (by omega))
  rw [projected_ratio] at he
  have hc : c≠0 := neg_ne_zero.mpr (pow_ne_zero 2 o.scale.ne')
  have hβ : β≠0 := by have := o.step;linarith
  have hm := ratio_progression (Complex.ofReal_ne_zero.mpr hc) (Complex.ofReal_ne_zero.mpr hβ)
    (show (β:ℂ)≠1 by exact_mod_cast o.step.ne')
  push_cast at he
  rw [pow_zero,mul_one,pow_one,mul_comm (c:ℂ) _,mul_comm (c:ℂ) _,mul_comm (c:ℂ) _,hm] at he
  have h : t=2+(β+β⁻¹) := by exact_mod_cast he
  rw [show β+β⁻¹=t-2 by linarith]
  exact K.sub_mem ht (by norm_num)

end Run

end Directions.BandGap.Lift.Drop.Gram.Hyper
