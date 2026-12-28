module

public import Directions.Conic.PencilPanel

/-!
# A common normalization of observation sets from parallel initial sides
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Directions.ViewPencils
open Grid

variable {D : Finset ℝ} {L R : ℕ} {u v w e f g : ℝ}

open Wiring
variable {P : Finset ℂ} {a b c p q x y : ℂ} {K i : ℕ}

def atBase (a b p : ℂ) : ℂ :=
  ⟨(p.re-a.re)/(b.re-a.re),(p.im-a.im)/(b.re-a.re)⟩

def restore (x y z : ℂ) : ℂ := x + (y.re-x.re) • z

theorem restore_atBase (hab : a.re ≠ b.re) (p : ℂ) :
    restore a b (atBase a b p) = p := by
  have hn := sub_ne_zero.mpr hab.symm
  apply Complex.ext <;> simp only [restore,Complex.add_re,Complex.add_im,Complex.smul_re,
    Complex.smul_im,atBase,smul_eq_mul] <;> field_simp <;> ring

theorem atBase_injective (hab : a.re≠b.re) : Function.Injective (atBase a b) :=
  Function.LeftInverse.injective (restore_atBase hab)

theorem atBase_re (hab : a.re≠b.re) (hpq : p.re≠q.re) :
    (atBase a b p).re ≠ (atBase a b q).re := by
  have hn := sub_ne_zero.mpr hab.symm
  simp only [atBase]
  exact fun h => hpq (by have := (div_left_inj₀ hn).mp h; linarith)

theorem atBase_slope (hab : a.re≠b.re) (hpq : p.re≠q.re) :
    slope (atBase a b p) (atBase a b q) = slope p q := by
  rw [Corners.ratio (atBase_re hab hpq),Corners.ratio hpq]
  simp only [atBase,←sub_div,sub_sub_sub_cancel_right]
  exact div_div_div_cancel_right₀ (sub_ne_zero.mpr hab.symm) _ _

theorem locate (hab : a.re≠b.re) (hap : a.re≠p.re) (hbp : b.re≠p.re)
    (hne : slope a p≠slope b p) :
    point (slope a b,slope a p,slope b p) = atBase a b p := by
  have hr : (slope a b-slope b p)/(slope a p-slope b p)=(p.re-a.re)/(b.re-a.re) := by
    rw [div_eq_div_iff (sub_ne_zero.mpr hne) (sub_ne_zero.mpr hab.symm),mul_comm (p.re-a.re)]
    exact (meet_ends hab hap hbp).symm
  simp only [point,atBase,hr]
  exact Complex.ext rfl (by
    change slope a p*((p.re-a.re)/(b.re-a.re))=(p.im-a.im)/(b.re-a.re)
    rw [←mul_div_assoc,←Views.diff_slope hap])

theorem atBase_mem (hp : Regular P) (ha : a∈P) (hb : b∈P) (ho : p∈P)
    (hab : a≠b) (hap : a≠p) (hbp : b≠p)
    (hw : (slope a b,slope a p,slope b p) ∈ window P L K i) :
    atBase a b p ∈ panel P L K i (slope a b) := by
  have hf : slope a b≠slope b p := by
    rw [slope_symm a b]
    exact slope_diff hp hb ha ho hab.symm hbp hap
  have he : slope a p≠slope b p := by
    rw [slope_symm a p,slope_symm b p]
    exact slope_diff hp ho ha hb hap.symm hbp.symm hab
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hw,rfl,slope_diff hp ha hb ho hab hap hbp,hf,he⟩,
    locate (fun e => hab (hp.sep ha hb e)) (fun e => hap (hp.sep ha ho e))
      (fun e => hbp (hp.sep hb ho e)) he⟩

end Directions.ViewPencils
