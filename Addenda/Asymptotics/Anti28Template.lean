module

public import Addenda.Asymptotics.Anti28Poly

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


/-- One row of an opposite-value assignment. -/
structure Pencil (p : V) (r : ℕ) (T : V → ℝ) : Prop where
  form : Form r T
  shift : ∀ Y (a : ℝ), T (Y + a • p) = T Y

variable {r : ℕ} {f g : V → ℝ}

theorem Form.linear {y : V → V} (h : ∀ i, Form 1 (fun t => y t i)) (L : V →L[ℝ] ℝ) :
    Form 1 (fun t => L (y t)) := by
  have he : (fun t => L (y t)) = (fun t => ∑ i, L (Pi.single i 1) * y t i) := by
    funext t
    have hh : y t = ∑ i, y t i • Pi.single i (1:ℝ) := by
      conv_lhs => rw [← univ_sum_single (y t)]
      apply sum_congr rfl
      intro i _
      simpa using (Pi.single_smul' i (y t i) (1:ℝ))
    calc
      _ = L (∑ i, y t i • Pi.single i (1:ℝ)) := congrArg L hh
      _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
  rw [he]
  exact Form.sum (f:=fun i t => L (Pi.single i 1) * y t i) fun i _ => (h i).smul _

theorem Form.comp {y : V → V} (hf : Form r f) (h : ∀ i, Form 1 (fun t => y t i)) :
    Form r (fun t => f (y t)) := by
  induction hf with
  | zero => exact Form.zero _
  | constant => exact Form.constant _
  | add ha hb iha ihb => exact iha.add ihb
  | smul c ha ih => exact ih.smul c
  | step ha L ih => exact ih.mul (Form.linear h L)

theorem Form.coord (i : Fin 3) : Form 1 (fun X => X i) :=
  Form.lin (ContinuousLinearMap.proj i)

theorem Form.sub (hf : Form r f) (hg : Form r g) : Form r (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add (hg.smul (-1))

namespace Param

def point (s : ℝ) : V := ![1,s,s*s]
def dir (s t : ℝ) : V := ![0,1,s+t]

variable {s : ℝ}

theorem point_poly (hf : Form r f) : Poly (r+r) (fun t => f (point t)) := by
  rw [← Nat.mul_two]
  apply hf.poly
  intro i
  fin_cases i
  · exact Poly.const _ 1
  · exact Poly.id.mono (by decide)
  · exact Poly.id.mul Poly.id

theorem dir_poly (hf : Form r f) (s : ℝ) : Poly r (fun t => f (dir s t)) := by
  have h : ∀ i, Poly 1 (fun t => dir s t i) := by
    intro i
    fin_cases i
    · exact Poly.const _ 0
    · exact Poly.const _ 1
    · exact (Poly.const 1 s).add Poly.id
  simpa only [Nat.mul_one] using hf.poly (y:=dir s) h

theorem pencil_eval (hf : Pencil (point s) r f) (t : ℝ) :
    f (point t) = (t-s)^r * f (dir s t) := by
  have h : point t = (t-s) • dir s t + (1:ℝ) • point s := by
    funext i
    fin_cases i <;> simp [point,dir]
    ring
  rw [h,hf.shift,hf.form.homogeneous]

theorem pencil_ext (hf : Pencil (point s) r f) (hg : Pencil (point s) r g)
    (he : ∀ t, f (dir s t) = g (dir s t)) (Y : V) : f Y = g Y := by
  let y := Y 2 - Y 0 * (s*s)
  let x := Y 1 - Y 0 * s
  have hy : Y = ![0,x,y] + Y 0 • point s := by
    funext i
    fin_cases i <;> simp [x,y,point]
  rw [hy,hf.shift,hg.shift]
  let Z : ℝ → V := fun u => ![0,u,y]
  have hZ : ∀ i, Poly 1 (fun u => Z u i) := by
    intro i
    fin_cases i
    · exact Poly.const _ 0
    · exact Poly.id
    · exact Poly.const _ _
  apply sub_eq_zero.mp
  apply ((hf.form.poly hZ).sub (hg.form.poly hZ)).cancel Poly.id ⟨1,one_ne_zero⟩ _ x
  intro u
  by_cases hu : u=0
  · exact mul_eq_zero_of_right _ hu
  have heq : Z u = u • dir s (y/u-s) := by
    funext i
    fin_cases i <;> simp [Z,dir]
    rw [mul_div_cancel₀ _ hu]
  change (f (Z u) - g (Z u)) * u = 0
  rw [heq,hf.form.homogeneous,hg.form.homogeneous,he,sub_self,zero_mul]

structure Template (S : Finset ℝ) (r : ℕ) (T : ℝ → V → ℝ) : Prop where
  row : ∀ s ∈ S, Pencil (point s) r (T s)
  swap : ∀ s ∈ S, ∀ t ∈ S, T s (point t) = -(-1:ℝ)^r * T t (point s)

variable {S : Finset ℝ} {T : ℝ → V → ℝ}

theorem Template.skew (h : Template S r T) {s t : ℝ} (hs : s∈S) (ht : t∈S)
    (hne : s≠t) : T s (dir s t) = -T t (dir t s) := by
  have he := h.swap s hs t ht
  rw [pencil_eval (h.row s hs),pencil_eval (h.row t ht),
    show s-t=(-1:ℝ)*(t-s) by ring,mul_pow] at he
  apply mul_left_cancel₀ (pow_ne_zero r (sub_ne_zero.mpr hne.symm))
  rw [he]
  have hh : (-1:ℝ)^r * (-1:ℝ)^r = 1 := by rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  calc
    _ = -((-1:ℝ)^r * (-1:ℝ)^r) * ((t-s)^r * T t (dir t s)) := by ring
    _ = _ := by rw [hh]; ring

end Param
end Directions.Anti

