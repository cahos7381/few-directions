module

public import Addenda.Asymptotics.Anti28Lift

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


open Polynomial

/-- A polynomial in an extra variable, jointly homogeneous in the three
base coordinates and in the extra variable. -/
structure Fiber (d : ℕ) (P : V → Polynomial ℝ) : Prop where
  deg : ∀ y, (P y).natDegree ≤ d
  coeff : ∀ j, Form (d-j) (fun y => (P y).coeff j)

namespace Fiber

variable {d r m : ℕ} {P Q : V → Polynomial ℝ}

theorem zero (r : ℕ) : Fiber r (fun _ => 0) := by
  constructor
  · simp
  intro j
  simpa using Form.zero (r-j)

theorem const {f : V → ℝ} (hf : Form r f) : Fiber r (fun y => C (f y)) := by
  constructor
  · simp
  intro j
  by_cases hj : j=0
  · simpa [hj] using hf
  simpa [coeff_C,hj] using Form.zero (r-j)

theorem pow (r : ℕ) : Fiber r (fun _ => X^r) := by
  constructor
  · simp
  intro j
  by_cases hj : j=r
  · simpa [hj,coeff_X_pow] using Form.constant 1
  simpa [coeff_X_pow,hj] using Form.zero (r-j)

theorem add (h : Fiber d P) (k : Fiber d Q) : Fiber d (fun y => P y + Q y) := by
  constructor
  · exact fun y => (natDegree_add_le ..).trans (max_le (h.deg y) (k.deg y))
  intro j
  simpa only [coeff_add] using (h.coeff j).add (k.coeff j)

theorem sub (h : Fiber d P) (k : Fiber d Q) : Fiber d (fun y => P y - Q y) := by
  constructor
  · exact fun y => (natDegree_sub_le ..).trans (max_le (h.deg y) (k.deg y))
  intro j
  simpa only [coeff_sub] using (h.coeff j).sub (k.coeff j)

theorem mul (h : Fiber d P) (k : Fiber r Q) : Fiber (d+r) (fun y => P y * Q y) := by
  constructor
  · exact fun y => natDegree_mul_le.trans (Nat.add_le_add (h.deg y) (k.deg y))
  intro j
  simp only [coeff_mul]
  refine Form.sum (f:=fun i : ℕ × ℕ => fun y => (P y).coeff i.1 * (Q y).coeff i.2) ?_
  rintro ⟨a,b⟩ hab
  have he : a+b=j := mem_antidiagonal.mp hab
  by_cases ha : a ≤ d
  · by_cases hb : b ≤ r
    · rw [show d+r-j=(d-a)+(r-b) by omega]
      exact (h.coeff a).mul (k.coeff b)
    have hz (y : V) : (Q y).coeff b = 0 :=
      natDegree_le_iff_coeff_eq_zero.mp (k.deg y) b (by omega)
    simpa [hz] using Form.zero (d+r-j)
  have hz (y : V) : (P y).coeff a = 0 :=
    natDegree_le_iff_coeff_eq_zero.mp (h.deg y) a (by omega)
  simpa [hz] using Form.zero (d+r-j)

theorem high {A B : Polynomial ℝ} (ha : A.natDegree ≤ d) (hb : B.natDegree ≤ r) :
    (A*B).coeff (d+r) = A.coeff d * B.coeff r := by
  rw [coeff_mul,sum_eq_single_of_mem (d,r) (mem_antidiagonal.mpr rfl)]
  rintro ⟨i,j⟩ hij hn
  have he : i+j=d+r := mem_antidiagonal.mp hij
  by_cases hi : d < i
  · exact mul_eq_zero_of_left (natDegree_le_iff_coeff_eq_zero.mp ha i hi) _
  have hj : r < j := by
    simp only [ne_eq,Prod.mk.injEq] at hn
    omega
  exact mul_eq_zero_of_right _ (natDegree_le_iff_coeff_eq_zero.mp hb j hj)

theorem sum {ι : Type*} {S : Finset ι} {f : ι → V → Polynomial ℝ}
    (h : ∀ i∈S, Fiber d (f i)) : Fiber d (fun x => ∑ i∈S, f i x) := by
  induction S using Finset.induction_on with
  | empty => simpa using zero d
  | @insert i S hi ih =>
    have ha := ih (fun j hj => h j (mem_insert_of_mem hj))
    simpa only [sum_insert hi] using (h i (mem_insert_self ..)).add ha

/-- Restrict a form to every affine line parallel to e. -/
theorem line {f : V → ℝ} (hf : Form d f) (e : V) :
    ∃ P : V → Polynomial ℝ, Fiber d P ∧
      (∀ y t, (P y).eval t = f (y+t • e)) ∧ (∀ y, (P y).coeff d = f e) := by
  induction hf with
  | zero r => exact ⟨_,zero r,by simp⟩
  | constant c => exact ⟨_,const (Form.constant c),by simp⟩
  | add ha hb iha ihb =>
    obtain ⟨A,hA,he,hd⟩ := iha
    obtain ⟨B,hB,he',hd'⟩ := ihb
    exact ⟨_,hA.add hB,by simp [he,he',hd,hd']⟩
  | smul c ha ih =>
    obtain ⟨A,hA,he,hd⟩ := ih
    have hc := (const (Form.constant c)).mul hA
    rw [zero_add] at hc
    exact ⟨_,hc,by simp [he,hd]⟩
  | step ha L ih =>
    obtain ⟨A,hA,he,hd⟩ := ih
    let B := fun y => C (L y) + C (L e) * X
    have hB : Fiber 1 B := by
      have hb := (const (Form.constant (L e))).mul (pow 1)
      simpa only [B,pow_one] using (const (Form.lin L)).add hb
    refine ⟨_,hA.mul hB,?_,?_⟩
    · intro y t
      simp only [B,eval_mul,eval_add,eval_C,eval_X,he,map_add,map_smul,smul_eq_mul]
      rw [mul_comm (L e)]
    intro y
    rw [high (hA.deg y) (hB.deg y),hd]
    simp [B]

theorem table {ι : Type*} [Fintype ι] {T L : ι → V → ℝ}
    (hL : ∀ i, Form r (L i)) (hT : ∀ i, Form r (T i)) (e : V) :
    ∃ P : V → Polynomial ℝ, Fiber (r+r) P ∧
      ∀ y t, (P y).eval t = pair L T y (y+t • e) := by
  choose Q hQ he _ using fun i => line (hT i) e
  have h := sum (S:=univ) (f:=fun i y => C (L i y) * Q i y)
    (fun i _ => (const (hL i)).mul (hQ i))
  refine ⟨_,h,?_⟩
  intro y t
  simp [pair,eval_finsetSum,he]

end Fiber
end Directions.Anti

