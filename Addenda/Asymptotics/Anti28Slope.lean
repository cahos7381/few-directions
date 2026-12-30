module

public import Addenda.Asymptotics.Anti28Criterion
public import Directions.Conic.JetPair

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


open Polynomial Wiring

/-- The projective vector representing a finite affine point. -/
def vertex (z : ℂ) : V := ![1,z.re,z.im]

def vertices (P : Finset ℂ) : ↥P → V := fun i => vertex i

variable {P : Finset ℂ} {z w : ℂ} {r : ℕ} {F : V → ℝ} {W : Polynomial ℝ}

theorem no_three (hp : General P) : NoThree (vertices P) := by
  intro i j k hij hik hjk hn
  have hij' : i.val ≠ j.val := fun he => hij (Subtype.ext he)
  have hik' : i.val ≠ k.val := fun he => hik (Subtype.ext he)
  have hjk' : j.val ≠ k.val := fun he => hjk (Subtype.ext he)
  apply hp _ i.property _ j.property _ k.property hij' hik' hjk'
  rw [collinear_iff_code hij' hik',code_eq_iff_det
    (sub_ne_zero.mpr hij'.symm) (sub_ne_zero.mpr hik'.symm)]
  simp [vertices,vertex,tri,det] at hn ⊢
  linarith

/-- Real polynomials of degree at most r, with opposite values at the
slope of each pair. At least one polynomial on the point set is nonzero. -/
def Opposite (P : Finset ℂ) (r : ℕ) : Prop :=
  ∃ W : ℂ → Polynomial ℝ, (∀ z∈P, (W z).natDegree ≤ r) ∧
    (∃ z∈P, W z ≠ 0) ∧ ∀ z∈P, ∀ w∈P, z≠w →
      (W z).eval (slope z w) = -(W w).eval (slope z w)

def dx (z : ℂ) (Y : V) := Y 1 - z.re * Y 0
def dy (z : ℂ) (Y : V) := Y 2 - z.im * Y 0

def binary (r : ℕ) (z : ℂ) (W : Polynomial ℝ) (Y : V) :=
  ∑ j ∈ range (r+1), W.coeff j * (dx z Y ^ (r-j) * dy z Y ^ j)

theorem binary.pencil (r : ℕ) (z : ℂ) (W : Polynomial ℝ) :
    Pencil (vertex z) r (binary r z W) := by
  constructor
  · apply Form.sum (f:=fun j Y => W.coeff j * (dx z Y ^ (r-j) * dy z Y ^ j))
    intro j hj
    have hx : Form 1 (dx z) := (Form.coord 1).sub ((Form.coord 0).smul _)
    have hy : Form 1 (dy z) := (Form.coord 2).sub ((Form.coord 0).smul _)
    have h := ((hx.pow (r-j)).mul (hy.pow j)).smul (W.coeff j)
    rwa [Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hj))] at h
  intro Y a
  have hx : dx z (Y+a • vertex z) = dx z Y := by simp [dx,vertex]; ring
  have hy : dy z (Y+a • vertex z) = dy z Y := by simp [dy,vertex]; ring
  simp only [binary,hx,hy]

theorem binary.eval (hW : W.natDegree ≤ r) (z : ℂ) (t : ℝ) :
    binary r z W (Param.dir 0 t) = W.eval t := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hW)]
  simp [binary,dx,dy,Param.dir]

theorem Pencil.vertex_eval (hf : Pencil (vertex z) r F) (hne : z.re ≠ w.re) :
    F (vertex w) = (w.re-z.re)^r * F (Param.dir 0 (slope z w)) := by
  have he : vertex w = (w.re-z.re) • Param.dir 0 (slope z w) + (1:ℝ) • vertex z := by
    funext i
    fin_cases i <;> simp [vertex,Param.dir]
    linarith [Jet.gap_eq hne]
  rw [he,hf.shift,hf.form.homogeneous]

theorem Pencil.vertex_zero (hf : Pencil (vertex z) r F)
    (he : ∀ t, F (Param.dir 0 t)=0) (Y : V) : F Y = 0 := by
  let x := Y 1 - Y 0 * z.re
  let y := Y 2 - Y 0 * z.im
  have hy : Y = ![0,x,y] + Y 0 • vertex z := by
    funext i
    fin_cases i <;> simp [x,y,vertex]
  rw [hy,hf.shift]
  let Z : ℝ → V := fun u => ![0,u,y]
  have hZ : ∀ i, Poly 1 (fun u => Z u i) := by
    intro i
    fin_cases i
    · exact Poly.const _ 0
    · exact Poly.id
    · exact Poly.const _ _
  apply (hf.form.poly hZ).cancel Poly.id ⟨1,one_ne_zero⟩ _ x
  intro u
  by_cases hu : u=0
  · exact mul_eq_zero_of_right _ hu
  have heq : Z u = u • Param.dir 0 (y/u) := by
    funext i
    fin_cases i <;> simp [Z,Param.dir]
    rw [mul_div_cancel₀ _ hu]
  change F (Z u) * u = 0
  rw [heq,hf.form.homogeneous,he,mul_zero,zero_mul]

theorem pair_swap {G : V → ℝ} (hf : Pencil (vertex z) r F)
    (hg : Pencil (vertex w) r G) (hne : z.re ≠ w.re) :
    F (vertex w) = -(-1:ℝ)^r * G (vertex z) ↔
      F (Param.dir 0 (slope z w)) = -G (Param.dir 0 (slope z w)) := by
  rw [hf.vertex_eval hne,hg.vertex_eval hne.symm,slope_symm w z,
    show z.re-w.re = (-1:ℝ)*(w.re-z.re) by ring,mul_pow]
  have hs : (-1:ℝ)^r * (-1:ℝ)^r = 1 := by rw [←mul_pow,neg_mul_neg,one_mul,one_pow]
  rw [show -(-1:ℝ)^r * ((-1:ℝ)^r * (w.re-z.re)^r * G (Param.dir 0 (slope z w))) =
    (w.re-z.re)^r * -G (Param.dir 0 (slope z w)) by
      linear_combination -((w.re-z.re)^r * G (Param.dir 0 (slope z w))) * hs]
  exact mul_right_inj' (pow_ne_zero _ (sub_ne_zero.mpr hne.symm))

theorem active_of_opposite (hp : Regular P) (hr : 1≤r)
    {W : ℂ → Polynomial ℝ} (hW : ∀ z∈P, (W z).natDegree ≤ r)
    (hs : ∀ z∈P, ∀ w∈P, z≠w → (W z).eval (slope z w) = -(W w).eval (slope z w))
    (hw : w∈P) (hn : W w ≠ 0) : Active (vertices P) r ⟨w,hw⟩ := by
  let T : ↥P → V → ℝ := fun i => binary r i (W i)
  have ht (i : ↥P) : Pencil (vertex i) r (T i) := binary.pencil ..
  refine ⟨T,⟨fun i => (ht i).form,fun i => (ht i).shift,?_⟩,?_⟩
  · intro i j
    by_cases he : i=j
    · subst j
      have hz : T i (vertices P i) = 0 := by
        change T i (vertex i) = 0
        have hs := (ht i).shift 0 1
        rw [one_smul,zero_add] at hs
        rw [hs,← zero_smul ℝ (vertex i),(ht i).form.homogeneous,zero_pow (by omega : r ≠ 0),zero_mul]
      rw [hz,mul_zero]
    have hne : i.val ≠ j.val := fun hh => he (Subtype.ext hh)
    apply (pair_swap (ht i) (ht j) (hp.re_ne i.property j.property hne)).mpr
    simpa only [T,binary.eval (hW _ i.property),binary.eval (hW _ j.property)]
      using hs _ i.property _ j.property hne
  by_contra! hzero
  apply hn
  apply Polynomial.funext
  intro t
  rw [eval_zero,←binary.eval (hW _ hw) w t]
  exact hzero _

theorem Opposite.rows (h : Opposite P r) (hp : Regular P) (hr : 1≤r) :
    HasRows (vertices P) r := by
  obtain ⟨W,hW,⟨w,hw,hn⟩,hs⟩ := h
  obtain ⟨T,ht,hy⟩ := active_of_opposite hp hr hW hs hw hn
  exact ⟨T,ht,⟨w,hw⟩,hy⟩

theorem HasRows.opposite (h : HasRows (vertices P) r) (hp : Regular P) :
    Opposite P r := by
  obtain ⟨T,ht,i,Y,hY⟩ := h
  have ht' (j : ↥P) : Pencil (vertex j) r (T j) := ⟨ht.form j,ht.shift j⟩
  choose W hW he using fun j => Param.dir_poly (ht.form j) 0
  let A := fun z : ℂ => if hz : z∈P then W ⟨z,hz⟩ else 0
  have hA (j : ↥P) : A j = W j := by simp [A,j.property]
  refine ⟨A,fun z hz => (hA ⟨z,hz⟩).symm ▸ hW ⟨z,hz⟩,⟨_,i.property,?_⟩,?_⟩
  · rw [hA]
    intro hz
    exact hY ((ht' i).vertex_zero (fun t => by simpa [hz] using (he i t).symm) Y)
  intro z hz w hw hne
  rw [show A z=W ⟨z,hz⟩ from hA ⟨z,hz⟩,show A w=W ⟨w,hw⟩ from hA ⟨w,hw⟩,he,he]
  exact (pair_swap (ht' ⟨z,hz⟩) (ht' ⟨w,hw⟩) (hp.re_ne hz hw hne)).mp (ht.swap _ _)

theorem opposite_iff_rows (hp : Regular P) (hr : 1≤r) :
    Opposite P r ↔ HasRows (vertices P) r :=
  ⟨fun h => h.rows hp hr,fun h => h.opposite hp⟩

end Directions.Anti
