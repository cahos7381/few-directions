module

public import Addenda.Asymptotics.Anti28Form

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


variable {ι : Type*} {p : ι → V} {r : ℕ} {T : ι → V → ℝ}

/-- The homogeneous coordinates of the points can be rescaled individually
provided that the corresponding forms are scaled by the r-th powers. -/
structure Rows (p : ι → V) (r : ℕ) (T : ι → V → ℝ) : Prop where
  form : ∀ i, Form r (T i)
  shift : ∀ i Y (a : ℝ), T i (Y + a • p i) = T i Y
  swap : ∀ i j, T i (p j) = -(-1:ℝ)^r * T j (p i)

def HasRows (p : ι → V) (r : ℕ) : Prop :=
  ∃ T, Rows p r T ∧ ∃ i Y, T i Y ≠ 0

def HasCurve (p : ι → V) (r : ℕ) : Prop :=
  ∃ f, Form r f ∧ (∀ i, f (p i) = 0) ∧ ∃ x, f x ≠ 0

theorem sign_sq (r : ℕ) : -(-1:ℝ)^r * -(-1:ℝ)^r = 1 := by
  rw [neg_mul_neg,← mul_pow,neg_mul_neg,one_mul,one_pow]

variable [Fintype ι] {L : ι → V → ℝ}

def pair (T L : ι → V → ℝ) (X Y : V) : ℝ := ∑ i, T i X * L i Y

def delta (T L : ι → V → ℝ) (X Y : V) : ℝ := ∑ i, T i X * fderiv ℝ (L i) Y X

theorem pair.first (hT : ∀ i, Form r (T i)) (Y : V) :
    Form r (fun X => pair T L X Y) := by
  exact Form.sum (f:=fun i X => T i X * L i Y)
    fun i _ => by simpa [mul_comm] using (hT i).smul (L i Y)

theorem pair.second (hL : ∀ i, Form r (L i)) (X : V) :
    Form r (pair T L X) :=
  Form.sum (f:=fun i Y => T i X * L i Y) fun i _ => (hL i).smul (T i X)

theorem delta.first (hT : ∀ i, Form r (T i)) (Y : V) :
    Form (r+1) (fun X => delta T L X Y) :=
  Form.sum (f:=fun i X => T i X * fderiv ℝ (L i) Y X)
    fun i _ => (hT i).step _

theorem pair.along (hL : ∀ i, Form r (L i)) (X Y : V) (t : ℝ) :
    HasDerivAt (fun a : ℝ => pair T L X (Y+a • X)) (delta T L X (Y+t • X)) t :=
  HasDerivAt.fun_sum (A:=fun i a => T i X * L i (Y+a • X))
    (A':=fun i => T i X * fderiv ℝ (L i) (Y+t • X) X)
    fun i _ => ((hL i).along X Y t).const_mul _

theorem pair.shift (h : Determines p (r+1)) (hT : ∀ i, Form r (T i))
    (hL : ∀ i, Form r (L i))
    (h0 : ∀ i Y (a : ℝ), pair T L (p i) (Y+a • p i) = pair T L (p i) Y)
    (X Y : V) (a : ℝ) : pair T L X (Y+a • X) = pair T L X Y := by
  have hd (Y : V) (i : ι) : delta T L (p i) Y = 0 := by
    have hv := pair.along (T:=T) hL (p i) Y 0
    simp only [zero_smul,add_zero,h0] at hv
    exact hv.unique (hasDerivAt_const _ _)
  have hz (Y : V) := h _ (delta.first (L:=L) hT Y) (hd Y) X
  have hv (t : ℝ) := pair.along (T:=T) hL X Y t
  have hf : Differentiable ℝ (fun t : ℝ => pair T L X (Y+t • X)) :=
    fun t => (hv t).differentiableAt
  simpa using is_const_of_deriv_eq_zero hf (fun t => (hv t).deriv.trans (hz _)) a 0

theorem pair.shear (hL : ∀ i, Form r (L i))
    (hs : ∀ X Y, pair T L X Y = -(-1:ℝ)^r * pair T L Y X)
    (ht : ∀ X Y (a : ℝ), pair T L X (Y+a • X) = pair T L X Y)
    (X Y : V) : pair T L X Y = 0 := by
  have ht' (X Y : V) (a : ℝ) : pair T L (X+a • Y) Y = pair T L X Y := by
    rw [hs (X+a • Y),ht,← hs]
  have h₁ := (ht' X Y 1).symm
  have h₂ := (ht (X+Y) Y (-1)).symm
  have h₃ := (ht' (X+Y) (-X) 1).symm
  have he : pair T L X Y = pair T L Y (-X) := by
    have h' : Y+(-1:ℝ) • (X+Y) = -X := by simp
    have h'' : X+Y+(1:ℝ) • (-X) = Y := by simp
    rw [h'] at h₂
    rw [h''] at h₃
    rw [one_smul] at h₁
    exact h₁.trans (h₂.trans h₃)
  have hμ : pair T L Y (-X) = (-1:ℝ)^r * pair T L Y X := by
    simpa using (pair.second (T:=T) hL Y).homogeneous (-1) X
  have hh : pair T L X Y = -pair T L X Y := by
    calc
      _ = (-1:ℝ)^r * pair T L Y X := he.trans hμ
      _ = -(-(-1:ℝ)^r * pair T L Y X) := by rw [neg_mul,neg_neg]
      _ = _ := by rw [← hs]
  have hzero : (2:ℝ)*pair T L X Y = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp hh
  exact (mul_eq_zero.mp hzero).resolve_left two_ne_zero

theorem Rows.vanish (rows : Rows p r T) (h : Determines p (r+1)) (i : ι) (X : V) :
    T i X = 0 := by
  obtain ⟨L,hL,hf⟩ := h.down.formula
  have hr (j : ι) (Y : V) : pair T L (p j) Y = -(-1:ℝ)^r * T j Y := by
    unfold pair
    simp_rw [rows.swap _ j,mul_assoc]
    rw [← mul_sum,hf _ (rows.form _)]
  have hc (j : ι) (Y : V) : pair T L Y (p j) = T j Y := by
    refine h.down.ext (pair.first rows.form _) (rows.form _) ?_ Y
    intro k
    rw [hr,rows.swap k j,← mul_assoc,sign_sq,one_mul]
  have hs (Y Z : V) : pair T L Y Z = -(-1:ℝ)^r * pair T L Z Y := by
    refine h.down.ext (pair.first rows.form _) ((pair.second hL _).smul _) ?_ Y
    intro k
    exact (hr k Z).trans (congrArg (-(-1:ℝ)^r * ·) (hc k Z).symm)
  have ht (j : ι) (Y : V) (a : ℝ) :
      pair T L (p j) (Y+a • p j) = pair T L (p j) Y := by
    rw [hr,hr,rows.shift]
  rw [← hc i X]
  exact pair.shear hL hs (pair.shift h rows.form hL ht) _ _

/-- A nonzero assignment of opposite pencil values of degree r forces all
points onto a homogeneous plane curve of degree r+1. -/
theorem HasRows.curve (h : HasRows p r) : HasCurve p (r+1) := by
  obtain ⟨T,ht,i,X,hx⟩ := h
  by_contra hn
  apply hx
  apply ht.vanish
  intro f hf hp Y
  by_contra hy
  exact hn ⟨f,hf,hp,Y,hy⟩

end Directions.Anti

