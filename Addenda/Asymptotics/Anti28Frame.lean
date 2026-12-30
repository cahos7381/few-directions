module

public import Addenda.Asymptotics.Anti28Good

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


/-- A point which occurs in the support of some opposite assignment.
The assignment may depend on the point. -/
def Active {ι : Type*} (p : ι → V) (r : ℕ) (i : ι) : Prop :=
  ∃ T, Rows p r T ∧ ∃ Y, T i Y ≠ 0

namespace Frame

def e₀ : V := ![1,0,0]
def e₁ : V := ![0,1,0]
def e₂ : V := ![0,0,1]

def basis (a b c : V) : V →ₗ[ℝ] V where
  toFun X := X 0 • a + X 1 • b + X 2 • c
  map_add' X Y := by
    funext i
    simp
    ring
  map_smul' d X := by
    funext i
    simp
    ring

theorem apply (a b c X : V) :
    basis a b c X = X 0 • a + X 1 • b + X 2 • c := rfl

theorem expand (X : V) : X = X 0 • e₀ + X 1 • e₁ + X 2 • e₂ := by
  funext i
  fin_cases i <;> simp [e₀,e₁,e₂]

theorem lin (L : V →ₗ[ℝ] ℝ) : Form 1 L := by
  have he : (fun X => L X) =
      (fun X : V => L e₀ * X 0 + L e₁ * X 1 + L e₂ * X 2) := by
    funext X
    conv_lhs => rw [expand X]
    simp [mul_comm]
  rw [← show (fun X => L X) = L from rfl,he]
  exact (((Form.coord 0).smul _).add ((Form.coord 1).smul _)).add ((Form.coord 2).smul _)

theorem comp {f : V → ℝ} {r : ℕ} (hf : Form r f) (L : V →ₗ[ℝ] V) :
    Form r (fun X => f (L X)) :=
  hf.comp fun i => lin ((LinearMap.proj i).comp L)

set_option maxHeartbeats 900000 in
theorem tri_basis (a b c X Y Z : V) : tri (basis a b c X) (basis a b c Y) (basis a b c Z) =
    tri a b c * tri X Y Z := by
  simp only [apply,tri,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem tri_linear (L : V →ₗ[ℝ] V) (X Y Z : V) :
    tri (L X) (L Y) (L Z) = tri (L e₀) (L e₁) (L e₂) * tri X Y Z := by
  have he (x : V) : L x = basis (L e₀) (L e₁) (L e₂) x := by
    conv_lhs => rw [expand x]
    rw [apply,map_add,map_add,map_smul,map_smul,map_smul]
  rw [he X,he Y,he Z,tri_basis]

theorem tri_scale (X Y Z : V) (a b c : ℝ) :
    tri (a • X) (b • Y) (c • Z) = a*b*c*tri X Y Z := by
  simp only [tri,Pi.smul_apply,smul_eq_mul]
  ring

theorem onto {a b c : V} (h : tri a b c ≠ 0) : Function.Surjective (basis a b c) := by
  intro y
  refine ⟨(tri a b c)⁻¹ • ![tri y b c,tri a y c,tri a b y],?_⟩
  rw [map_smul,apply]
  change (tri a b c)⁻¹ • (tri y b c • a + tri a y c • b + tri a b y • c) = _
  rw [← cramer,inv_smul_smul₀ h]

def ref {a b c : V} (h : tri a b c ≠ 0) : V ≃ₗ[ℝ] V :=
  LinearEquiv.ofBijective (basis a b c)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr (onto h),onto h⟩

theorem ref_apply {a b c : V} (h : tri a b c ≠ 0) (X : V) :
    ref h X = X 0 • a + X 1 • b + X 2 • c := rfl

variable {ι : Type*} {p q : ι → V} {r : ℕ}

/-- A projective change of coordinates with individualized normalization. -/
structure Chart (p q : ι → V) where
  linear : V ≃ₗ[ℝ] V
  scale : ι → ℝ
  nz : ∀ i, scale i ≠ 0
  act : ∀ i, linear (q i) = scale i • p i

def Chart.symm (h : Chart p q) : Chart q p where
  linear := h.linear.symm
  scale i := (h.scale i)⁻¹
  nz i := inv_ne_zero (h.nz _)
  act i := by
    apply h.linear.injective
    rw [h.linear.apply_symm_apply,map_smul,h.act,inv_smul_smul₀ (h.nz _)]

theorem Chart.general (h : Chart p q) (hg : NoThree p) : NoThree q := by
  intro i j k hij hik hjk hn
  have he := tri_linear h.linear.toLinearMap (q i) (q j) (q k)
  rw [hn,mul_zero] at he
  change tri (h.linear (q i)) (h.linear (q j)) (h.linear (q k)) = 0 at he
  rw [h.act,h.act,h.act,tri_scale] at he
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (h.nz i) (h.nz j)) (h.nz k))
    (hg i j k hij hik hjk) he

theorem Chart.active (h : Chart p q) {i : ι} (hh : Active p r i) :
    Active q r i := by
  obtain ⟨T,ht,Y,hY⟩ := hh
  let U := fun j (X : V) => (h.scale j)^r * T j (h.linear X)
  refine ⟨U,⟨?_,?_,?_⟩,h.linear.symm Y,?_⟩
  · exact fun j => (comp (ht.form j) h.linear.toLinearMap).smul _
  · intro j X t
    simp only [U,map_add,map_smul,h.act,smul_smul,ht.shift]
  · intro j k
    simp only [U,h.act,(ht.form _).homogeneous]
    rw [ht.swap j k]
    ring
  simp only [U,h.linear.apply_symm_apply]
  exact mul_ne_zero (pow_ne_zero _ (h.nz i)) hY

theorem Chart.rows (h : Chart p q) (hh : HasRows p r) : HasRows q r := by
  obtain ⟨T,ht,i,hY⟩ := hh
  obtain ⟨U,hu,hU⟩ := h.active (i:=i) ⟨T,ht,hY⟩
  exact ⟨U,hu,i,hU⟩

theorem Chart.rows_iff (h : Chart p q) : HasRows p r ↔ HasRows q r :=
  ⟨h.rows,h.symm.rows⟩

end Frame
end Directions.Anti

