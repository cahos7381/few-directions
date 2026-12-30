module

public import Addenda.Asymptotics.Anti28Select

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


variable {ι : Type*} [Fintype ι] {r : ℕ} {p : ι → V}
variable {T L : ι → V → ℝ}

/-- Reconstruction on the sample points only. No injectivity of evaluation
is required. -/
theorem weak_interpolation (p : ι → V) (r : ℕ) :
    ∃ L : ι → V → ℝ, (∀ i, Form r (L i)) ∧
      ∀ f, Form r f → ∀ j, ∑ i, f (p i) * L i (p j) = f (p j) := by
  let E := evalMap p r
  obtain ⟨b,hb⟩ := LinearMap.exists_rightInverse_of_surjective E.rangeRestrict
    E.range_rangeRestrict
  obtain ⟨a,ha⟩ := b.exists_extend
  refine ⟨fun i => (a (Pi.single i 1)).val,fun i => (a _).property,?_⟩
  intro f hf j
  have hv : E (a (E ⟨f,hf⟩)) = E ⟨f,hf⟩ := by
    let g := E.rangeRestrict ⟨f,hf⟩
    have h₁ : a (E ⟨f,hf⟩) = b g := LinearMap.congr_fun ha g
    have h₂ : E.rangeRestrict (b g) = g := LinearMap.congr_fun hb g
    rw [h₁]
    exact congrArg Subtype.val h₂
  have hev : E ⟨f,hf⟩ = ∑ i, f (p i) • Pi.single i (1:ℝ) := by
    rw [← univ_sum_single (E ⟨f,hf⟩)]
    apply sum_congr rfl
    intro i _
    funext j
    simp [Pi.single_apply,E,evalMap]
  have h' : (a (E ⟨f,hf⟩)).val (p j) = f (p j) := congrFun hv j
  rw [hev,map_sum] at h'
  simpa only [map_smul,Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul] using h'

structure Table (p : ι → V) (r : ℕ) (T L : ι → V → ℝ) : Prop where
  rows : Rows p r T
  forms : ∀ i, Form r (L i)
  agree : ∀ i j, pair L T (p i) (p j) = T i (p j)

theorem Rows.table (h : Rows p r T) : ∃ L, Table p r T L := by
  obtain ⟨L,hL,he⟩ := weak_interpolation p r
  refine ⟨L,h,hL,?_⟩
  intro i j
  calc
    _ = ∑ k, -(-1:ℝ)^r * (T j (p k) * L k (p i)) := by
      unfold pair
      apply sum_congr rfl
      intro k _
      rw [h.swap k j]
      ring
    _ = _ := by rw [← mul_sum,he _ (h.form _),← h.swap]

open MvPolynomial

variable {A : Ring3} {d n : ℕ} {S : Finset ι}

theorem Table.row_mod (h : Table p r T L) (hd : Plane.Dense p S A d n)
    (hr : r ≤ n) (i : ι) :
    ∃ D : Ring3, ∀ Y, pair L T (p i) Y - T i Y = eval Y A * eval Y D :=
  hd.divide ((pair.second h.rows.form (p i)).sub (h.rows.form i)) hr
    (fun j _ => sub_eq_zero.mpr (h.agree i j))

theorem Table.column_mod (h : Table p r T L) (hd : Plane.Dense p S A d n)
    (hr : r ≤ n) (i : ι) :
    ∃ D : Ring3, ∀ X, pair L T X (p i) - -(-1:ℝ)^r * T i X = eval X A * eval X D :=
  hd.divide ((pair.first h.forms (p i)).sub ((h.rows.form i).smul _)) hr
    (fun j _ => sub_eq_zero.mpr ((h.agree j i).trans (h.rows.swap j i)))

end Directions.Anti

