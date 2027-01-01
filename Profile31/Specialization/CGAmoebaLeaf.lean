/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Specialization.CGAmoebaForm
public import Profile31.Specialization.CGAmoebaInverse

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Logarithmic coordinates on the local hypersurface and its coordinate axes. -/

namespace ComplexGap

namespace Amoeba

open scoped Topology

open MvPolynomial Complex Metric

variable {d : ℕ} {q : Fin d → ℂ} {u : ℂ} {P : Form d}

def sheet (q : Fin d → ℂ) (u : ℂ) (P : Form d) (x : (Fin d → ℂ) × ℂ) :=
  aeval (twist (pt q u) (pt x.1 x.2)) P

theorem sheet_sum (q : Fin d → ℂ) (u : ℂ) (P : Form d) (x : (Fin d → ℂ) × ℂ) :
    sheet q u P x = ∑ m∈P.support,term P (pt q u) m *
      exp ((m none:ℂ)*x.2 + ∑ i, (m (some i):ℂ)*x.1 i) := by
  simp only [sheet,eval_twist,weight,Fintype.sum_option,pt_none,pt_some]

theorem sheet_zero (h : Principal q u P) : sheet q u P 0=0 := by
  have he : twist (pt q u) (pt (0 : Fin d → ℂ) 0) = pt q u := by
    funext i
    cases i <;> simp [twist]
  change aeval (twist (pt q u) (pt (0 : Fin d → ℂ) 0)) P=0
  rw [he]
  exact h.root

theorem sheet_smooth (q : Fin d → ℂ) (u : ℂ) (P : Form d) :
    ContDiffAt ℂ 1 (sheet q u P) 0 := by
  have he := funext (sheet_sum q u P)
  rw [he]
  fun_prop

theorem sheet_transverse (q : Fin d → ℂ) (u : ℂ) (P : Form d) :
    HasDerivAt (fun t => sheet q u P (0,t))
      (u * aeval (pt q u) (pderiv none P)) 0 := by
  have h := exp_deriv P.support (fun m : Index d => (m none:ℂ)) (term P (pt q u)) 0
  have he := eval_tangent P (pt q u)
  rw [pt_none] at he
  rw [he]
  simpa only [sheet_sum,Pi.zero_apply,mul_zero,exp_zero,mul_one,sum_const_zero,add_zero] using h

structure Leaf (q : Fin d → ℂ) (u : ℂ) (P : Form d) where
  g : (Fin d → ℂ) → ℂ
  r : ℝ
  pos : 0<r
  zero : g 0=0
  diff : ∀ x∈ball 0 r,DifferentiableAt ℂ g x
  eqn : ∀ x∈ball 0 r,sheet q u P (x,g x)=0

theorem leaf (h : Principal q u P) (hu : u≠0) : Nonempty (Leaf q u P) := by
  obtain ⟨g,hg,hg'⟩ := graph (sheet_smooth q u P) (sheet_zero h) (mul_ne_zero hu h.simple)
    (sheet_transverse q u P)
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff_ball.mp hg'
  exact ⟨⟨g,r,hr,hg,fun x hx => (hb x hx).1,fun x hx => (hb x hx).2⟩⟩

def axis (i : Fin d) (z : ℂ) : Fin d → ℂ := fun j => if i=j then z else 0

theorem axis_ball {r : ℝ} (i : Fin d) {z : ℂ} (hz : z∈ball 0 r) :
    axis i z∈ball 0 r := by
  rw [mem_ball,dist_zero_right] at hz ⊢
  apply lt_of_le_of_lt _ hz
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg z)]
  intro j
  unfold axis
  split <;> simp

namespace Leaf

variable (L : Leaf q u P)

def Rigid : Prop := ∀ x∈ball 0 L.r, ∀ y∈ball 0 L.r,
  (∀ i, (x i).re=(y i).re) → (L.g x).re=(L.g y).re

theorem linear (h : L.Rigid) (i : Fin d) :
    ∃ c : ℂ, ∀ z∈ball (0:ℂ) L.r, L.g (axis i z)=c*z := by
  let f := L.g ∘ axis i
  have hd : DifferentiableOn ℂ f (ball (0:ℂ) L.r) := by
    intro z hz
    have he : DifferentiableAt ℂ (axis i) z := by
      rw [differentiableAt_pi]
      intro j
      unfold axis
      by_cases h : i=j <;> simp [h]
    exact ((L.diff _ (axis_ball i hz)).comp z he).differentiableWithinAt
  have h₀ : f 0=0 := by
    have h : axis i 0=0 := funext (fun j => by simp [axis])
    simpa [f,h] using L.zero
  refine ⟨deriv f 0,linear_axis L.pos hd h₀ ?_⟩
  intro x hx y hy he
  apply h _ (axis_ball i hx) _ (axis_ball i hy)
  intro j
  by_cases hij : i=j <;> simp [axis,hij,he]

theorem rule (hp : Principal q u P) (h : L.Rigid) (i : Fin d) :
    ∃ c : ℂ, ∀ m∈P.support, ∀ l∈P.support,
      (m none:ℂ)*c + m (some i) = (l none:ℂ)*c + l (some i) := by
  obtain ⟨c,hc⟩ := L.linear h i
  let a := fun m : Index d => (m none:ℂ)*c + m (some i)
  have he : ∀ᶠ t in 𝓝 (0:ℂ), ∑ m∈P.support,term P (pt q u) m * exp (a m*t)=0 := by
    filter_upwards [ball_mem_nhds (0:ℂ) L.pos] with t ht
    have hv := L.eqn _ (axis_ball i ht)
    rw [sheet_sum] at hv
    apply Eq.trans _ hv
    apply sum_congr rfl
    intro m _
    simp only [a,hc t ht,axis,mul_ite,mul_zero,Fintype.sum_ite_eq]
    ring_nf
  exact ⟨c,fun _ hm _ hl => same_exp hp he hm hl⟩

end Leaf

end Amoeba

end ComplexGap

end Directions.Critical
