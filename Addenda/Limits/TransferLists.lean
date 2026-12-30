module

public import Addenda.Limits.TransferFinite
public import Addenda.Results.JamisonScale

/-!
# Complex ultraproducts respect general position and affine coordinates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Transfer

open scoped Classical
open Filter Gauge Parcel Atlas Scale
variable {ι : Type} [Fintype ι] {x y : ι → ℂ} {w g : ℕ → ι → ℂ}
  {i j k l o : ι} {t : ℕ → ℂ}
variable (e : Ultra ≃+* ℂ)

def carry (w : ℕ → ι → ℂ) (i : ι) := eval e (fun n => w n i)

omit [Fintype ι] in
theorem carry_wedge (w g : ℕ → ι → ℂ) (i j k : ι) :
    eval e (fun n => wedge (w n) (g n) i j k) =
      wedge (carry e w) (carry e g) i j k := by
  simp only [wedge,carry,eval_sub,eval_mul]

omit [Fintype ι] in
theorem carry_bracket (w g : ℕ → ι → ℂ) (i j k l : ι) :
    eval e (fun n => bracket (w n) (g n) i j k l) =
      bracket (carry e w) (carry e g) i j k l := by
  simp only [bracket,carry,eval_sub,eval_mul]

omit [Fintype ι] in
theorem carry_ratio (h : ∀ n, ratio (w n) (g n) i j k l (t n)) :
    ratio (carry e w) (carry e g) i j k l (eval e t) := by
  have hx := eval_eq e (fun n => (h n).1)
  have hy := eval_eq e (fun n => (h n).2)
  simp only [eval_sub,eval_mul] at hx hy
  exact ⟨hx,hy⟩

omit [Fintype ι] in
theorem carry_anchor (h : ∀ n, anchored (w n) (g n) o i j) :
    anchored (carry e w) (carry e g) o i j := by
  have ho := eval_eq_zero e (fun n => (h n).1)
  have ho' := eval_eq_zero e (fun n => (h n).2.1)
  have hi := eval_eq e (fun n => (h n).2.2.1)
  have hi' := eval_eq_zero e (fun n => (h n).2.2.2.1)
  have hj := eval_eq_zero e (fun n => (h n).2.2.2.2.1)
  have hj' := eval_eq e (fun n => (h n).2.2.2.2.2)
  rw [eval_one] at hi hj'
  exact ⟨ho,ho',hi,hi',hj,hj'⟩

theorem carry_proper (h : ∀ n, Proper univ (w n) (g n)) :
    Proper univ (carry e w) (carry e g) := by
  constructor
  · intro i hi j hj hx hy
    obtain ⟨n,h₁,h₂⟩ := (((eval_eq_iff e).mp hx).and ((eval_eq_iff e).mp hy)).exists
    exact (h n).sep i hi j hj h₁ h₂
  intro i hi j hj k hk hn hn' hn''
  rw [← carry_wedge]
  exact eval_ne_zero e (fun n => (h n).gen i hi j hj k hk hn hn' hn'')

theorem carry_spans (h : ∀ n, sample (w n) (g n)) :
    spans univ (carry e w) (carry e g) := by
  obtain ⟨i,hi,j,hj,k,hk,hh⟩ := (h 0).2.1
  refine ⟨i,hi,j,hj,k,hk,(carry_proper e (fun n => (h n).1)).gen i hi j hj k hk ?_ ?_ ?_⟩
  all_goals rintro rfl; simp [wedge] at hh

end Transfer

end Directions
