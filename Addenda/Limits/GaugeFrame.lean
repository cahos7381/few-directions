module

public import Addenda.Limits.GaugeEnergy

/-!
# Centering and orthogonalizing the two coordinate columns
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Gauge

open scoped Classical
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}

def wedge (x y : ι → ℂ) (i j k : ι) :=
  (x j-x i)*(y k-y i)-(x k-x i)*(y j-y i)

def spans (S : Finset ι) (x y : ι → ℂ) : Prop :=
  ∃ i∈S, ∃ j∈S, ∃ k∈S, wedge x y i j k ≠ 0

structure Chart (S : Finset ι) (x y : ι → ℂ) : Prop where
  spans : Gauge.spans S x y
  sep : ∀ i∈S, ∀ j∈S, x i = x j → y i = y j

theorem spans.nonempty (h : spans S x y) : S.Nonempty := by
  obtain ⟨i,hi,_⟩ := h
  exact ⟨i,hi⟩

theorem spans.one_var (h : spans S x y) (a : ℂ) : ¬∀ i∈S, x i = a := by
  obtain ⟨i,hi,j,hj,k,hk,h⟩ := h
  intro he
  exact h (by simp [wedge,he i hi,he j hj,he k hk])

theorem spans.affine (h : spans S x y) (a b : ℂ) : ¬∀ i∈S, y i = a*x i+b := by
  obtain ⟨i,hi,j,hj,k,hk,h⟩ := h
  intro he
  apply h
  rw [wedge,he i hi,he j hj,he k hk]
  ring

def mean (S : Finset ι) (x : ι → ℂ) := (∑ i∈S, x i)/(S.card:ℂ)

def centered (S : Finset ι) (x : ι → ℂ) (i : ι) := x i - mean S x

theorem centered_sum (hs : S.Nonempty) (x : ι → ℂ) :
    ∑ i∈S, centered S x i = 0 := by
  have hc : (S.card:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne'
  simp only [centered,mean,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hc,sub_self]

theorem spans.center_power (h : spans S x y) : 0 < power S (centered S x) := by
  by_contra! hn
  exact h.one_var (mean S x) (fun _ hi =>
    sub_eq_zero.mp (power_zero (x:=centered S x) (le_antisymm hn (power_nonneg _ _)) hi))

def residual (S : Finset ι) (x y : ι → ℂ) (d : ℂ) (i : ι) :=
  centered S y i - d*centered S x i

theorem spans.residual_power (h : spans S x y) (d : ℂ) :
    0 < power S (residual S x y d) := by
  by_contra! hn
  apply h.affine d (mean S y - d*mean S x)
  intro i hi
  have he := power_zero (le_antisymm hn (power_nonneg _ _)) hi
  unfold residual centered at he
  linear_combination he

theorem spans.orthogonal (h : spans S x y) :
    ∃ d, gram S (residual S x y d) (centered S x) = 0 := by
  let u := centered S x
  let v := centered S y
  let d := gram S v u / (power S u:ℂ)
  have hp : (power S u:ℂ) ≠ 0 := ofReal_ne_zero.mpr h.center_power.ne'
  refine ⟨d,?_⟩
  change gram S (fun i => v i - d*u i) u = 0
  rw [gram_sub,gram_const,gram_self,sub_eq_zero]
  exact (div_mul_cancel₀ _ hp).symm

theorem make_unit (hp : 0 < power S x) :
    ∃ a : ℂ, a ≠ 0 ∧ power S (fun i => a*x i) = 1 := by
  have he : (↑(Real.sqrt (power S x)):ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  refine ⟨(↑(Real.sqrt (power S x)):ℂ)⁻¹,inv_ne_zero he,?_⟩
  rw [power_scale,map_inv₀,normSq_ofReal,Real.mul_self_sqrt hp.le,inv_mul_cancel₀ hp.ne']

end Gauge

end Directions
