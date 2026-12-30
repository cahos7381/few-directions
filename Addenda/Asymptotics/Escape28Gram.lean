module

public import Directions.NearMinimum.WireOrder
public import Mathlib.Analysis.Complex.Exponential

/-!
# Signed Hilbert–Schmidt inequality for every finite slope configuration

The two indices of the Gram kernel may encode arbitrary velocity classes
and real time shifts. All pair terms below use the actual slope.
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped ComplexConjugate Classical

namespace Directions.BandGap.Escape28.Spectral

variable {α β : Type}

def gram (J : Finset β) (v : α → β → ℂ) (a b : α) :=
  ∑ j ∈ J, v a j*conj (v b j)

def form (A : Finset α) (w : α → ℝ) (K : α → α → ℂ) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ A, w a*w b*normSq (K a b)

theorem four_sum {γ : Type} [AddCommMonoid γ] (A : Finset α) (J : Finset β)
    (f : α → α → β → β → γ) :
    ∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ J, ∑ j ∈ J, f a b i j =
      ∑ i ∈ J, ∑ j ∈ J, ∑ a ∈ A, ∑ b ∈ A, f a b i j := by
  simp only [sum_comm (s:=A) (t:=J)]

theorem gram_identity (A : Finset α) (J : Finset β) (v : α → β → ℂ) (w : α → ℝ) :
    form A w (gram J v) =
      ∑ i ∈ J, ∑ j ∈ J, normSq (∑ a ∈ A, (w a:ℂ)*v a i*conj (v a j)) := by
  apply Complex.ofReal_injective
  unfold form gram
  simp only [ofReal_sum,ofReal_mul,← Complex.mul_conj,map_sum,map_mul,starRingEnd_self_apply,
    sum_mul_sum]
  simp only [mul_sum]
  rw [four_sum A J]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [Complex.conj_ofReal]
  ring

theorem gram_positive (A : Finset α) (J : Finset β) (v : α → β → ℂ) (w : α → ℝ) :
    0 ≤ form A w (gram J v) := by
  rw [gram_identity]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => normSq_nonneg _

variable {P : Finset ℂ} {x y : ℂ}

def wave (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)

theorem wave_product (a b : ℝ) : wave a * conj (wave b) = wave (a-b) := by
  unfold wave
  rw [← exp_conj,map_mul,conj_ofReal,conj_I,← exp_add,ofReal_sub]
  congr 1
  ring

def planeWave (P : Finset ℂ) (s ξ μ : ℝ) (a : α → ℝ)
    (f : α → ℂ → ℝ) (g : β → ℂ → ℝ) (i : α) (j : β) :=
  ∑ x ∈ P, (f i x:ℂ)*(g j x:ℂ)*wave (ξ*(μ*Wiring.level s x-a i*x.re))

def pairWeight (J : Finset β) (g : β → ℂ → ℝ) (x y : ℂ) :=
  ∑ j ∈ J, g j x*g j y

def kernel (P : Finset ℂ) (s ξ μ : ℝ) (a : α → ℝ)
    (f : α → ℂ → ℝ) (G : ℂ → ℂ → ℝ) (i k : α) :=
  ∑ x ∈ P, ∑ y ∈ P, (f i x:ℂ)*(f k y:ℂ)*(G x y:ℂ)*
    wave (ξ*(μ*(slope x y-s)*(x.re-y.re) - a i*x.re + a k*y.re))

theorem angle_identity (hp : Wiring.Regular P) (hx : x ∈ P) (hy : y ∈ P) (s : ℝ) :
    Wiring.level s x-Wiring.level s y = (slope x y-s)*(x.re-y.re) := by
  by_cases he : x = y
  · simp [he]
  have hm := hp.re_ne hx hy he
  have hh : x.im-y.im = slope x y*(x.re-y.re) := by
    rcases lt_or_gt_of_ne hm with h|h
    · rw [slope_eq h]
      field_simp
      ring
    rw [slope_symm,slope_eq h,div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')]
  unfold Wiring.level
  linarith only [hh]

theorem kernel_eq (hp : Wiring.Regular P) (J : Finset β) (s ξ μ : ℝ) (a : α → ℝ)
    (f : α → ℂ → ℝ) (g : β → ℂ → ℝ) :
    kernel P s ξ μ a f (pairWeight J g) = gram J (planeWave P s ξ μ a f g) := by
  funext i k
  unfold kernel pairWeight gram planeWave
  simp only [map_sum,map_mul,conj_ofReal,ofReal_sum,ofReal_mul,sum_mul_sum]
  simp only [mul_sum,sum_mul]
  rw [sum_comm (s:=J)]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm (s:=J)]
  refine sum_congr rfl fun y hy => sum_congr rfl fun j _ => ?_
  rw [mul_assoc μ (slope x y-s),← angle_identity hp hx hy,
    show ξ*(μ*(Wiring.level s x-Wiring.level s y) - a i*x.re + a k*y.re) =
      ξ*(μ*Wiring.level s x-a i*x.re)-ξ*(μ*Wiring.level s y-a k*y.re) by ring,
    ← wave_product]
  ring

theorem finite_positive (hp : Wiring.Regular P) (A : Finset α) (J : Finset β)
    (s ξ μ : ℝ) (a : α → ℝ) (f : α → ℂ → ℝ) (g : β → ℂ → ℝ) (w : α → ℝ) :
    0 ≤ form A w (kernel P s ξ μ a f (pairWeight J g)) := by
  rw [kernel_eq hp]
  exact gram_positive ..

end Directions.BandGap.Escape28.Spectral
