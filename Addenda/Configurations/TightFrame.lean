module

public import Addenda.Results.JamisonStability

/-!
# An invertible normalization and the exact equality budget
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Tight

open scoped Classical
open Gauge Parcel Atlas Spectrum
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}

variable {M : ℂ → ℕ} {F : ℂ → Finset ℂ} {o p q r₁ r₂ : ι}

def parallelFrame (x y u v : ι → ℂ) (f : ℂ → ℂ) :=
  (∀ i j, u i = u j ↔ x i = x j) ∧ Function.Injective f ∧
    (∀ i j, x i=x j → y i=y j → u i=u j ∧ v i=v j) ∧
    ∀ d i j, along x y d i j → along u v (f d) i j

theorem normalize (hc : Chart S x y) :
    ∃ u v f, Ortho S u v ∧ parallelFrame x y u v f := by
  obtain ⟨u,v,ho,a,b,t,ha,hb,hu,hv⟩ := Spectrum.make_frame hc.spans
  refine ⟨u,v,fun d => b*(d-t)/a,ho,?_,?_,?_,?_⟩
  · intro i j
    rw [hu,hu,mul_right_inj' ha]
    exact sub_left_inj
  · intro d e he
    exact sub_left_inj.mp (mul_left_cancel₀ hb ((div_left_inj₀ ha).mp he))
  · intro i j he he'
    rw [hu,hu,hv,hv]
    simp only [Gauge.residual,centered,he,he',and_self]
  intro d i j he
  unfold along at he ⊢
  rw [hu,hu,hv,hv]
  unfold Gauge.residual centered
  field_simp
  linear_combination he

structure Exact (S : Finset ι) (x y : ι → ℂ) (M : ℂ → ℕ) : Prop where
  chart : Chart S x y
  cap : capacity S x y M
  eq : (∑ d∈dirs S x y, M d) = 2*S.card

variable {f : ℂ → ℂ}

theorem Exact.direction (h : Exact S x y M) (ho : Ortho S u v)
    (hf : parallelFrame x y u v f) (hd : d∈dirs S x y) :
    (∑ t∈S.image (height x y d), bill (row S x y d t) u v) = 2*(M d:ℝ) := by
  have he (a) (ha : a∈dirs S x y) :=
    dir_bound h.chart ho hf.2.2.1 (hf.2.2.2 a) (h.cap a ha)
  apply (sum_eq_sum_iff_of_le he).mp _ d hd
  rw [split_energy h.chart hf.2.2.1,← mul_sum,← Nat.cast_sum,h.eq,
    show bill S u v = _ from ho.total]
  push_cast
  ring

end Tight

end Directions
