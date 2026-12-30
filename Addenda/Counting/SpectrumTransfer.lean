module

public import Addenda.Counting.SpectrumBest
public import Addenda.Counting.SpectrumErase

/-!
# Moving the energy inequality back to the original coordinates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Spectrum

open scoped Classical
open Gauge Scale
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}
variable {f g : ℂ → ℂ} {w : ι → ℂ}

theorem scatter_rescale (h : ∀ i∈A, ∀ j∈A, w i - w j = t*(z i-z j)) :
    scatter A w = normSq t * scatter A z := by
  unfold scatter
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [h i hi j hj,normSq_mul]

theorem frame.move_charge (hf : frame S x y u v) (z : ι → ℂ) (g : ℂ → ℂ)
    (a b c t : ℂ) :
    ∃ f : ℂ → ℂ, ∀ d,
      charge S x y u (fun i => t * off x y z a b c i) d (f d) =
        normSq t * charge S x y x z d (g d) := by
  obtain ⟨_,p,_,_,hp,_,hu,_⟩ := hf
  refine ⟨fun d => t * (g d-a-b*d) / p,?_⟩
  intro d
  rw [charge,charge,mul_sum]
  apply sum_congr rfl
  intro s _
  apply scatter_rescale
  intro i hi j hj
  have he := row_along hi hj
  unfold along at he
  unfold height off linear
  rw [hu,hu]
  unfold centered
  field_simp
  linear_combination -t*b*he

theorem frame.least (hf : frame S x y u v) (h : Clean S x y)
    (he : tail S u v z = off x y z a b c) (D : Finset ℂ) (g : ℂ → ℂ) :
    2*(3*(S.card:ℝ)-2*((dirs S x y).card:ℝ)-2*(D.card:ℝ))*power S (off x y z a b c) ≤
      cost S x y z D g := by
  let w := off x y z a b c
  by_cases h₀ : power S w = 0
  · rw [show power S (off x y z a b c) = 0 from h₀,mul_zero]
    exact cost_nonneg ..
  obtain ⟨t,ht,hp⟩ := make_unit ((power_nonneg S w).lt_of_ne (Ne.symm h₀))
  obtain ⟨hs,hu,hv⟩ := residual_zero hf.1 h.spanning.nonempty z
  rw [he] at hs hu hv
  have ho : Triple S u v (fun i => t*w i) := by
    refine ⟨hf.1,hp,?_,?_,?_⟩
    · rw [← mul_sum,show (∑ i∈S, w i) = 0 from hs,mul_zero]
    · rw [gram_const,show gram S w u = 0 from hu,mul_zero]
    rw [gram_const,show gram S w v = 0 from hv,mul_zero]
  obtain ⟨f,hf'⟩ := hf.move_charge z g a b c t
  have hu' := ho.partial h hf.transforms D f
  have hn : 0 < normSq t := (normSq_nonneg _).lt_of_ne (Ne.symm
    (mt normSq_eq_zero.mp ht))
  rw [power_scale] at hp
  apply le_of_mul_le_mul_left _ hn
  rw [mul_left_comm,show normSq t * power S (off x y z a b c) = 1 from hp,mul_one,
    cost,mul_sum]
  exact hu'.trans_eq (sum_congr rfl fun d _ => hf' d)

end Spectrum

end Directions
