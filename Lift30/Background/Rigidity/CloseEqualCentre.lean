module

public import Lift30.Background.Rigidity.CloseEqualOdd

/-!
# Excluding central symmetry in the semicircular family
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v α β δ : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J d : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

variable {U B C : Finset ℂ}
open Turn.Margin

open Turn.Neck Turn.Run


theorem Pair.centre (f : Pair S r d δ) (ha : Critical.Central S) :
    ∀ x∈S, -x∈S := by
  obtain ⟨z,hz⟩ := ha
  have h₁ := f.border.unit _ (hz 1 f.one)
  have h₂ := f.border.unit _ (hz (-1) f.anti)
  have h₃ := congrArg (fun a : ℝ => a^2) h₁
  have h₄ := congrArg (fun a : ℝ => a^2) h₂
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,sub_re,sub_im,mul_re,mul_im,
    re_ofNat,im_ofNat,one_re,one_im,neg_re,neg_im] at h₃ h₄
  have he : z=0 := by
    apply Complex.ext <;> simp only [zero_re,zero_im] <;> nlinarith [sq_nonneg z.re,sq_nonneg z.im]
  simpa [he] using hz

theorem Pair.no_centre (f : Pair S r d δ) (hr : 1<r)
    (h : choices S d=front r d) : ¬Critical.Central S := by
  intro ha
  have hw := primitive_step (base_prim f.hp) f.width f.pos
  have ht : (Margin.base (2*r*d)^d)^1∈choices S d := by
    rw [h];exact positive hw (mem_Ico.mpr ⟨le_rfl,hr⟩)
  obtain ⟨⟨x,hx,he⟩,hn⟩ := choices_mem.mp ht
  have hm : -((Margin.base (2*r*d)^d)^1)∈choices S d :=
    choices_mem.mpr ⟨⟨-x,f.centre ha _ hx,by rw [f.odd.neg_pow,he]⟩,by rwa [neg_sq]⟩
  rw [h,front,forward_mem hw] at hm
  obtain ⟨i,hi,hi'⟩ := hm
  exact power_separate hw (mem_Ico.mp hi).2 hr hi'

end Turn.Rim

end Directions
