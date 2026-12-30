module

public import Lift30.Background.Rigidity.QuadSumBest

/-!
# The distinguished first vertex of a maximizing triple
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Parts

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Flank Turn.Three
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}
namespace Best
variable (f : Best N t a b c)
include f

theorem spacing : t<a ∧ a+1<b ∧ b+1<c ∧ c+1<N := by
  obtain ⟨ht,ha,hb,hc,hN,-⟩ := f
  omega

theorem index (hg : IsPrimitiveRoot g N) (hi : i<N) :
    g^i∈sample g t a b c ↔ i < t ∨ i=a ∨ i=b ∨ i=c := by
  have he : g^i∈sample g t a b c ↔ i∈indices t a b c := by
    refine ⟨?_,mem_image_of_mem _⟩
    intro h
    obtain ⟨j,hj,he⟩ := mem_image.mp h
    rwa [←hg.pow_inj (mem_range.mp (f.frame.inside hj)) hi he]
  rw [he,indices,shape,mem_insert,mem_insert,mem_insert,mem_range]
  tauto

theorem start (hg : IsPrimitiveRoot g N) :
    1∈sample g t a b c ∧ g∈sample g t a b c ∧ g⁻¹∉sample g t a b c := by
  have ht := f.length
  have := f.spacing
  have h₁ := (f.index hg (by omega : 0<N)).mpr (.inl (by omega))
  have h₂ := (f.index hg (by omega : 1<N)).mpr (.inl (by omega))
  rw [pow_zero] at h₁
  rw [pow_one] at h₂
  refine ⟨h₁,h₂,?_⟩
  have hq : g^(N-1)=g⁻¹ := by
    rw [pow_sub₀ _ (hg.ne_zero (by omega)) (by omega),hg.pow_eq_one,pow_one,one_mul]
  rw [←hq,f.index hg (by omega)]
  omega

theorem anchor (hg : IsPrimitiveRoot g N) (hx : x∈sample g t a b c)
    (hy : x*g∈sample g t a b c) (hz : x*g⁻¹∉sample g t a b c) : x=1 := by
  have := f.spacing
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hh := mem_range.mp (f.frame.inside hi)
  rw [f.index hg hh] at hx
  rw [←pow_succ,f.index hg (by omega)] at hy
  by_cases hi₀ : i=0
  · rw [hi₀,pow_zero]
  have he : g^(i-1)=g^i*g⁻¹ := by
    rw [pow_sub₀ _ (hg.ne_zero (by omega)) (by omega),pow_one]
  rw [←he,f.index hg (by omega)] at hz
  omega

end Best

end Turn.Parts

end Directions
