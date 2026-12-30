module

public import Lift30.Background.Rigidity.FlankSpectrum

/-!
# The first vertex of the initial block is intrinsic once the step is oriented
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Flank

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}
namespace Layout
variable (f : Layout N t b c)
include f

theorem limits (ht : 3≤t) : t<b ∧ b+1<c ∧ c+1<N := by
  unfold Layout at f
  omega

theorem index (ht : 3≤t) (hg : IsPrimitiveRoot g N) (hi : i<N) :
    g^i∈vertices g t b c ↔ i < t ∨ i=b ∨ i=c := by
  obtain ⟨hb,hc,hN⟩ := f.limits ht
  have hs : shape t b c⊆range N := inside (by omega) (by omega) hb.le
  have he : g^i∈vertices g t b c ↔ i∈shape t b c := by
    refine ⟨?_,mem_image_of_mem _⟩
    intro h
    obtain ⟨j,hj,he⟩ := mem_image.mp h
    rwa [←hg.pow_inj (mem_range.mp (hs hj)) hi he]
  rw [he,shape,mem_insert,mem_insert,mem_range]
  tauto

theorem start (ht : 3≤t) (hg : IsPrimitiveRoot g N) :
    1∈vertices g t b c ∧ g∈vertices g t b c ∧ g⁻¹∉vertices g t b c := by
  obtain ⟨hb,hc,hN⟩ := f.limits ht
  have h₁ := (f.index ht hg (by omega : 0<N)).mpr (.inl (by omega))
  have h₂ := (f.index ht hg (by omega : 1<N)).mpr (.inl (by omega))
  rw [pow_zero] at h₁
  rw [pow_one] at h₂
  refine ⟨h₁,h₂,?_⟩
  have hq : g^(N-1)=g⁻¹ := by
    rw [pow_sub₀ _ (hg.ne_zero (by omega)) (by omega),hg.pow_eq_one,pow_one,one_mul]
  rw [←hq,f.index ht hg (by omega)]
  omega

theorem anchor (ht : 3≤t) (hg : IsPrimitiveRoot g N) (hx : x∈vertices g t b c)
    (hy : x*g∈vertices g t b c) (hz : x*g⁻¹∉vertices g t b c) : x=1 := by
  obtain ⟨hb,hc,hN⟩ := f.limits ht
  have hs : shape t b c⊆range N := inside (by omega) (by omega) hb.le
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hh := mem_range.mp (hs hi)
  rw [f.index ht hg hh] at hx
  rw [←pow_succ,f.index ht hg (by omega)] at hy
  by_cases hi₀ : i=0
  · rw [hi₀,pow_zero]
  have he : g^(i-1)=g^i*g⁻¹ := by
    rw [pow_sub₀ _ (hg.ne_zero (by omega)) (by omega),pow_one]
  rw [←he,f.index ht hg (by omega)] at hz
  omega

end Layout

theorem Layout.rigid (f : Layout N t b c) (h : Layout N t p q) (ht : 3≤t)
    (hg : IsPrimitiveRoot g N) (hx : x≠0) (he : shift x (vertices g t b c)=vertices g t p q) :
    x=1 ∧ b=p ∧ c=q := by
  obtain ⟨h₁,h₂,h₃⟩ := f.start ht hg
  have h₄ : x=1 := by
    apply h.anchor ht hg
    · rw [←he]; exact mem_shift.mpr ⟨_,h₁,mul_one _⟩
    · rw [←he]; exact mem_shift.mpr ⟨_,h₂,rfl⟩
    rw [←he]
    intro ha
    obtain ⟨y,hy,hg'⟩ := mem_shift.mp ha
    exact h₃ (mul_left_cancel₀ hx hg' ▸ hy)
  rw [h₄,shift_one] at he
  obtain ⟨hb,hc,hN⟩ := f.limits ht
  obtain ⟨hp,hq,hq'⟩ := h.limits ht
  have hv (i : ℕ) (hi : i<N) : (i < t ∨ i=b ∨ i=c) ↔ (i < t ∨ i=p ∨ i=q) := by
    rw [←f.index ht hg hi,←h.index ht hg hi,he]
  have := hv b (by omega)
  have := hv c (by omega)
  exact ⟨h₄,by omega⟩

end Turn.Flank

end Directions
