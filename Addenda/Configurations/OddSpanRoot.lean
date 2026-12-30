module

public import Addenda.Configurations.OddSpanOffset

/-!
# The odd exponent recovers a primitive parameter and a longer interval
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Span

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Threshold Turn.Petals

open Turn.Rise
open Turn.DoubleArc

theorem recover (hg : g≠0) (h : c^2=g^k) (hk : Odd k) :
    ∃ w, w^2=g ∧ w^k=c := by
  obtain ⟨i,rfl⟩ := hk
  let w := c/g^i
  have ht : w^2=g := by
    unfold w
    rw [div_pow,h,←pow_mul,div_eq_iff (pow_ne_zero _ hg),mul_comm i 2,pow_succ']
  exact ⟨w,ht,by rw [pow_succ,pow_mul,ht];unfold w;rw [mul_div_cancel₀ _ (pow_ne_zero _ hg)]⟩

theorem Mark.root (o : Mark A g c q m N) (hg : w^2=g) (hc : w^k=c) (hk : Odd k) :
    IsPrimitiveRoot w N := by
  have hp := o.least.1
  have hu := o.rows.in_host o.least.fits hp
  have h₁ := (mem_roots hp).mp (hu o.rows.base_mem)
  have h₂ := (mem_roots hp).mp (hu o.rows.offset)
  have he : w^N=1 := by
    obtain ⟨i,rfl⟩ := hk
    rw [←hc,pow_succ,pow_mul,hg,mul_pow,←pow_mul,mul_comm i,pow_mul,h₁,one_pow,one_mul] at h₂
    exact h₂
  apply IsPrimitiveRoot.mk_of_lt _ hp he
  intro i hi hl hi'
  apply hl.not_ge
  apply o.least.min hi
  refine ⟨AffineEquiv.refl _ _,?_⟩
  rw [show A.image (AffineEquiv.refl ℝ ℂ)=A from image_id,o.rows.runs,←hc,←hg]
  intro z hz
  rcases mem_twinSet.mp hz with ⟨j,-,rfl⟩|⟨j,-,rfl⟩
  · rw [←pow_mul]
    exact power_root hi hi' _
  rw [←pow_mul,←pow_add]
  exact power_root hi hi' _

theorem longer (hd : Distinct g (l+1)) (hg : w^2=g) (hw : IsPrimitiveRoot w N)
    (hp : 0<N) (he : Even N) : 2*l<N := by
  have hi : g^(N/2)=1 := by
    rw [←hg,←pow_mul,show 2*(N/2)=N by rw [Nat.even_iff] at he;omega,hw.pow_eq_one]
  rw [Nat.even_iff] at he
  exact lt_of_not_ge fun hh => hd _ (by omega) (by omega) hi

end Turn.Span

end Directions
