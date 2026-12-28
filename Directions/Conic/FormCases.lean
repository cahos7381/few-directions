module

public import Directions.Conic.FormOffset

/-!
# Only gluing, interleaving and antipodal pairs remain
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


theorem Model.offsets (o : Model A g c p q) (hs : Split g c p q) :
    c=-1 ∨ c^2=g ∨ (p=q+1 ∧ c=-g) ∨ (p=q ∧ c^2=g⁻¹) := by
  by_cases hx : c^2*g∈innerRun g 1 p
  · obtain ⟨i,hi,hk,he⟩ := mem_first.mp hx
    have hc : c^2=g^(i-1) := by
      apply mul_right_cancel₀ o.nz
      rw [←pow_succ,Nat.sub_add_cancel hi,he]
    have hl := o.len
    have hq := o.short
    rcases o.small_offset hs hc (by omega) with h|⟨hv,hr⟩
    · rcases (by omega : i-1=0 ∨ i-1=1) with hh|hh
      · rw [hh,pow_zero] at hc
        left
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show c^2=(1:ℂ)^2 by rwa [one_pow]) with ht|ht
        · exact (o.apart (i:=0) (j:=0) (by omega) (by omega) (by simp [ht])).elim
        exact ht
      right;left
      rwa [hh,pow_one] at hc
    rw [hr] at hc
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with ht|ht
    · exact (o.apart (i:=1) (j:=0) (by omega) (by omega) (by simp [ht])).elim
    exact .inr (.inr (.inl ⟨hv,ht⟩))
  exact .inr (.inr (.inr (o.first_out hs hx)))

theorem interleave (hc : c^2=g) (hl : q≤p) (hu : p≤q+1) :
    twinSet g c p q=arc c (p+q) := by
  ext x
  rw [mem_twinSet,mem_arc,←hc]
  constructor
  · rintro (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)
    · exact ⟨2*j,by omega,pow_mul _ _ _⟩
    exact ⟨2*j+1,by omega,by rw [pow_succ',pow_mul]⟩
  rintro ⟨j,hj,rfl⟩
  by_cases he : j%2=0
  · left
    exact ⟨j/2,by omega,by rw [←pow_mul,show 2*(j/2)=j by omega]⟩
  right
  exact ⟨j/2,by omega,by rw [←pow_mul,←pow_succ',show 2*(j/2)+1=j by omega]⟩

end Turn.Shapes

end Directions
