module

public import Addenda.Configurations.SpanClassIndex

/-!
# A half turn or smaller jump other than two loses at least three points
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

def spills (q e N j k : ℕ) :=
  marked q e k ∧ ¬marked q e (k+j) ∧ (N≤k+j → ¬marked q e (k+j-N))

theorem three_spills (he : 1≤e) (hq : 2*e+4<2*q) (hn : 4*q+2*e<N)
    (hh : N%2=1 ∨ 4*(q+e)+2<N) (hj : 0<j) (hl : 2*j≤N) (hj' : j≠2) :
    ∃ a b c, a<b ∧ b<c ∧ spills q e N j a ∧ spills q e N j b ∧ spills q e N j c := by
  by_cases hv : j%2=0
  · by_cases h : j=4
    · subst j
      refine ⟨2*q-2,2*q,2*(q+e)+1,by omega,by omega,?_⟩
      unfold spills marked
      omega
    refine ⟨2*q-4,2*q-2,2*q,by omega,by omega,?_⟩
    unfold spills marked
    omega
  by_cases h : j=1
  · subst j
    refine ⟨0,2*(q+e)-1,2*(q+e)+1,by omega,by omega,?_⟩
    unfold spills marked
    omega
  refine ⟨2*(q+e)-3,2*(q+e)-1,2*(q+e)+1,by omega,by omega,?_⟩
  unfold spills marked
  omega

theorem Piece.escape (o : Piece w q e N) (hj : 2*j≤N) (hk : spills q e N j k) :
    w^k∈trim w q e ∧ w^j*w^k∉trim w q e := by
  obtain ⟨ha,hb,hc⟩ := hk
  have := marked_bound ha
  have := o.start
  have := o.host
  refine ⟨in_trim.mpr ⟨k,ha,rfl⟩,?_⟩
  rw [←pow_add,add_comm]
  by_cases hl : k+j<N
  · rwa [o.index hl]
  rw [show w^(k+j)=w^(k+j-N) by
    conv => lhs;rw [←Nat.sub_add_cancel (show N≤k+j by omega),pow_add,o.step.1.pow_eq_one,mul_one]]
  rw [o.index (by omega)];exact hc (by omega)

def travels (S : Finset ℂ) (t : ℂ) : Prop :=
  ∃ x y : ℂ, ∀ z∈S,t*z∉S → z=x ∨ z=y

theorem Piece.narrow (o : Piece w q e N) (he : 1≤e) (hj : 0<j) (hl : 2*j≤N)
    (ht : travels (trim w q e) (w^j)) : j=2 := by
  by_contra h
  obtain ⟨a,b,c,hab,hbc,ha,hb,hc⟩ := three_spills he o.gap o.host o.host_bound hj hl h
  have := marked_bound hc.1
  have := o.start
  have := o.host
  have h₁ : w^a≠w^b := fun e => hab.ne (o.long.inj o.nz (by omega) (by omega) e)
  have h₂ : w^b≠w^c := fun e => hbc.ne (o.long.inj o.nz (by omega) (by omega) e)
  have h₃ : w^a≠w^c := fun e => (hab.trans hbc).ne (o.long.inj o.nz (by omega) (by omega) e)
  obtain ⟨x,y,ht⟩ := ht
  have hs (k : ℕ) (hk : spills q e N j k) : w^k=x ∨ w^k=y :=
    ht _ (o.escape hl hk).1 (o.escape hl hk).2
  rcases hs _ ha with h₄|h₄ <;> rcases hs _ hb with h₅|h₅ <;>
    rcases hs _ hc with h₆|h₆ <;> (first | exact h₁ (h₄.trans h₅.symm) | exact h₂ (h₅.trans h₆.symm) | exact h₃ (h₄.trans h₆.symm))

theorem Piece.only_two (o : Piece w q e N) (he : 1≤e) (ht : t^N=1) (hne : t≠1)
    (ha : travels (trim w q e) t) (hb : travels (trim w q e) t⁻¹) :
    t=w^2 ∨ t=(w^2)⁻¹ := by
  have : NeZero N := ⟨o.pos.ne'⟩
  obtain ⟨j,hj,rfl⟩ := o.step.1.eq_pow_of_pow_eq_one ht
  have hp : 0<j := Nat.pos_of_ne_zero fun h => hne (by rw [h,pow_zero])
  by_cases hl : 2*j≤N
  · exact .inl (by rw [o.narrow he hp hl ha])
  have hv : (w^j)⁻¹=w^(N-j) := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [←pow_add,Nat.sub_add_cancel hj.le,o.step.1.pow_eq_one]
  rw [hv] at hb
  rw [o.narrow he (by omega) (by omega) hb] at hv
  exact .inr (by rw [←hv,inv_inv])

end Turn.Span

end Directions
