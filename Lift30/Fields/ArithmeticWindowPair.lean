/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticWindowLine

/-!
# Signed geometric progressions with at most two points at each index
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


open Hyper

structure PairRun (P : Finset ℂ) (α β : ℝ) (h k : ℕ) : Prop where
  curve : ∀ x∈P, Hyp x
  scale : α≠0
  step : β≠0
  free : β^2≠1
  signs : h=1 ∨ h=2
  size : k*h+P.card≤(codes P).card+2
  mem : ∀ x∈P, ∃ i≤k, x=point α β i ∨ (h=2 ∧ x= -point α β i)
  first : point α β 0∈P
  last : point α β k∈P ∨ (h=2 ∧ -point α β k∈P)

theorem hyperbola (hp : ∀ x∈P,Hyp x) (hm : 2*(codes P).card+20≤5*P.card) :
    ∃ α β h k, PairRun P α β h k := by
  obtain ⟨f,hf⟩ := mul_char (expanded P (pairs P) (ratios P) (fun a b i => a*b^i))
  have o : MulChar (params P∪params P*params P) f := extend_mul hf
  have hu := picture_unit P o.unit
  have hs := o.size hp
  have ht := o.count hp
  obtain ⟨a,w,h,k,H⟩ := (thin_bound (o.thin hp)).pack hu (by rw [←prod_card,ht,hs];exact hm)
  have hm' := H.size
  rw [hs,ht] at hm'
  have hl := (Nat.add_le_add_right (Nat.mul_le_mul_left k (min_le_left h 2)) _).trans hm'
  have hk := (Nat.add_le_add_right (Nat.le_mul_of_pos_right k H.frame.pos) _).trans hm'
  obtain ⟨x,hx,h₀⟩ := mem_image.mp H.first
  change f x.re=a at h₀
  obtain ⟨β,hβ,hb,h₁⟩ := mul_lift o hp H.stride
  have ha := (hp _ hx).re_ne_zero
  have hn : β^2≠1 := by
    intro e
    have hv := mul_step o one_ne_zero hb 2
    exact H.frame.infinite 2 (by decide) (by
      rw [e,one_mul,char_one o,one_mul,h₁] at hv
      exact hv.symm)
  have he : ∀ y∈P, ∀ i≤k, f y.re∈Directions.layer h (a*w^i) →
      y=point x.re β i ∨ (min h 2=2 ∧ y= -point x.re β i) := by
    intro y hy i hi hh
    have hy' := (hp _ hy).re_ne_zero
    have hd := mul_ne_zero ha (pow_ne_zero i hb)
    have hu' := hyp_point ha hb i
    have hu₁ : y.re∈expanded P (pairs P) (ratios P) (fun a b i => a*b^i) :=
      mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hy))
    have hu₂ : x.re*β^i∈expanded P (pairs P) (ratios P) (fun a b i => a*b^i) :=
      expanded_mem hx hβ (by omega)
    have hv : f (x.re*β^i)=a*w^i := by rw [mul_step o ha hb,h₀,h₁]
    by_cases h₁' : h=1
    · obtain ⟨z,hz,he⟩ := mem_image.mp hh
      have hz' := (mem_roots H.frame.pos).mp hz
      rw [h₁',pow_one] at hz'
      rw [hz',mul_one] at he
      exact .inl ((hp _ hy).eq hu' (hf.eq hu₁ hu₂ hy' hd (he.symm.trans hv.symm)))
    rcases hf.sep _ hu₁ _ hu₂ hy' hd (by rw [hv];exact layer_phase H hh) with e|e
    · exact .inl ((hp _ hy).eq hu' e)
    exact .inr ⟨by have := H.frame.pos;omega,(hp _ hy).eq hu'.neg e⟩
  refine ⟨x.re,β,min h 2,k,hp,ha,hb,hn,by have := H.frame.pos;omega,hl,?_,?_,?_⟩
  · intro y hy
    obtain ⟨i,hi,hh⟩ := mem_stack.mp (H.sub (mem_image_of_mem _ hy))
    exact ⟨i,by omega,he y hy i (by omega) hh⟩
  · rwa [←(hp _ hx).eq (hyp_point ha hb 0) (by simp [point_re])]
  obtain ⟨z,hz,hz'⟩ := H.last
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  rcases he _ hy k le_rfl hz' with e|⟨h',e⟩
  · exact .inl (e ▸ hy)
  exact .inr ⟨h',e ▸ hy⟩

end Directions.BandGap.Lift.Drop.Gram.Window
