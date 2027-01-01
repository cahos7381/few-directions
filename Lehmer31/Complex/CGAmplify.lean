/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGSeed
public import Lehmer31.Complex.CGGrowth
public import Lehmer31.Complex.CGPack

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

/-! One projection extracts translations. A second encodes the
product of these translations and the binary value set. -/

variable {A B : Finset ℂ} {S : Finset Chart} {r s d : ℕ} {q t x : ℂ}

theorem binary_pair (q : ℂ) (hd : 0<d) : 1 < (digits 2 q d).card := by
  have h₀ := digit_zero (by decide : 2≤2) q
  refine one_lt_card.mpr ⟨0,h₀ d,1,?_,zero_ne_one⟩
  cases d with
  | zero => omega
  | succ n => exact mem_two.mpr ⟨0,h₀ n,Or.inr (by simp)⟩

theorem binary_step (hq : Action A r q) (ht : Step A s t) (hx : x∈digits 2 q d) :
    Step A (d*(s+2*r)) (x*t) := by
  induction d generalizing x with
  | zero =>
    rw [digits,mem_singleton] at hx
    rw [hx,Nat.zero_mul,zero_mul]
    exact Step.zero _
  | succ n ih =>
    obtain ⟨y,hy,he⟩ := mem_two.mp hx
    have hu := hq.scale (ih hy)
    rw [Nat.succ_mul]
    rcases he with rfl|rfl
    · rw [mul_assoc]
      exact hu.mono (by omega)
    rw [add_mul,one_mul,mul_assoc]
    exact (ht.add hu).mono (by omega)

theorem multiply_sets (hq : Action A r q) (hm : Moves A s B) (hb : 1<B.card) (hd : 0<d) :
    ∃ T : Finset ℂ, Moves A (6*(d*(s+2*r))) T ∧ T.card=(digits 2 q d).card*B.card := by
  let W := digits 2 q d
  obtain ⟨a,ha,b,hb',u,hu,v,hv,hi⟩ := separate (binary_pair q hd) hb
  let F := fun p : Chart => (a-b)*p.2 + 2*(u-v)*p.1
  refine ⟨(W ×ˢ B).image F,?_,by rw [card_image_of_injOn hi,card_product]⟩
  intro c hc
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
  obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
  have h₁ := (binary_step hq (hm _ hp₂) ha).sub (binary_step hq (hm _ hp₂) hb')
  have h₂ := (binary_step hq (hm _ hu) hp₁).sub (binary_step hq (hm _ hv) hp₁)
  change Step A _ ((a-b)*p.2 + 2*(u-v)*p.1)
  rw [sub_mul,mul_assoc,mul_comm (u-v) p.1,mul_sub p.1]
  exact (h₁.add h₂.twice).mono (by omega)

theorem Active.card (hs : Active S) : 1<S.card := by
  obtain ⟨g,hg,hi⟩ := hs.multiplier
  exact one_lt_card.mpr ⟨g,hg,(1,0),hs.base,fun e => hi.ne_one (congrArg Prod.fst e)⟩

theorem growth_test (hs : Active S) (h : ∀ z∈S, Near A r (act z))
    {g : Chart} (hg : g∈S) (hd : 0<d) (hk : 456*r*d < A.card) :
    (digits 2 g.1 d).card * S.card ≤ 2*A.card := by
  obtain ⟨B,hm,hb⟩ := seed hs h
  have hq : Action A r g.1 := ⟨_,hs.regular g hg,h g hg⟩
  obtain ⟨T,hT,ht⟩ := multiply_sets hq hm (hs.card.trans_le hb) hd
  apply (Nat.mul_le_mul_left _ hb).trans
  rw [← ht]
  exact packing hT (by convert hk using 1; ring)

end ComplexGap

end Directions.Critical
