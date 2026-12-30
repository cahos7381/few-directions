module

public import Addenda.Counting.Corona28Capacity

/-!
# Sharp examples for every secondary threshold

One endpoint polygon is replaced by a regular half polygon. The first
defective ratio 2−1/(2t−1) occurs at arbitrarily large sizes for every t.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn.Petals Turn.Shapes

variable {P : Finset ℂ} {h b t n : ℕ} {a g x : ℂ}

theorem half_roots (hb : 0<b) :
    roots b ⊆ layer (2*b) 1 ∧ roots b * roots b = roots b := by
  constructor
  · intro z hz
    rw [mem_layer (Nat.mul_pos (by decide : 0<2) hb) one_ne_zero,one_pow,mul_comm 2 b,
      pow_mul,(mem_roots hb).mp hz,one_pow]
  refine Subset.antisymm ?_ (subset_mul_left _ (one_mem_roots hb))
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
  exact mul_mem_roots hb hx hy

theorem secondary_example (ht : 2≤t) (hb : 5≤b) (hg : ‖g‖=1) (hi : Aperiodic g) :
    ∃ P:Finset ℂ, Cut P 1 g (2*b) t ∧ Deep P 1 g (2*b) t ∧
      P.card=(2*t-1)*b ∧ (codes P).card=(4*t-3)*b ∧ classes P=t ∧
      fill (P*P) (2*b)≠P*P ∧ tip P 1 (2*b)=roots b := by
  have hp : 0<b := by omega
  have f : Frame 1 g (2*b) t := ⟨norm_one,hg,hi,by omega,ht⟩
  obtain ⟨hs,he⟩ := half_roots hp
  have h₁ : (t-1)*(2*b)+b=(2*t-1)*b := by
    rw [←mul_assoc,←Nat.succ_mul,Nat.succ_eq_add_one,show (t-1)*2+1=2*t-1 by omega]
  have h₂ : (2*t-2)*(2*b)+b=(4*t-3)*b := by
    rw [←mul_assoc,←Nat.succ_mul,Nat.succ_eq_add_one,show (2*t-2)*2+1=4*t-3 by omega]
  have h₃ : (4*t-3)*b+b=2*((2*t-1)*b) := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,←mul_assoc,show 4*t-3+1=2*(2*t-1) by omega]
  obtain ⟨P,hc,c,hE⟩ := f.choose (n:=(2*t-1)*b) hs
    (by rw [he,card_roots hp,h₂];omega) (by rw [card_roots hp,h₁])
  have hm := c.product_count
  rw [hE,he,card_roots hp,h₂] at hm
  have hd : (P*P).card+5≤2*P.card := by omega
  have hx := codes_eq_square c.unit (by have := codes_le_square c.unit;omega)
  refine ⟨P,c,c.deep_iff.mpr hd,hc,hx.trans hm,c.width,?_,hE⟩
  intro hf
  have hk := c.common.product_exact.mp hf
  rw [c.width,←mul_assoc t 2 b,show t*2=2*t by omega] at hk
  have hz : 2*t*b = (2*t-1)*b+b := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,show 2*t-1+1=2*t by omega]
  omega

theorem sharp_secondary (ht : 2≤t) (N : ℕ) :
    ∃ (P:Finset ℂ) (h:ℕ), N≤P.card ∧ UnitSet P ∧ classes P=t ∧
      (codes P).card+5≤2*P.card ∧ Common P h ∧ fill (P*P) h≠P*P ∧
      (4*t-3)*P.card=(2*t-1)*(codes P).card := by
  obtain ⟨g,hg,hi⟩ := generator
  obtain ⟨P,c,hd,hc,hm,hw,hn,_⟩ := secondary_example ht (by omega : 5≤N+5) hg hi
  have hs := c.deep_iff.mp hd
  have hx := codes_le_square c.unit
  have hl : N+5≤(2*t-1)*(N+5) := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨P,_,by omega,c.unit,hw,by omega,c.common,hn,?_⟩
  rw [hc,hm]
  ring

end Directions.Corona
