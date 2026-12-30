module

public import Lift30.Background.Rigidity.PrismScale

/-!
# Removing the first label and separating the order into 2rd
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}

structure Pair (S : Finset ℂ) (r d : ℕ) (δ : ℂ) : Prop extends Cut S (2*r*d) δ where
  width : 0<r
  depth : 1<d
  odd : Odd d
  step : IsPrimitiveRoot δ d

theorem Border.normalize (e : Border S N) (hx : x∈S) (ha : x*x∈absent S N)
    (hb : b∈absent S N) (hne : x*x≠b) :
    ∃ r d, N=2*r*d ∧ Pair (shift x⁻¹ S) r d (b/(x*x)) := by
  obtain ⟨ho,hd,hl⟩ := e.ratio ha hb hne
  let d := orderOf (b/(x*x))
  obtain ⟨r,hr⟩ := (Nat.coprime_two_left.mpr ho).mul_dvd_of_dvd_of_dvd
    (even_iff_two_dvd.mp e.even) hl
  have he : N=2*r*d := by rw [hr];unfold d;ring
  have hp : 0<r := by
    by_contra! h
    have := e.pos
    rw [show r=0 by omega,mul_zero,zero_mul] at he
    omega
  have hf := e.scale hx ha hb hne
  rw [he] at hf
  exact ⟨r,d,he,hf,hp,hd,ho,IsPrimitiveRoot.orderOf _⟩

theorem Border.obtain (e : Border S N) :
    ∃ x∈S, ∃ r d δ, N=2*r*d ∧ Pair (shift x⁻¹ S) r d δ := by
  obtain ⟨a,b,hn,hm⟩ := card_eq_two.mp e.two
  have ha : a∈absent S N := by simp [hm]
  have hb : b∈absent S N := by simp [hm]
  obtain ⟨x,hx,rfl⟩ := e.owner ha
  obtain ⟨r,d,hN,f⟩ := e.normalize hx ha hb hn
  exact ⟨x,hx,r,d,_,hN,f⟩

namespace Pair
variable (f : Pair S r d δ)
include f

theorem pos : 0<d := lt_trans Nat.zero_lt_one f.depth

theorem large : 2<2*r*d := by
  have hw := f.width
  have := Nat.mul_le_mul_right d (show 2≤2*r by omega)
  have := f.depth
  omega

theorem hp : 0<2*r*d := lt_trans (by decide) f.large

theorem border : Border S (2*r*d) := cut_border f.large f.toCut

theorem first : 1∈absent S (2*r*d) := cut_gap f.hp f.toCut (mem_insert_self ..)

theorem last : δ∈absent S (2*r*d) := cut_gap f.hp f.toCut (by simp)

theorem anti : -1∈S := f.border.fixed f.first
  (f.border.partner (one_mem_roots f.hp)) (by norm_num)

theorem label (hx : x∈roots (2*r*d)) : x^d∈roots (2*r) := by
  rw [mem_roots (by have := f.width;omega),←pow_mul,mul_comm]
  exact (mem_roots f.hp).mp hx

theorem size_exact : S.card=r*d+1 := by
  have := f.size
  rw [mul_assoc] at this
  omega

end Pair

end Turn.Rim

end Directions
