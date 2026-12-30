module

public import Lift30.Background.Rigidity.CloseDepthJump

/-!
# The two omitted products lie on the same parity class of roots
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


def Hop (g : ℂ) (N : ℕ) := ∃ w, (w=Margin.base N ∨ w=(Margin.base N)⁻¹) ∧ (g=w ∨ g=w^2)

theorem hop_of_index (h : ∃ i, 0< i ∧ i≤j ∧
    (g=Margin.base N^i ∨ g=(Margin.base N^i)⁻¹)) (hj : j≤2) : Hop g N := by
  obtain ⟨i,hi,he,h'⟩ := h
  rcases h' with rfl|rfl
  · refine ⟨_,.inl rfl,?_⟩
    rcases (show i=1 ∨ i=2 by omega) with rfl|rfl <;> simp
  refine ⟨_,.inr rfl,?_⟩
  rcases (show i=1 ∨ i=2 by omega) with rfl|rfl <;> simp [inv_pow]

theorem Pair.half (f : Pair S r d δ) (hz : z∈roots (2*r*d))
    (he : z^(r*d)≠1) : z∈products S := by
  by_contra h
  have hx : z∈absent S (2*r*d) := mem_sdiff.mpr ⟨hz,h⟩
  rw [cut_gaps f.large f.toCut,mem_insert,mem_singleton] at hx
  apply he
  rcases hx with rfl|rfl
  · exact one_pow _
  rw [mul_comm r,pow_mul,f.step.pow_eq_one,one_pow]

theorem Pair.hop (f : Pair S r d δ) (hs : s∈products S) (ht : t∈products S)
    (h : Near (products S) s t) : Hop (t/s) (2*r*d) := by
  have hn := f.hp
  have hw := f.width
  have hd := f.depth
  have hl : 4≤2*r*d := by
    rw [mul_assoc];have := Nat.mul_le_mul_right d hw;omega
  have hr := product_in hn f.sub
  have hb := first_root (N:=2*r*d) (by omega)
  have he : (Margin.base (2*r*d))^(r*d)≠1 :=
    (base_prim hn).pow_ne_one_of_pos_of_lt (by positivity) (by rw [mul_assoc] at hn ⊢;omega)
  by_cases ha : s^(r*d)=1
  · apply hop_of_index (j:=1) _ (by omega)
    apply near_index hn hr hs ht h (by omega) (by omega)
    · rw [pow_one]
      exact f.half (mul_mem_roots hn (hr hs) hb) (by rwa [mul_pow,ha,one_mul])
    rw [pow_one]
    exact f.half (mul_mem_roots hn (hr hs) (inv_mem_roots hn hb)) (by
      rwa [mul_pow,ha,one_mul,inv_pow,Ne,inv_eq_one])
  have hb' : Margin.base (2*r*d)^2∈roots (2*r*d) := by
    rw [sq]; exact mul_mem_roots hn hb hb
  have hv : (Margin.base (2*r*d)^2)^(r*d)=1 := by
    rw [←pow_mul,←mul_assoc,(base_prim hn).pow_eq_one]
  apply hop_of_index (j:=2) _ (by omega)
  apply near_index hn hr hs ht h (by omega) (by omega)
  · exact f.half (mul_mem_roots hn (hr hs) hb') (by rwa [mul_pow,hv,mul_one])
  exact f.half (mul_mem_roots hn (hr hs) (inv_mem_roots hn hb')) (by
    rwa [mul_pow,inv_pow,hv,inv_one,mul_one])

end Turn.Rim

end Directions
