module

public import Lift30.Background.Rigidity.CloseSharpLoops
public import Lift30.Background.Rigidity.CloseSharpEnd

/-!
# The two neighbouring labels incur at most two diagonal losses in total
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

open Turn.Neck Turn.Run


theorem loop_empty (hp : 0<2*k) (hs : S⊆roots (2*k)) (h : s^k≠1) :
    (loops S s).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hx',he⟩ := mem_filter.mp hx
  apply h
  rw [←he,←pow_mul]
  exact (mem_roots hp).mp (hs hx')

theorem loop_pair (hk : 0<k) (hs : S⊆roots (2*k)) (hg : IsPrimitiveRoot g (2*k)) (s : ℂ) :
    (loops S s).card+(loops S (s*g)).card≤2 := by
  by_cases h : s^k=1
  · have hh : (s*g)^k≠1 := by
      rw [mul_pow,h,one_mul]
      exact hg.pow_ne_one_of_pos_of_lt hk.ne' (by omega)
    rw [loop_empty (by omega) hs hh,add_zero]
    exact loop_le_two ..
  rw [loop_empty (by omega) hs h,zero_add]
  exact loop_le_two ..

theorem Pair.pay (f : Pair S r d δ) (hg : IsPrimitiveRoot g (2*r*d))
    (hc : choices S d=forward (g^d) r) :
    ∃ s : ℂ, 2*S.card≤tally S s+tally S (s*g)+d+2 := by
  let s := -(Neck.half δ d)
  have ht : ∀ x∈S, s/x∈S := fun _ hx => f.partner (primitive_step hg f.width f.pos) hc hx
  have h₁ := loop_loss f.border.unit s
  have h₂ := loop_loss f.border.unit (s*g)
  have h₃ := no_misses ht
  have h₄ := (misses_step f.border.unit ht g).trans (f.at_most hg hc)
  have h₅ : (loops S s).card+(loops S (s*g)).card≤2 := by
    have hs := f.sub
    rw [mul_assoc] at hs hg
    exact loop_pair (Nat.mul_pos f.width f.pos) hs hg s
  exact ⟨s,by omega⟩

theorem positive_tally (hu : UnitSet S) (hp : 0<tally S s) : s∈products S := by
  obtain ⟨x,hx⟩ := card_pos.mp hp
  obtain ⟨hm,hy⟩ := mem_filter.mp hx
  exact (mem_products hu).mpr ⟨x,hm,hy⟩

theorem tally_bound (S : Finset ℂ) (s : ℂ) : tally S s≤S.card :=
  card_le_card (filter_subset ..)

end Turn.Rim

end Directions
