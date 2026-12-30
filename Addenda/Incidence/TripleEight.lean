module

public import Addenda.Incidence.TripleBudget

/-!
# No bounded-order window for a nonsquare axis at an order divisible by eight
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

namespace Triple

open Atoms Frequency

variable {K : ℕ} {i j : Mark} {S T : Finset Mark}

theorem no_window (hh : 0 < h) (he : 8 ∣ h) (hp : p ∈ roots h)
    (hr : A ⊆ roots h) (hs : ∀ y ∈ roots h, y^2 ≠ p) : window A p = ∅ := by
  obtain ⟨k,rfl⟩ := he
  apply filter_eq_empty_iff.mpr
  intro x hx hf
  have ht := (mem_roots hh).mp hp
  have hu := (mem_roots hh).mp (hr hx)
  have hb : p^(4*k) = 1 := by
    have h₁ := congrArg (fun z : ℂ => z^k) (show (x^2)^420 = p^420 from hf)
    change ((x^2)^420)^k = (p^420)^k at h₁
    rw [←pow_mul,←pow_mul,←pow_mul,show 2*(420*k)=8*k*105 by ring,pow_mul,hu,one_pow,
      show 420*k = 8*k*52 + 4*k by ring,pow_add,pow_mul,ht,one_pow,one_mul] at h₁
    exact h₁.symm
  have hk : 0 < 4*k := by omega
  have : NeZero (4*k) := ⟨hk.ne'⟩
  obtain ⟨j,_,hj⟩ := (Apex.edge_root hk).eq_pow_of_pow_eq_one hb
  apply hs _ (Twin.edge_pow hh j)
  rw [show 8*k=2*(4*k) by ring,←pow_mul,mul_comm j,pow_mul,Twin.square_edge hk,hj]

theorem remainder_empty (u : ℂ) : remainder ∅ u = ∅ := by
  apply eq_empty_of_forall_notMem
  intro X hx
  obtain ⟨hs,hc,_⟩ := mem_rem.mp hx
  have := card_le_card hs
  rw [card_empty] at this;omega

theorem Grid.full_eight (g : Grid O (roots h) u h) (he : 8 ∣ h) (ht : 3 ∣ h) :
    3*(remainder (roots h) u).card = 4*h := by
  have hf := g.complete ht (card_roots g.pos)
  rw [no_window g.pos he g.old (Subset.refl _) (fun _ hx => g.pair.axis_ne hx),
    remainder_empty,card_empty,card_empty] at hf
  omega

end Triple

end Trace

end Directions
