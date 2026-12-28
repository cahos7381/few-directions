module

public import Directions.Conic.WireParity

/-!
# The original direction prefix remains almost completely occupied
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

variable {R T L H W D B₁ : ℕ} {I : Finset ℕ} {a₀ a₁ : ℕ × ℂ}
namespace Local

open LinearBound
variable {h : ℕ} {F : PlaneMap}

theorem Prefix.few (hf : Prefix A P) (hs : A⊆P) (i : ℕ) :
    (holes P i).card≤(holes A i).card+(P \ A).card := by
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro x hx
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  by_cases ha : x∈A
  · apply mem_union_left
    apply mem_filter.mpr
    refine ⟨ha,fun ⟨y,hy⟩ => h ⟨y,hs hy.fst,hs hy.snd,hy.ne,hf.tick_eq hs hy⟩⟩
  exact mem_union_right _ (mem_sdiff.mpr ⟨hx,ha⟩)

theorem Case.most (c : Case P A n k h) (hh : h≤A.card+1) (hi : l+i≤A.card+1) :
    (∑ s∈range l, (holes P (s+i)).card) ≤ 2*(k+1)*n := by
  have hA : Regular A := ⟨c.reg.gen.mono c.sub,c.reg.sep.mono (coe_subset.mpr c.sub)⟩
  have hm : (slopeSet A).card≤A.card+1 :=
    card_image_le.trans (by rwa [←card_lines,c.base])
  have h₀ := slide (fun s => (holes A s).card) hi
  rw [holes_count hA hm] at h₀
  have he := card_sdiff_add_card_eq_card c.sub
  have hv := c.size
  have hu := c.gap
  apply (sum_le_sum fun s _ => c.before.few c.sub (s+i)).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_range]
  by_cases hk : k=0
  · rw [hk] at hu ⊢
    rw [show (P \ A).card=0 by omega]
    omega
  have ha := Nat.mul_le_mul_left k (by omega : l≤n)
  rw [show (P \ A).card=2*k by omega]
  linarith only [ha,h₀,show A.card≤n by omega]

end Local

end Wiring

end Directions
