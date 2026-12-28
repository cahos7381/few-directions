module

public import Directions.Occupancy.OccupancyIdentity

/-!
# Adding marks one at a time and preserving the parity gain
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

def quota (P : Finset ℂ) : ℕ := ((lines P).card-P.card)/2

theorem marked_mono (hs : V ⊆ S) : marked V ⊆ marked S := by
  intro x hx
  obtain ⟨hm,hi⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hs hm,interior_mono (convexHull_mono (coe_subset.mpr hs)) hi⟩

theorem step (hg : General P) (hs : S ⊆ P) (ht : V ⊆ S) (hn : 3 ≤ V.card)
    (hv : S.card = V.card + 1) :
    (inner P S).card ≤ (inner P V).card + quota P := by
  have h₁ := identity hg hs (by omega)
  have h₂ := identity hg (ht.trans hs) hn
  have h₃ := debt_mono ht P
  have h₄ := card_le_card (marked_mono ht)
  rw [show S.card-2 = V.card-2+1 by omega,mul_add,mul_add,mul_one,mul_one] at h₁
  unfold quota
  omega

/-- Adding k marks can enclose at most k times the triangle quota in new unmarked points. -/
theorem growth (hg : General P) (hs : S ⊆ P) (ht : V ⊆ S) (hn : 3 ≤ V.card) :
    (inner P S).card ≤ (inner P V).card + (S.card - V.card) * quota P := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hu : S ⊆ V
    · rw [Subset.antisymm hu ht]
      omega
    obtain ⟨x,hx,hx'⟩ := ssubset_iff_of_subset ht |>.mp ⟨ht,hu⟩
    have ha := erase_subset x S
    have hb := subset_erase.mpr ⟨ht,hx'⟩
    have hc := card_le_card hb
    have hd : S.card = (S.erase x).card + 1 := (card_erase_add_one hx).symm
    have he := step hg hs ha (hn.trans hc) hd
    have hf := ih _ (erase_ssubset hx) (ha.trans hs) hb
    rw [show S.card - V.card = (S.erase x).card - V.card + 1 by omega,add_mul,one_mul]
    omega

theorem quota_bound (hg : General P) (hs : V ⊆ P) (hn : 3 ≤ V.card) :
    (inner P V).card ≤ (V.card-2)*quota P := by
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hn
  have hh : (inner P T).card ≤ quota P := by
    have := triangle hg (ht.trans hs) hc
    unfold quota
    omega
  have h := growth hg hs ht hc.ge
  rw [show V.card-2 = V.card-T.card+1 by omega,add_mul,one_mul]
  omega

theorem sharp_quota (hm : 2*(lines P).card + 3 < 3*P.card) : quota P ≤ P.card / 4 - 1 := by
  unfold quota
  omega

end Occupancy
end Directions
