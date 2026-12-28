module

public import Directions.Occupancy.OccupancyLoss

/-!
# An exact count of missing directions and interior points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

theorem identity (hg : General P) (hs : V ⊆ P) (hn : 3 ≤ V.card) :
    debt P V + 2*(inner P V).card + (marked V).card + P.card*(V.card-2) =
      (lines P).card*(V.card-2) := by
  have ha := sum_congr (s₁:=P) (s₂:=P) rfl (fun _ hx => lower_eq hg hs hn hx)
  have hb := sum_congr (s₁:=codes P) (s₂:=codes P) rfl (fun _ hd => price hg hs hn hd)
  rw [both_counts P V hs,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,bonus_total hs] at ha
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,← card_lines] at hb
  unfold debt
  linarith only [ha,hb]

theorem balance (hg : General P) (hs : V ⊆ P) (hn : 3 ≤ V.card) :
    debt P V + 2*(inner P V).card + (marked V).card = (V.card-2)*((lines P).card-P.card) := by
  have h := identity hg hs hn
  rw [mul_comm (V.card-2),Nat.sub_mul _ _ (V.card-2)]
  omega

theorem clean (hs : V ⊆ P \ innerPoints P) : marked V = ∅ := by
  have ht := hs.trans (sdiff_subset (s:=P) (t:=innerPoints P))
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hx,hi⟩ := mem_filter.mp hx
  exact (mem_sdiff.mp (hs hx)).2 (mem_inner.mpr ⟨ht hx,
    interior_mono (convexHull_mono (coe_subset.mpr ht)) hi⟩)

theorem hexagon (hg : General P) (hn : (P \ innerPoints P).card = 6)
    (hm : 2*(lines P).card + 3 < 3*P.card) :
    debt P (P \ innerPoints P) ≤ 4 := by
  have hs := sdiff_subset (s:=P) (t:=innerPoints P)
  have h := identity hg hs (by omega)
  rw [border_inner (card_pos.mp (by omega)) hs Subset.rfl,card_sdiff_of_subset hs,hn] at h
  omega

theorem hex_triangle (hg : General P) (hn : (P \ innerPoints P).card = 6)
    (hm : 2*(lines P).card + 3 < 3*P.card) (hs : V ⊆ P \ innerPoints P) (hv : V.card = 3) :
    P.card ≤ 4*(inner P V).card + 12 ∧ 4*(inner P V).card + 4 ≤ P.card := by
  have ht := sdiff_subset (s:=P) (t:=innerPoints P)
  have h := identity hg ht (by omega)
  have hv' := identity hg (hs.trans ht) hv.ge
  have hh := debt_mono hs P
  rw [border_inner (card_pos.mp (by omega)) ht Subset.rfl,card_sdiff_of_subset ht,hn] at h
  rw [clean hs,card_empty,hv] at hv'
  omega

end Occupancy
end Directions
