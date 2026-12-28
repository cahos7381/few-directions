module

public import Directions.Conic.PencilRecord

/-!
# Aggregated normalized supports for all slopes and large blocks
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Directions.ViewPencils
open Grid

variable {D : Finset ℝ} {L R : ℕ} {u v w e f g : ℝ}

open Wiring
variable {P : Finset ℂ} {a b c p q x y : ℂ} {K i : ℕ}

def bank (P : Finset ℂ) (L K : ℕ) (u : ℝ) :=
  panel P L K (group (slopeSet P) K u) u

theorem bank_line (P : Finset ℂ) (L : ℕ) (u : ℝ) (l : ℂ) (hk : 0<K) :
    ((bank P L K u).filter (ST.Hit l)).card ≤ K := panel_line _ hk

theorem bank_sum (P : Finset ℂ) (hl : 0<L) (hk : 0<K) (hr : K ≤ R^5) :
    ∑ u ∈ slopeSet P, (bank P L K u).card ≤
      ((slopeSet P).card/K+1)*(64*L^2*(4*L^2+4096)*R^14) := by
  let D := slopeSet P
  let H := range (D.card/K+1)
  have hm : ∀ u ∈ D, group D K u ∈ H := by
    intro u hu
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (rank_lt hu).le))
  rw [←sum_fiberwise_of_maps_to hm (fun u => (bank P L K u).card)]
  calc
    _ ≤ ∑ _i ∈ H, 64*L^2*(4*L^2+4096)*R^14 := by
      apply sum_le_sum
      intro i hi
      refine le_trans ?_ ((panel_sum P L K i (belt D K i)).trans (window_card P i hl hk hr))
      apply sum_le_sum
      intro u hu
      have he := (mem_filter.mp hu).2
      exact le_of_eq (congrArg (fun i => (panel P L K i u).card) he)
    _ = _ := by rw [sum_const,smul_eq_mul,card_range]

theorem bad_supports (P : Finset ℂ) (A : ℕ) (hl : 0<L) (hk : 0<K) (hr : K ≤ R^5) :
    ((slopeSet P).filter fun u => A ≤ (bank P L K u).card).card*A ≤
      ((slopeSet P).card/K+1)*(64*L^2*(4*L^2+4096)*R^14) := by
  let B := (slopeSet P).filter fun u => A ≤ (bank P L K u).card
  change B.card*A ≤ _
  rw [←smul_eq_mul,←sum_const]
  refine le_trans ?_ (bank_sum P hl hk hr)
  refine le_trans (b:=∑ u ∈ B, (bank P L K u).card) ?_ ?_
  · exact sum_le_sum (fun _ hu => (mem_filter.mp hu).2)
  exact sum_le_sum_of_subset (filter_subset ..)

theorem bank_mem
    (hp : Regular P) (ha : a∈P) (hb : b∈P) (hc : c∈P) (ho : p∈P)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) (hap : a≠p) (hbp : b≠p) (hcp : c≠p)
    (hu : tick P a b / K = i) (hv : tick P a c / K = i) (hw : tick P b c / K = i)
    (he : tick P a p / K = i) (hf : tick P b p / K = i) (hg : tick P c p / K = i)
    (h₁ : tick P a b / L = tick P b c / L) (h₂ : tick P a c / L = tick P b c / L) :
    atBase a b p ∈ bank P L K (slope a b) := by
  have hei : group (slopeSet P) K (slope a b)=i := hu
  rw [bank,hei]
  exact atBase_mem hp ha hb ho hab hap hbp (window_mem hp ha hb hc ho hab hac hbc hap hbp hcp
    hu hv hw he hf hg h₁ h₂)

end Directions.ViewPencils
