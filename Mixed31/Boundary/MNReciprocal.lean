/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Boundary.MNZone

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed.Neigh

/-! Every new point sees at most D centres after weighting by
the reciprocal old count in each small neighbourhood. -/

open Real
open scoped Pointwise
variable {K : IntermediateField ℚ ℂ} {ρ σ : ℝ} {D c m : ℕ} {A B T : Finset ℂ}
  {u x y t a : ℂ} {S W : Set ℂ}

def centres (A : Finset ℂ) (R : Set ℂ) (t y : ℂ) := A.filter fun x => (y-x)/t∈R

variable (h : Cover K u ρ D c m T)

theorem clique_bound (A : Finset ℂ) (t y : ℂ) (hw : W⊆h.W) (i : Fin D) :
    (∑ x∈(centres A W t y).filter (fun x => h.colour ((y-x)/t)=i),
      1/num A h.S t x) ≤ 1 := by
  let F := (centres A W t y).filter fun x => h.colour ((y-x)/t)=i
  have hh : ∀ x∈F, F ⊆ zone A h.S t x := by
    intro x hx z hz
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨hz,hz''⟩ := mem_filter.mp hz
    refine mem_zone.mpr ⟨hz,?_⟩
    rw [show (z-x)/t=(y-x)/t-(y-z)/t by rw [←sub_div];ring]
    exact h.clique _ (hw (mem_filter.mp hx).2) _ (hw hz'') (hx'.trans hz'.symm)
  by_cases hf : F.Nonempty
  · have hp : (0:ℝ)<F.card := by exact_mod_cast card_pos.mpr hf
    refine le_trans (b:=∑ _x∈F, 1/(F.card:ℝ)) (sum_le_sum fun x hx => ?_) ?_
    · exact one_div_le_one_div_of_le hp (Nat.cast_le.mpr (card_le_card (hh _ hx)))
    rw [sum_const,nsmul_eq_mul,mul_one_div,div_self hp.ne']
  change (∑ x∈F, 1/num A h.S t x)≤1
  rw [not_nonempty_iff_eq_empty.mp hf,sum_empty]
  exact zero_le_one

theorem reciprocal (A : Finset ℂ) (t y : ℂ) (hw : W⊆h.W) :
    (∑ x∈centres A W t y, 1/num A h.S t x) ≤ (D:ℝ) := by
  rw [←sum_fiberwise _ (fun x => h.colour ((y-x)/t))]
  refine (sum_le_sum fun i _ => clique_bound h A t y hw i).trans_eq ?_
  simp

theorem total_ratio (A B : Finset ℂ) (t : ℂ) (hw : W⊆h.W) :
    (∑ x∈A, num B W t x / num A h.S t x) ≤ (D:ℝ)*B.card := by
  calc
    _ = ∑ x∈A, ∑ y∈B, if (y-x)/t∈W then 1/num A h.S t x else 0 := by
      refine sum_congr rfl fun x _ => ?_
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one_div]
      rfl
    _ ≤ _ := by
      rw [sum_comm]
      simp_rw [←sum_filter]
      refine (sum_le_sum fun y _ => reciprocal h A t y hw).trans_eq ?_
      rw [sum_const,nsmul_eq_mul,mul_comm]

theorem wide_gain (A : Finset ℂ) (t : ℂ) :
    (∑ x∈A, (log (num A h.W t x)-log (num A h.S t x))) ≤ (D:ℝ)*A.card := by
  refine le_trans (sum_le_sum fun x hx => ?_) (total_ratio h A A t (W:=h.W) (fun _ hx => hx))
  have hs := num_pos h.zero t hx
  have hw := num_pos (h.wide h.zero) t hx
  rw [←log_div hw.ne' hs.ne']
  exact (log_le_sub_one_of_pos (div_pos hw hs)).trans (sub_le_self _ zero_le_one)

theorem log_gain (ha : A⊆B) (t : ℂ) :
    (∑ x∈A, (log (num B h.S t x)-log (num A h.S t x))) ≤
      (D:ℝ)*((B.card:ℝ)-A.card) := by
  have hu := total_ratio h A (B \ A) t h.wide
  rw [card_sdiff_of_subset ha,Nat.cast_sub (card_le_card ha)] at hu
  refine le_trans (sum_le_sum fun x hx => ?_) hu
  have hs := num_pos h.zero t hx
  have hb := num_pos h.zero t (ha hx)
  rw [←log_div hb.ne' hs.ne']
  refine (log_le_sub_one_of_pos (div_pos hb hs)).trans_eq ?_
  rw [←num_sub ha,add_div,div_self hs.ne',add_sub_cancel_right]

end Directions.Critical.ComplexGap.Mixed.Neigh
