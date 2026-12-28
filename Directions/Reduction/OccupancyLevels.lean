module

public import Directions.Reduction.OccupancyTriangleMass

/-!
# Counting directions of the level sets of a weight
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

variable {w M : ℂ → ℕ} {r t : ℕ}

def layer (V : Finset ℂ) (w : ℂ → ℕ) (t : ℕ) := V.filter fun x => t < w x

theorem layer_sum (V : Finset ℂ) (w : ℂ → ℕ) (r : ℕ) :
    ∑ t∈range r, (layer V w t).card = ∑ x∈V, min (w x) r := by
  have hf (t : ℕ) : (layer V w t).card = ∑ x∈V, if t < w x then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    rfl
  simp_rw [hf]
  rw [sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  rw [sum_boole,Nat.cast_id,show (range r).filter (fun t => t < w x) =
    range (min (w x) r) by ext t;simp [lt_min_iff,and_comm],card_range]

theorem layer_one (hm : capacity V w M) (d : ℂ) (r : ℕ) :
    2*(∑ t∈range r, if d∈codes (layer V w t) then 1 else 0) ≤ min (M d) (2*r) := by
  rw [sum_boole,Nat.cast_id]
  have h : (range r).filter (fun t => d∈codes (layer V w t)) ⊆ range (M d / 2) := by
    intro t ht
    obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_codes.mp (mem_filter.mp ht).2
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨hy,hf⟩ := mem_filter.mp hy
    have := pair_capacity hm hx hy hne
    rw [mem_range]
    omega
  have hh := card_le_card h
  have he := card_filter_le (range r) (fun t => d∈codes (layer V w t))
  rw [card_range] at hh he
  omega

theorem layer_budget (hm : capacity V w M) (r : ℕ) :
    2*(∑ t∈range r, (codes (layer V w t)).card) ≤ ∑ d∈codes V, min (M d) (2*r) := by
  have h := sum_le_sum (s:=codes V) (fun d _ => layer_one hm d r)
  rw [← mul_sum,sum_comm] at h
  refine le_trans ?_ h
  apply le_of_eq
  congr 1
  refine sum_congr rfl (fun t _ => ?_)
  rw [sum_ite_mem,inter_eq_right.mpr (codes_mono (show layer V w t ⊆ V from filter_subset ..)),
    sum_const,smul_eq_mul,mul_one]

/-- The only unweighted input needed below. Ungar's theorem supplies it over the reals. -/
def unweighted (V : Finset ℂ) : Prop :=
  ∀ S ⊆ V, ¬Collinear ℝ (S : Set ℂ) → S.card ≤ (codes S).card + 1

theorem low (hm : capacity V w M) (hu : unweighted V)
    (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hab : a ≠ b) (hac : a ≠ c) (ht : turn a b c ≠ 0)
    (h₁ : w c ≤ w a) (h₂ : w c ≤ w b) :
    2*(∑ x∈V, min (w x) (w c)) ≤ (∑ d∈codes V, min (M d) (2*w c)) + 2*w c := by
  have hf (t : ℕ) (ht' : t ∈ range (w c)) :
      (layer V w t).card ≤ (codes (layer V w t)).card+1 := by
    have hh := mem_range.mp ht'
    apply hu _ (filter_subset ..)
    intro h
    apply ht
    apply (collinear_iff_turn hab hac).mp
    refine h.subset (Set.insert_subset (mem_filter.mpr ⟨ha,hh.trans_le h₁⟩) ?_)
    exact Set.insert_subset (mem_filter.mpr ⟨hb,hh.trans_le h₂⟩)
      (Set.singleton_subset_iff.mpr (mem_filter.mpr ⟨hc,hh⟩))
  have h := sum_le_sum hf
  rw [layer_sum,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one] at h
  have := layer_budget hm (w c)
  omega

end Occupancy
end Directions
