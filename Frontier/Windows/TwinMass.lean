/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.DuoGoal

/-!
# Linear size of two intervals along each recurrent row
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*} {P : Flow Ω} {ω : Ω} {i j k x y : ℤ}
  {N T K m C : ℕ}

variable {v : ℤ → ℝ} {a d : ℝ}

def strip (f : ℕ → ℤ) (v : ℤ → ℝ) (a : ℝ) (b n : ℕ) :=
  ((range ((b+1)*n)).filter fun j => v (f j)=a) \
    ((range (b*n)).filter fun j => v (f j)=a)

def bandAt (f : ℕ → ℤ) (v : ℤ → ℝ) (a : ℝ) (b n : ℕ) :=
  (strip f v a b n).image f

theorem mem_bandAt {f : ℕ → ℤ} {b : ℕ} (hi : i ∈ bandAt f v a b m) :
    v i = a ∧ ∃ r, b*m ≤ r ∧ r < (b+1)*m ∧ f r = i := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
  change r ∈ strip f v a b m at hr
  unfold strip at hr
  obtain ⟨ht,hb⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hl,ha⟩ := Finset.mem_filter.mp ht
  exact ⟨ha,r,le_of_not_gt (fun h => hb (mem_filter.mpr ⟨mem_range.mpr h,ha⟩)),
    mem_range.mp hl,rfl⟩

theorem strip_count {f : ℕ → ℤ} {b : ℕ} (hb : 0 < b)
    (hf : Injective f)
    (hh : Tendsto (fun n => (#{i ∈ range n | v (f i)=a}:ℝ) / n) atTop (𝓝 d))
    (hK : 0 < K) (hd : 1/(K:ℝ) < d) :
    ∀ᶠ n in atTop, n ≤ K*(bandAt f v a b n).card := by
  let A (n : ℕ) := (range n).filter fun i => v (f i)=a
  have ha (c : ℕ) (hc : 0 < c) :
      Tendsto (fun n : ℕ => ((A (c*n)).card:ℝ)/n) atTop (𝓝 ((c:ℝ)*d)) := by
    have ht := hh.comp (tendsto_atTop_mono
      (show id ≤ fun n : ℕ => c*n from fun n => Nat.le_mul_of_pos_left n hc) tendsto_id)
    apply (ht.const_mul (c:ℝ)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    change (c:ℝ)*(((A (c*n)).card:ℝ)/(↑(c*n:ℕ):ℝ)) = _
    rw [Nat.cast_mul]
    field_simp
  have hs := (ha (b+1) (Nat.succ_pos _)).sub (ha b hb)
  rw [show (↑(b+1:ℕ):ℝ)*d-b*d = d by push_cast;ring] at hs
  have hp : 0 < (K:ℝ) := by exact_mod_cast hK
  filter_upwards [hs.eventually_const_lt hd,eventually_gt_atTop 0] with n hn hn'
  have hm : A (b*n) ⊆ A ((b+1)*n) :=
    filter_subset_filter _ (range_mono (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  change 1/(K:ℝ) < ((A ((b+1)*n)).card:ℝ)/n - ((A (b*n)).card:ℝ)/n at hn
  rw [←sub_div,div_lt_div_iff₀ hp (by positivity),one_mul,mul_comm] at hn
  rw [bandAt,card_image_of_injective _ hf]
  change n ≤ K*#(A ((b+1)*n) \ A (b*n))
  rw [card_sdiff_of_subset hm]
  exact_mod_cast (show (n:ℝ) ≤ K*↑((A ((b+1)*n)).card - (A (b*n)).card:ℕ) by
    rw [Nat.cast_sub (card_le_card hm)]
    exact hn.le)

end Flow

end Directions.BandGap.Lift.Rank.Wild
