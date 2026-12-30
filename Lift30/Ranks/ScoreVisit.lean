module

public import Lift30.Ranks.ScorePacket

/-! # Discrete path identities seen along a convergent sequence of roots -/

@[expose] public section
noncomputable section
open Filter Finset Topology MeasureTheory
open Directions.BandGap.Lift Directions.BandGap.Lift.Rank Directions.BandGap.Lift.Rank.Paths
namespace Lift30.Second

theorem shifted_axis {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {t : ℕ → ℤ}
    (ht : ∀ m, t m ∈ Tail.axis (5*N m)) (j : ℤ) :
    ∀ᶠ m in atTop, t m+j ∈ Tail.axis (6*N m) := by
  filter_upwards [hN.eventually (eventually_ge_atTop j.natAbs)] with m hm
  have h := ht m
  simp only [Tail.axis,mem_Icc] at *
  omega

theorem short_time {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {t : ℕ → ℤ}
    (ht : ∀ m, t m ∈ Tail.axis (5*N m)) {τ : ℤ → ℝ} (hτ : Row.Trend τ 1) (j : ℤ) :
    Tendsto (fun m => τ (t m+j)/(N m:ℝ)-τ (t m)/(N m:ℝ)) atTop (𝓝 0) := by
  have hh : Tendsto (fun m => ((τ (t m+j)-τ (t m))-(j:ℝ))/(N m:ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h₁ := hτ.increments hN (B:=5) (r:=t) (Eventually.of_forall ht) 1 (half_pos hε)
    filter_upwards [h₁,hN.eventually (eventually_gt_atTop 0),
      hN.eventually (eventually_ge_atTop j.natAbs)] with m h hm hp
    have he := h j (by simp only [Row.axis,mem_Icc];omega)
    rw [mul_one] at he
    have hpos : (0:ℝ) < N m := by positivity
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hpos]
    exact ((div_le_iff₀ hpos).mpr he).trans_lt (half_lt_self hε)
  have hh' := hh.add ((tendsto_natCast_atTop_atTop.comp hN).const_div_atTop (j:ℝ))
  simpa only [Function.comp_apply,sub_div,sub_add_cancel,add_zero] using hh'

variable {K : Type*} [TopologicalSpace K] {R : Readout K} {w : World K}
  {N : ℕ → ℕ} {τ : ℤ → ℝ} {C : ℝ} {P : Packet R w N τ C}
  {x : Layer K (8*C)}

structure Visit (P : Packet R w N τ C) (x : Layer K (8*C)) where
  φ : ℕ → ℕ
  t : ℕ → ℤ
  a : ℕ → ℤ
  grows : Tendsto φ atTop atTop
  time : ∀ m, t m ∈ Tail.axis (5*N (φ m))
  space : ∀ m, a m ∈ Tail.axis (5*N (φ m))
  tends : Tendsto (fun m => shift (t m,a m) (P.state (φ m))) atTop (𝓝 x)

namespace Visit

variable (V : Visit P x)

def y (m : ℕ) : Layer K (8*C) := shift (V.t m,V.a m) (P.state (V.φ m))
def index (m : ℕ) (i : ℤ) := occupant w (V.t m) (V.a m+i)

theorem limit : Tendsto V.y atTop (𝓝 x) := V.tends

theorem index_eq (m : ℕ) (i : ℤ) : rank w (V.t m) (V.index m i)-V.a m = i := by
  rw [index,rank_occupant,add_sub_cancel_left]

theorem read_vel (m : ℕ) (i : ℤ) :
    R.vel (V.y m) i = R.velocity w (V.index m i) :=
  P.state_velocity _ _ _ _

theorem read_rank (m : ℕ) (j i : ℤ) :
    rank (V.y m) j i = rank w (V.t m+j) (V.index m i)-V.a m := by
  have h := rank_shift (P.state (V.φ m)) (V.t m) (V.a m) j (V.index m i)
  change rank (V.y m) j (rank w (V.t m) (V.index m i)-V.a m) = _ at h
  rwa [V.index_eq] at h

theorem read_swap (m : ℕ) (j i l : ℤ) :
    swap (V.y m) j i l ↔ swap w (V.t m+j) (V.index m i) (V.index m l) := by
  have h := swap_shift (P.state (V.φ m)) (V.t m) (V.a m) j (V.index m i) (V.index m l)
  change swap (V.y m) j (rank w (V.t m) (V.index m i)-V.a m)
    (rank w (V.t m) (V.index m l)-V.a m) ↔ _ at h
  rwa [V.index_eq,V.index_eq] at h

theorem rank_stable (j i : ℤ) : ∀ᶠ m in atTop, rank (V.y m) j i = rank x j i := by
  have h := ((continuous_rank j i).tendsto x).comp V.limit
  rw [nhds_discrete,tendsto_pure] at h
  exact h

theorem swap_stable {j i l : ℤ} (h : swap x j i l) :
    ∀ᶠ m in atTop, swap (V.y m) j i l := by
  filter_upwards [V.rank_stable j i,V.rank_stable j l,V.rank_stable (j+1) i,
    V.rank_stable (j+1) l] with m h₁ h₂ h₃ h₄
  change Flip (rank (V.y m) j) (rank (V.y m) (j+1)) i l
  unfold Flip
  rw [h₁,h₂,h₃,h₄]
  exact h

theorem index_inside (i : ℤ) :
    ∀ᶠ m in atTop, V.index m i ∈ Tail.axis (12*N (V.φ m)) := by
  have hN := P.grows.comp V.grows
  filter_upwards [shifted_axis hN V.space i] with m hm
  have h := occupant_bound w (V.time m) hm
  change occupant w _ _ ∈ _
  simp only [Tail.axis,mem_Icc,Function.comp_apply] at h ⊢
  omega

theorem read_height (j i : ℤ) :
    ∀ᶠ m in atTop, z (V.y m) j (rank (V.y m) j i) =
      P.height (V.φ m) (V.t m+j) (V.index m i) := by
  have hN := P.grows.comp V.grows
  filter_upwards [V.grows.eventually P.exact_height,shifted_axis hN V.time j,
    V.index_inside i] with m hm hj hi
  rw [V.read_rank,y,z_shift,add_sub_cancel]
  exact hm _ hj _ hi

theorem height_limit (j i : ℤ) :
    Tendsto (fun m => P.height (V.φ m) (V.t m+j) (V.index m i)) atTop
      (𝓝 (z x j (rank x j i))) := by
  refine (((continuous_z j (rank x j i)).tendsto x).comp V.limit).congr' ?_
  filter_upwards [V.read_height j i,V.rank_stable j i] with m he hr
  rw [hr] at he
  exact he

include V in
theorem transport (j i : ℤ) : z x j (rank x j i) = lifted x i := by
  have h₀ := V.height_limit 0 i
  simp only [show rank x 0 i = i from (flow _).initial _ _,add_zero] at h₀
  have hv := (V.height_limit j i).sub h₀
  have ht := short_time (P.grows.comp V.grows) V.time P.trend j
  have hz := ht.abs.mul_const C
  rw [abs_zero,zero_mul] at hz
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique hv
  apply squeeze_zero_norm' _ hz
  filter_upwards [V.index_inside i] with m hm
  dsimp only [Packet.height,Function.comp_apply]
  rw [Real.norm_eq_abs,sub_sub_sub_cancel_left,← sub_mul,abs_mul,abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (P.bounded _ _ hm).1 (abs_nonneg _)

end Visit
end Lift30.Second
