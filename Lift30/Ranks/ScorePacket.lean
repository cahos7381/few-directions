module

public import Lift30.Ranks.ScorePaths
public import Lift30.Flows.RowTrend

/-! # Marked snapshots and their exact values on the sampled square -/

@[expose] public section
noncomputable section
open Filter Finset Topology MeasureTheory
open Directions.BandGap.Lift Directions.BandGap.Lift.Rank Directions.BandGap.Lift.Rank.Paths
namespace Lift30.Second

variable {K : Type*}

def occupant (w : World K) (t a : ℤ) : ℤ := Function.invFun (rank w t) a

theorem rank_occupant (w : World K) (t a : ℤ) : rank w t (occupant w t a) = a :=
  Function.invFun_eq (f:=rank w t) (((flow K).bij w t).surjective a)

theorem occupant_rank (w : World K) (t i : ℤ) : occupant w t (rank w t i) = i :=
  Function.leftInverse_invFun ((flow K).bij w t).injective i

theorem occupant_injective (w : World K) (t : ℤ) : Function.Injective (occupant w t) :=
  Function.LeftInverse.injective (rank_occupant w t)

theorem occupant_bound (w : World K) {t a : ℤ} {m p : ℕ}
    (ht : t ∈ Tail.axis m) (ha : a ∈ Tail.axis p) : occupant w t a ∈ Tail.axis (m+p) := by
  have hd : |rank w t (occupant w t a)-occupant w t a| ≤ |t| :=
    (flow K).displacement w t _
  rw [rank_occupant,abs_le] at hd
  have ht' := abs_le.mpr (mem_Icc.mp ht)
  simp only [Tail.axis,mem_Icc,Nat.cast_add] at ha ⊢
  omega

variable [TopologicalSpace K]

structure Packet (R : Readout K) (w : World K) (N : ℕ → ℕ) (τ : ℤ → ℝ) (C : ℝ) where
  A : ℕ → ℤ → ℝ
  B : ℕ → ℤ → ℝ
  c : ℕ → ℤ → ℝ
  base : Base R w
  grows : Tendsto N atTop atTop
  trend : Row.Trend τ 1
  bounded : ∀ n i, i ∈ Tail.axis (12*N n) → |A n i| ≤ C ∧ |B n i| ≤ C
  tangent : ∀ n j i l, swap w j i l →
    B n i-B n l-τ j/(N n:ℝ)*(A n i-A n l) = (R.velocity w i-R.velocity w l)*c n j

variable {R : Readout K} {w : World K} {N : ℕ → ℕ} {τ : ℤ → ℝ} {C : ℝ}

namespace Packet

variable (P : Packet R w N τ C)

def height (n : ℕ) (j i : ℤ) : ℝ := P.B n i-τ j/(N n:ℝ)*P.A n i

def state (n : ℕ) : Layer K (8*C) :=
  (w.1,fun q => (w.2 q,mark (8*C) (P.height n q.1 (occupant w q.1 q.2))
    (R.activity w q.1) (P.c n q.1)))

theorem state_forget (n : ℕ) : forget (P.state n) = w := rfl

theorem state_r (n : ℕ) (t a : ℤ) :
    r (P.state n) t a = R.activity w t * weight (P.c n t) :=
  mark_r (P.base.binary t) _ _ _

theorem state_s (n : ℕ) (t a : ℤ) :
    s (P.state n) t a = R.activity w t * (weight (P.c n t)*P.c n t) :=
  mark_s (P.base.binary t) _ _ _

theorem state_norm (n : ℕ) (t a : ℤ) :
    r (P.state n) t a + |s (P.state n) t a| = R.activity w t :=
  mark_norm (P.base.binary t) _ _ _

theorem state_nonneg (n : ℕ) (t a : ℤ) : 0 ≤ r (P.state n) t a := by
  rw [P.state_r]
  exact mul_nonneg (by rcases P.base.binary t with h|h <;> simp [h]) (weight_pos _).le

theorem state_velocity (n : ℕ) (j k i : ℤ) :
    R.vel (shift (j,k) (P.state n)) i = R.velocity w (occupant w j (k+i)) := by
  have hs := P.base.spatial j k (occupant w j (k+i))
  rw [rank_occupant,add_sub_cancel_left] at hs
  exact hs

theorem state_activity (n : ℕ) (j k t : ℤ) :
    R.act (shift (j,k) (P.state n)) t = R.activity w (j+t) :=
  P.base.temporal _ _ _

theorem height_edge (n : ℕ) {t i l : ℤ} (h : swap w t i l) :
    P.height n t i-P.height n t l = (R.velocity w i-R.velocity w l)*P.c n t := by
  unfold height
  linarith only [P.tangent n t i l h]

include P in
theorem timing :
    ∀ᶠ n in atTop, ∀ j ∈ Tail.axis (6*N n), |τ j/(N n:ℝ)| ≤ 7 := by
  filter_upwards [P.grows.eventually (eventually_gt_atTop 0),
    P.trend.uniform P.grows 6 (show (0:ℝ) < 1 by norm_num)] with n hn ht
  intro j hj
  have h := ht j hj
  rw [mul_one,one_mul] at h
  have hj' : |(j:ℝ)| ≤ 6*(N n:ℝ) := by
    exact_mod_cast (show |j| ≤ (6:ℤ)*(N n:ℤ) by simpa using abs_le.mpr (mem_Icc.mp hj))
  have hp : (0:ℝ) < N n := by positivity
  rw [abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  linarith only [h,hj',abs_sub_abs_le_abs_sub (τ j) (j:ℝ)]

theorem exact_height :
    ∀ᶠ n in atTop, ∀ j ∈ Tail.axis (6*N n), ∀ i ∈ Tail.axis (12*N n),
      z (P.state n) j (rank w j i) = P.height n j i := by
  filter_upwards [P.timing] with n h
  intro j hj i hi
  obtain ⟨ha,hb⟩ := P.bounded n i hi
  have h₁ : |τ j/(N n:ℝ)*P.A n i| ≤ 7*C := by
    rw [abs_mul]
    exact mul_le_mul (h _ hj) ha (abs_nonneg _) (by norm_num)
  have h₂ : |P.height n j i| ≤ 8*C := by
    unfold height
    exact (abs_sub _ _).trans (by linarith)
  unfold z state
  dsimp only
  rw [occupant_rank]
  exact mark_z h₂ _ _

theorem exact_site :
    ∀ᶠ n in atTop, ∀ j ∈ Tail.axis (6*N n), ∀ a ∈ Tail.axis (6*N n),
      z (P.state n) j a = P.height n j (occupant w j a) := by
  filter_upwards [P.exact_height] with n h
  intro j hj a ha
  have hi := occupant_bound w hj ha
  rw [show 6*N n+6*N n = 12*N n by omega] at hi
  simpa only [rank_occupant] using h j hj _ hi

end Packet
end Lift30.Second
