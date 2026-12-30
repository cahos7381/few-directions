module

public import Lift30.Ranks.ScoreLocation

/-! # The sorted rank grid captures the physically weighted particles -/

@[expose] public section
noncomputable section
open Filter Finset Topology MeasureTheory
open Directions.BandGap.Lift Directions.BandGap.Lift.Rank Directions.BandGap.Lift.Rank.Paths

namespace Lift30.Second.Survey

variable {K J : Type*} [TopologicalSpace K] {R : Readout K} {w : World K}
  {u τ : ℤ → ℝ} {C : ℝ} {N : ℕ → ℕ}
  {S : Scene R w u τ J} {P : Packet R w N τ C}

def column (S : Scene R w u τ J) (N : ℕ → ℕ) (n : ℕ) (j : J) (k : ℕ) : ℤ :=
  occupant w (S.tag j) ((k:ℤ)-(5*N n:ℕ))

theorem column_injective (S : Scene R w u τ J) (N : ℕ → ℕ) (n : ℕ) (j : J) :
    Function.Injective (column S N n j) := by
  intro k l he
  have h := occupant_injective w (S.tag j) he
  omega

variable (H : Survey S P)

theorem sorted (n : ℕ) (j : J) :
    Monotone (fun k => PairSignal.position (H.cloud.t n j)
      (H.cloud.pt n (column S N n j k))) := by
  intro k l h
  have hr : rank w (S.tag j) (column S N n j k) ≤ rank w (S.tag j) (column S N n j l) := by
    rw [column,column,rank_occupant,rank_occupant]
    omega
  have ho := div_le_div_of_nonneg_right (S.ordered j _ _ hr) (Nat.cast_nonneg (N n) (α:=ℝ))
  simpa only [PairSignal.position,cloud,sub_div,div_mul_eq_mul_div] using ho

theorem inside (m : ℕ) :
    ∀ᶠ n in atTop, ∀ j, |H.cloud.t n j| < 3/2 →
      ∀ k ≤ 2*(5*N n)+1+m, column S N n j k ∈ H.cloud.window n := by
  filter_upwards [H.time_bounds,P.grows.eventually (eventually_gt_atTop m)]
    with n ht hm
  intro j hj k hk
  have h := occupant_bound w (ht j hj)
    (show (k:ℤ)-(5*N n:ℕ) ∈ Tail.axis (6*N n) by simp only [Tail.axis,mem_Icc];omega)
  change column S N n j k ∈ Tail.axis (12*N n)
  simp only [Tail.axis,mem_Icc,column] at h ⊢
  omega

theorem capture {n : ℕ} {j : J} {i : ℤ} (hj : |H.cloud.t n j| < 3/2)
    (ht : S.tag j ∈ Tail.axis (2*N n)) (hi : i ∈ H.cloud.window n)
    (hpos : |PairSignal.position (H.cloud.t n j) (H.cloud.pt n i)| < 1/2) :
    ∃ k < 2*(5*N n)+1, column S N n j k = i := by
  have hv := P.base.bounded i
  have hb : |H.cloud.t n j*R.velocity w i| ≤ 3/2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans hj.le
  change |u i/(N n:ℝ)-H.cloud.t n j*R.velocity w i| < 1/2 at hpos
  have hx : |u i/(N n:ℝ)| ≤ 2 := by
    linarith only [hpos,hb,abs_sub_abs_le_abs_sub (u i/(N n:ℝ))
      (H.cloud.t n j*R.velocity w i)]
  have hy := H.positions n i hi
  rw [abs_sub_comm] at hy
  have hr : |(i:ℝ)/(N n:ℝ)| ≤ 3 := by
    linarith only [hx,hy,abs_sub_abs_le_abs_sub ((i:ℝ)/(N n:ℝ)) (u i/(N n:ℝ))]
  have hp : (0:ℝ) < N n := Nat.cast_pos.mpr (H.positive n)
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp] at hr
  have hi' : |i| ≤ 3*(N n:ℤ) := by exact_mod_cast hr
  have hd : |rank w (S.tag j) i-i| ≤ |S.tag j| := (flow K).displacement w _ _
  have hj' := abs_le.mpr (mem_Icc.mp ht)
  rw [abs_le] at hi' hd
  have hu : |rank w (S.tag j) i| ≤ (5*N n:ℕ) := by rw [abs_le];omega
  rw [abs_le] at hu
  refine ⟨(rank w (S.tag j) i+(5*N n:ℕ)).toNat,by omega,?_⟩
  rw [column,show (((rank w (S.tag j) i+(5*N n:ℕ)).toNat:ℤ)-(5*N n:ℕ))
    = rank w (S.tag j) i by omega,occupant_rank]

theorem label_count :
    ∀ᶠ n in atTop, ∀ L : Finset J, (∀ j ∈ L, |H.cloud.t n j| < 3/2) →
      (L.card:ℝ) ≤ 5*H.cloud.radius n := by
  filter_upwards [H.time_bounds] with n ht
  intro L hL
  have hh : L.card ≤ (Tail.axis (2*N n)).card :=
    card_le_card_of_injOn S.tag (fun j hj => ht j (hL j hj)) S.inj.injOn
  rw [Tail.size_axis] at hh
  have hp := H.positive n
  change (L.card:ℝ) ≤ 5*(N n:ℝ)
  exact_mod_cast (show L.card ≤ 5*N n by omega)

def grid : SortedGrid H.cloud where
  width := fun n => 2*(5*N n)+1
  particle := column S N
  sorted := H.sorted
  injective := column_injective S N
  inside := H.inside
  captures := H.time_bounds.mono fun _ ht j hj _ hi hp => H.capture hj (ht j hj) hi hp
  label_count := ⟨5,by norm_num,H.label_count⟩
  grows := tendsto_natCast_atTop_atTop.comp P.grows

theorem score_match (B : ℝ) (m : ℕ) :
    ∀ᶠ n in atTop, ∀ j, |H.cloud.t n j| < 3/2 → |H.cloud.c n j| ≤ B →
      ∀ i < H.grid.width n, ∀ a < m,
        R.score B (shift (S.tag j,(i:ℤ)-(5*N n:ℕ)) (P.state n)) a =
          H.grid.rowScore n j (i+a) := by
  filter_upwards [H.time_bounds,P.exact_site,P.grows.eventually (eventually_gt_atTop m)]
    with n ht he hm
  intro j hj hc i hi a ha
  have ht' := ht j hj
  have ht'' : S.tag j ∈ Tail.axis (6*N n) := by
    simp only [Tail.axis,mem_Icc] at ht' ⊢
    omega
  change i < 2*(5*N n)+1 at hi
  have ha' : (i:ℤ)-(5*N n:ℕ)+a ∈ Tail.axis (6*N n) := by
    simp only [Tail.axis,mem_Icc]
    omega
  change |P.c n (S.tag j)| ≤ B at hc
  rw [Readout.score,lifted,z_shift,r_shift,s_shift,add_zero,P.state_r,P.state_s,
    S.live,one_mul,one_mul,he _ ht'' _ ha',P.state_velocity,signal_eq hc,
    show (i:ℤ)-(5*N n:ℕ)+a = ((i+a:ℕ):ℤ)-(5*N n:ℕ) by omega]
  rfl

end Lift30.Second.Survey
