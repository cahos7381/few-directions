module

public import Lift30.Ranks.ScoreExtension
public import Lift30.Flows.RowCloud

/-! # Uniform index bounds and the geometry of an observed tangent packet -/

@[expose] public section
noncomputable section
open Filter Finset Topology MeasureTheory
open Directions.BandGap.Lift Directions.BandGap.Lift.Rank Directions.BandGap.Lift.Rank.Paths

namespace Lift30.Row

theorem Trend.of_cofinite {u : ℤ → ℝ} {a : ℝ}
    (h : Tendsto (fun i : ℤ => u i/(i:ℝ)) cofinite (𝓝 a)) : Trend u a := by
  have h₁ := (h.mono_left atTop_le_cofinite).comp
    (tendsto_natCast_atTop_atTop (R:=ℤ))
  have h₂ := (h.mono_left atBot_le_cofinite).comp
    (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R:=ℤ)))
  constructor
  · simpa only [Function.comp_def,Int.cast_natCast] using h₁
  · simpa only [Function.comp_def,Int.cast_neg,Int.cast_natCast,div_neg,neg_div] using h₂

theorem Trend.detect {τ : ℤ → ℝ} (h : Trend τ 1) :
    ∀ᶠ m : ℕ in atTop, ∀ j : ℤ, |τ j/(m:ℝ)| < 3/2 → j ∈ Tail.axis (2*m) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h.uniform tendsto_id 1
    (show (0:ℝ) < 1/4 by norm_num))
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop 0] with m hm hp
  intro j hj
  by_contra he
  have h₀ : 2*(m:ℤ) < |j| := by
    rw [← Int.natCast_natAbs]
    simp only [Tail.axis,mem_Icc] at he
    omega
  have ha : j ∈ axis (1*id j.natAbs) := by simp only [axis,mem_Icc,id_eq];omega
  have hh := hM j.natAbs (by rw [← Int.natCast_natAbs] at h₀;omega) j ha
  have h₁ : 2*(m:ℝ) < |(j:ℝ)| := by exact_mod_cast h₀
  have h₂ : (j.natAbs:ℝ) = |(j:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [id_eq,mul_one,h₂] at hh
  have hpos : (0:ℝ) < m := by positivity
  rw [abs_div,abs_of_pos hpos,div_lt_iff₀ hpos] at hj
  rw [abs_sub_comm] at hh
  linarith only [hj,hh,h₁,abs_sub_abs_le_abs_sub (j:ℝ) (τ j)]

theorem Trend.uniform_positions {u : ℤ → ℝ} (hu : Trend u 1)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (A : ℕ) :
    PositionLaw A N (fun n i => u i/(N n:ℝ)) := by
  have h := hu.positions (r:=fun _ => 0) (B:=0) hN
    (Eventually.of_forall (fun n => by simp [axis])) A
  simpa only [zero_add,Int.cast_zero,sub_zero] using h

end Lift30.Row

namespace Lift30.Second

variable {K J : Type*} [TopologicalSpace K]

structure Scene (R : Readout K) (w : World K) (u τ : ℤ → ℝ) (J : Type*) where
  tag : J → ℤ
  inj : Function.Injective tag
  live : ∀ j, R.activity w (tag j) = 1
  complete : ∀ i l, i ≠ l → ∃ j, swap w (tag j) i l
  secant : ∀ j i l, swap w (tag j) i l →
    u i-u l = τ (tag j)*(R.velocity w i-R.velocity w l)
  ordered : ∀ j i l, rank w (tag j) i ≤ rank w (tag j) l →
    u i-τ (tag j)*R.velocity w i ≤ u l-τ (tag j)*R.velocity w l
  trend : Row.Trend u 1

variable {R : Readout K} {w : World K} {N : ℕ → ℕ} {u τ : ℤ → ℝ} {C : ℝ}

/-- The packet starts far enough out for its entire window to be bounded. -/
structure Survey (S : Scene R w u τ J) (P : Packet R w N τ C) : Prop where
  positive : ∀ n, 0 < N n
  positions : ∀ n i, i ∈ Tail.axis (12*N n) →
    |u i/(N n:ℝ)-(i:ℝ)/(N n:ℝ)| ≤ 1

variable {S : Scene R w u τ J} {P : Packet R w N τ C}

namespace Survey
variable (H : Survey S P)

def cloud : PairCloud ℤ J where
  radius := fun n => N n
  pt := fun n i => (u i/(N n:ℝ),R.velocity w i,P.A n i,P.B n i)
  t := fun n j => τ (S.tag j)/(N n:ℝ)
  c := fun n j => P.c n (S.tag j)
  E := fun i l j => swap w (S.tag j) i l
  window := fun n => Tail.axis (12*N n)
  pos := fun n => Nat.cast_pos.mpr (H.positive n)
  complete := S.complete
  reverse := fun _ _ _ h => h.symm
  matching := fun _ _ _ _ h₁ h₂ => (flow K).swap_matching h₁ h₂
  signal := by
    intro n
    apply PairCloud.signal_of_tangent
    · intro i l j h
      rw [← sub_div,S.secant _ _ _ h,div_mul_eq_mul_div]
    · exact fun i l j h => P.tangent _ _ _ _ h

theorem time_bounds :
    ∀ᶠ n in atTop, ∀ j, |H.cloud.t n j| < 3/2 → S.tag j ∈ Tail.axis (2*N n) := by
  filter_upwards [P.grows.eventually P.trend.detect] with n hn
  exact fun j h => hn _ h

theorem window_x (n : ℕ) (i : ℤ) (hi : i ∈ H.cloud.window n) :
    |(H.cloud.pt n i).1| ≤ 13 := by
  have ha : |(i:ℝ)| ≤ 12*(N n:ℝ) := by
    exact_mod_cast (show |i| ≤ 12*(N n:ℤ) by
      simpa using abs_le.mpr (mem_Icc.mp (show i ∈ Tail.axis (12*N n) from hi)))
  have hp : (0:ℝ) < N n := Nat.cast_pos.mpr (H.positive n)
  have hb : |(i:ℝ)/(N n:ℝ)| ≤ 12 := by
    rwa [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  change |u i/(N n:ℝ)| ≤ 13
  linarith only [H.positions n i hi,hb,abs_sub_abs_le_abs_sub (u i/(N n:ℝ)) ((i:ℝ)/N n)]

def ranked : H.cloud.Ranked N where
  index := fun _ => Function.Embedding.refl _
  radius := fun _ => rfl
  grows := P.grows
  window := fun _ => map_refl.symm

theorem compact : H.cloud.CompactWindows := by
  refine H.ranked.compact ⟨Set.Icc (-13:ℝ) 13 ×ˢ Set.Icc (-1:ℝ) 1 ×ˢ
    Set.Icc (-C) C ×ˢ Set.Icc (-C) C,
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)),?_⟩
  intro n i hi
  have h := P.bounded n i hi
  exact ⟨abs_le.mp (H.window_x n i hi),abs_le.mp (P.base.bounded i),abs_le.mp h.1,abs_le.mp h.2⟩

end Survey
end Lift30.Second
