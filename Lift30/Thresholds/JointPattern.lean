/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.JointBoundary
/-!
# Exact location of the first failure at any prescribed sequence of boundaries
-/

@[expose] public section
noncomputable section
open Filter
open scoped Classical Topology

namespace Directions.BandGap.Lift.Drop.Joint

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n M t k j q p Q b : ℕ} {x y α : ℝ} {f : ℕ → ℕ}

theorem threshold_two : threshold 2 = 1 := by norm_num [threshold]

theorem threshold_strict (hp : 2≤p) (hpq : p<q) : threshold q < threshold p := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  have h' : (p:ℝ) < q := by exact_mod_cast hpq
  unfold threshold
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem threshold_limit : Tendsto threshold atTop (𝓝 (1/2)) := by
  have h : Tendsto (fun q : ℕ => 1/((q:ℝ)-1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b+1))]
        with q hq
      change b+1 ≤ (q:ℝ) at hq
      linarith)
  have he : Tendsto (fun q : ℕ => (1+1/((q:ℝ)-1))/2) atTop (𝓝 (1/2)) := by
    simpa using (h.const_add 1).div_const 2
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with q hq
  have hp : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hn : (q:ℝ)-1 ≠ 0 := by linarith
  unfold threshold
  field_simp
  ring

theorem two_layer_boundary (h : Five) :
    along (fun t => Prefix t 2) (threshold 2) ∧
    along (fun t => Odd t) (threshold 2) := by
  rw [threshold_two]
  constructor
  · apply diagonal
    intro ε hε
    obtain ⟨y,hy,hy'⟩ := exists_between (max_lt (by norm_num : (1:ℝ)/2 < 1)
      (sub_lt_self 1 hε))
    obtain ⟨hy₀,hy₁⟩ := max_lt_iff.mp hy
    refine ⟨y,⟨hy₀.le,hy'.le⟩,abs_lt.mpr ⟨by linarith,by linarith⟩,?_⟩
    exact fun _ hs hx => prefix_below h hs.tendsto_atTop hx le_rfl
      (by rwa [threshold_two])
  obtain ⟨s,hs,hx⟩ := (first_progression (by decide : 0<2) 1).mpr
    (show (1:ℝ) ∈ Set.Icc _ _ from ⟨min_le_left ..,le_rfl⟩)
  refine ⟨fun i => 1+2*s i,?_,hx,fun i => ⟨s i,by dsimp;omega⟩⟩
  intro i j hij
  dsimp
  have := hs hij
  omega

/-- The first impossible prefix has length q+1. -/
def stops (t q : ℕ) : Prop := Prefix t q ∧ blocked t (q+1)

theorem stops.exact (hs : stops t q) (hq : 1≤q) :
    ∀ p, Prefix t p ↔ p≤q := by
  intro p
  constructor
  · intro hp
    by_contra! hh
    have hu : Prefix t (q+1) :=
      ⟨hp.large,hp.even,fun j hj he => hp.stages _ hj (by omega)⟩
    exact hu.unblocked (by omega) hs.2
  intro hp
  exact ⟨hs.1.large,hs.1.even,fun j hj he => hs.1.stages _ hj (by omega)⟩

theorem along.strengthen {P Q : ℕ → Prop} (hh : along P x)
    (he : ∀ s : ℕ → ℕ, StrictMono s → Tendsto (fun i => Z 2 (s i)) atTop (𝓝 x) →
      ∀ᶠ i in atTop, P (s i) → Q (s i)) : along Q x := by
  obtain ⟨s,hs,hx,hp⟩ := hh
  obtain ⟨i,hi⟩ := eventually_atTop.1 (he s hs hx)
  have hsi : StrictMono (fun j => j+i) := fun _ _ hj => Nat.add_lt_add_right hj i
  exact ⟨_,hs.comp hsi,hx.comp hsi.tendsto_atTop,fun j => hi _ (Nat.le_add_left ..) (hp _)⟩

/-- Either of the two consecutive first-failure positions can be forced. -/
theorem consecutive (h : Five) (hq : 3≤q) :
    along (fun t => stops t q) (threshold q) ∧
    along (fun t => stops t (q-1)) (threshold q) := by
  obtain ⟨ha,hb⟩ := both_at_boundary h hq
  constructor
  · apply ha.strengthen
    intro s hs hx
    filter_upwards [blocked_above h hs.tendsto_atTop hx (q:=q+1) (by omega)
      (threshold_strict (by omega) (by omega))] with i hi
    exact fun hp => ⟨hp,hi⟩
  apply hb.strengthen
  intro s hs hx
  filter_upwards [prefix_below h hs.tendsto_atTop hx (q:=q-1) (by omega)
    (threshold_strict (by omega) (by omega))] with i hi
  exact fun hp => ⟨hi,by rwa [Nat.sub_add_cancel (by omega : 1≤q)]⟩

theorem schedule {P : ℕ → ℕ → Prop} {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 x))
    (hh : ∀ i, along (P i) (a i)) (lower : ℕ → ℕ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun i => Z 2 (s i)) atTop (𝓝 x) ∧
      ∀ i, lower i < s i ∧ P i (s i) := by
  have he : ∀ i l : ℕ, ∃ t, l < t ∧ lower i < t ∧ P i t ∧
      dist (Z 2 t) (a i) < 1/((i:ℝ)+1) := by
    intro i l
    obtain ⟨r,hr,hy,hp⟩ := hh i
    obtain ⟨j,h₁,h₂,h₃⟩ := ((hr.tendsto_atTop.eventually (eventually_gt_atTop l)).and
      ((hr.tendsto_atTop.eventually (eventually_gt_atTop (lower i))).and
        (Metric.tendsto_nhds.mp hy _ (by positivity : 0 < 1/((i:ℝ)+1))))).exists
    exact ⟨r j,h₁,h₂,hp j,h₃⟩
  choose u hu using he
  let s : ℕ → ℕ := Nat.rec (u 0 0) (fun i t => u (i+1) t)
  have hs : ∀ i, lower i < s i ∧ P i (s i) ∧ dist (Z 2 (s i)) (a i) < 1/((i:ℝ)+1) := by
    rintro (_|i)
    · exact (hu 0 0).2
    exact (hu (i+1) (s i)).2
  refine ⟨s,strictMono_nat_of_lt_succ (fun i => (hu (i+1) (s i)).1),?_,
    fun i => ⟨(hs i).1,(hs i).2.1⟩⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (Iio_mem_nhds (half_pos hε)),Metric.tendsto_nhds.mp ha _ (half_pos hε)] with i hi hi'
  have ht := (hs i).2.2.trans hi
  linarith [dist_triangle (Z 2 (s i)) (a i) x]

/-- The order, the side of each boundary and an arbitrary lower growth bound
can all be prescribed. At every index the first failure is exact. -/
theorem arbitrary_pattern (h : Five) (r : ℕ → ℕ) (b : ℕ → Bool) (lower : ℕ → ℕ)
    (hr : ∀ i, 3 ≤ r i) (hx : Tendsto (threshold ∘ r) atTop (𝓝 x)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun i => Z 2 (s i)) atTop (𝓝 x) ∧
      (∀ ε : ℝ, 0<ε → ∀ᶠ i in atTop, ∀ q, 2≤q →
        |Z q (s i) - profile x q| < ε) ∧
      ∀ i, lower i < s i ∧ stops (s i) (if b i then r i else r i - 1) := by
  have he : ∀ i, along (fun t => stops t (if b i then r i else r i - 1))
      ((threshold ∘ r) i) := by
    intro i
    obtain ⟨ha,hb⟩ := consecutive h (hr i)
    cases b i
    · exact hb
    exact ha
  obtain ⟨s,hs,hz,hp⟩ := schedule hx he lower
  exact ⟨s,hs,hz,uniform_along h hs.tendsto_atTop hz,hp⟩

theorem arbitrary_width (h : Five) (r : ℕ → ℕ) (hr : ∀ i, 2≤r i)
    (hr' : Tendsto r atTop atTop) (lower : ℕ → ℕ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun i => Z 2 (s i)) atTop (𝓝 (1/2)) ∧
      ∀ i, lower i < s i ∧ stops (s i) (r i) := by
  have ht : Tendsto (fun i => r i + 1) atTop atTop :=
    tendsto_atTop_mono (f:=r) (fun i => Nat.le_succ _) hr'
  refine schedule (P:=fun i t => stops t (r i)) (threshold_limit.comp ht) ?_ lower
  intro i
  simpa only [Nat.add_sub_cancel,Function.comp_apply] using (consecutive h (show 3 ≤ r i + 1 by
    have := hr i;omega)).2

end Directions.BandGap.Lift.Drop.Joint
