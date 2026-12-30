module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# A power of real distance on an infinite velocity sample

Off-diagonal identities suffice. Compactness of one infinite part of
the sample gives strict positivity of the exponent. Three velocities
then exclude any ultrametric target without an assumption on the
value group. The archimedean case continues in LocalEuclidean.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Directions.BandGap.Lift

variable {ι E : Type*} [MetricSpace E]
variable {x : ι → ℝ} {y : ι → E} {c p : ℝ}

def DistancePower (x : ι → ℝ) (y : ι → E) (c p : ℝ) : Prop :=
  ∀ i j : ι, x i ≠ x j → dist (y i) (y j) = c * dist (x i) (x j) ^ p

def CompactTrack (x : ι → ℝ) (y : ι → E) : Prop :=
  ∃ f : ℕ → ι, Function.Injective (x ∘ f) ∧
    ∃ u : ℝ, ∃ v : E, Tendsto (x ∘ f) atTop (𝓝 u) ∧ Tendsto (y ∘ f) atTop (𝓝 v)

theorem compact_track {K : Set (ℝ × E)} (hK : IsCompact K)
    (f : ℕ → ι) (hi : Function.Injective (x ∘ f)) (hf : ∀ i, (x (f i), y (f i)) ∈ K) :
    CompactTrack x y := by
  obtain ⟨z,_,g,hg,ht⟩ := hK.tendsto_subseq (x := fun i => (x (f i), y (f i))) hf
  exact ⟨f ∘ g, hi.comp hg.injective,z.1,z.2,ht.fst_nhds,ht.snd_nhds⟩

theorem compact_track_of_infinite {K : Set (ℝ × E)} (hK : IsCompact K)
    (hinf : (x '' {i | (x i, y i) ∈ K}).Infinite) : CompactTrack x y := by
  let A := x '' {i | (x i, y i) ∈ K}
  let e := Set.Infinite.natEmbedding A hinf
  have hf (n : ℕ) : ∃ i, (x i, y i) ∈ K ∧ x i = (e n : ℝ) := (e n).property
  choose f hmem he using hf
  apply compact_track hK f _ hmem
  intro i j h
  change x (f i) = x (f j) at h
  rw [he,he] at h
  exact e.injective (Subtype.ext h)

theorem CompactTrack.three (h : CompactTrack x y) :
    ∃ i j k : ι, x i < x j ∧ x j < x k := by
  obtain ⟨f,hi,_⟩ := h
  have a : x (f 0) ≠ x (f 1) := hi.ne (by decide)
  have b : x (f 0) ≠ x (f 2) := hi.ne (by decide)
  have d : x (f 1) ≠ x (f 2) := hi.ne (by decide)
  rcases a.lt_or_gt with ha|ha
  · rcases d.lt_or_gt with hd|hd
    · exact ⟨_,_,_,ha,hd⟩
    rcases b.lt_or_gt with hb|hb
    · exact ⟨_,_,_,hb,hd⟩
    exact ⟨_,_,_,hb,ha⟩
  rcases b.lt_or_gt with hb|hb
  · exact ⟨_,_,_,ha,hb⟩
  rcases d.lt_or_gt with hd|hd
  · exact ⟨_,_,_,hd,hb⟩
  exact ⟨_,_,_,hd,ha⟩

theorem DistancePower.positive (h : DistancePower x y c p) (hc : 0 < c)
    (ht : CompactTrack x y) : 0 < p := by
  obtain ⟨f,hi,u,v,hx,hy⟩ := ht
  have hu := hx.dist (hx.comp (tendsto_add_atTop_nat 1))
  have hv := hy.dist (hy.comp (tendsto_add_atTop_nat 1))
  rw [dist_self] at hu hv
  obtain ⟨n,h₁,h₂⟩ := ((hu.eventually_lt_const zero_lt_one).and
    (hv.eventually_lt_const hc)).exists
  have he : x (f n) ≠ x (f (n+1)) := hi.ne (Nat.lt_succ_self n).ne
  change dist (x (f n)) (x (f (n+1))) < 1 at h₁
  change dist (y (f n)) (y (f (n+1))) < c at h₂
  rw [h _ _ he] at h₂
  by_contra! hp
  have hl := Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr he) h₁.le hp
  rw [Real.rpow_zero] at hl
  exact (not_le.mpr h₂) (le_mul_of_one_le_right hc.le hl)

theorem DistancePower.all (h : DistancePower x y c p) (hp : 0 < p) (i j : ι)
    (he : i = j ∨ x i ≠ x j) :
    dist (y i) (y j) = c * dist (x i) (x j) ^ p := by
  rcases he with rfl|hh
  · simp [Real.zero_rpow hp.ne']
  exact h _ _ hh

theorem power_superadd {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 1 < p) :
    a^p + b^p < (a+b)^p := by
  have h₁ := Real.rpow_lt_rpow ha.le (show a < a+b by linarith) (sub_pos.mpr hp)
  have h₂ := Real.rpow_lt_rpow hb.le (show b < a+b by linarith) (sub_pos.mpr hp)
  have he (r : ℝ) (hr : 0 < r) : r^(p-1)*r = r^p := by
    rw [← Real.rpow_add_one hr.ne',sub_add_cancel]
  have hh := add_lt_add (mul_lt_mul_of_pos_right h₁ ha) (mul_lt_mul_of_pos_right h₂ hb)
  rwa [he _ ha,he _ hb,← mul_add,he _ (add_pos ha hb)] at hh

theorem axis_between {u v w : ℝ} (hu : u < v) (hv : v < w) :
    dist u w = dist u v + dist v w := by
  simp only [Real.dist_eq,abs_of_neg (sub_neg.mpr hu),abs_of_neg (sub_neg.mpr hv),
    abs_of_neg (sub_neg.mpr (hu.trans hv))]
  ring

theorem DistancePower.at_most_one (h : DistancePower x y c p) (hc : 0 < c)
    {i j k : ι} (hi : x i < x j) (hj : x j < x k) : p ≤ 1 := by
  by_contra! hp
  have ht := dist_triangle (y i) (y j) (y k)
  rw [h _ _ (hi.trans hj).ne,h _ _ hi.ne,h _ _ hj.ne,axis_between hi hj,← mul_add] at ht
  exact (not_lt.mpr ht) (mul_lt_mul_of_pos_left (power_superadd
    (dist_pos.mpr hi.ne) (dist_pos.mpr hj.ne) hp) hc)

theorem DistancePower.ultra_three (h : DistancePower x y c p) (hc : 0 < c) (hp : 0 < p)
    {i j k : ι} (hi : x i < x j) (hj : x j < x k) :
    max (dist (y i) (y j)) (dist (y j) (y k)) < dist (y i) (y k) := by
  rw [h _ _ (hi.trans hj).ne,h _ _ hi.ne,h _ _ hj.ne,axis_between hi hj]
  have h₁ := dist_pos.mpr hi.ne
  have h₂ := dist_pos.mpr hj.ne
  exact max_lt
    (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow h₁.le (by linarith) hp) hc)
    (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow h₂.le (by linarith) hp) hc)

theorem no_ultrametric_power (h : DistancePower x y c p) (hc : 0 < c)
    (ht : CompactTrack x y)
    (hu : ∀ a b d : E, dist a d ≤ max (dist a b) (dist b d)) : False := by
  obtain ⟨i,j,k,hi,hj⟩ := ht.three
  exact (not_le.mpr (h.ultra_three hc (h.positive hc ht) hi hj)) (hu _ _ _)

end Directions.BandGap.Lift
