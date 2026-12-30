module

public import Lift30.Background.Rigidity.Escape28Frame
public import Directions.Conic.LoomOne
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Velocity and intercept sequences in a microscopic slope chart

The horizontal coordinate is the velocity in the projection sweep.
A list of densely occurring velocities stays quantitatively away from any
prescribed finite set. This property is invariant under affine changes.
-/

@[expose] public section
noncomputable section

open Finset Polynomial Filter
open scoped Topology

namespace Directions.BandGap.Escape28.Clock

variable {x y : ℕ → ℝ} {s a b r : ℝ}

/-- Eventually three quarters of the observations are a fixed distance
from any prescribed finite set of velocities. -/
def Dispersed (x : ℕ → ℝ) : Prop :=
  ∀ S : Finset ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N in atTop,
    ∃ A ⊆ range N, 3*N ≤ 4*A.card ∧ ∀ i ∈ A, ∀ u ∈ S, δ ≤ |x i-u|

theorem Dispersed.late (h : Dispersed x) (S : Finset ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ i in atTop, ∀ u ∈ S, δ ≤ |x i-u| := by
  obtain ⟨δ,hd,hh⟩ := h S
  refine ⟨δ,hd,frequently_atTop.mpr (fun m => ?_)⟩
  obtain ⟨n,⟨A,_,ha,he⟩,hn⟩ := (hh.and (eventually_gt_atTop (4*m))).exists
  have hn' : ¬ A ⊆ range m := by
    intro hsub
    have hu := card_le_card hsub
    rw [card_range] at hu
    omega
  obtain ⟨i,hi,hj⟩ := not_subset.mp hn'
  rw [mem_range] at hj
  exact ⟨i,le_of_not_gt hj,he i hi⟩

theorem Dispersed.affine (h : Dispersed x) (a : ℝ) (hr : r ≠ 0) :
    Dispersed (fun i => (x i-a)/r) := by
  intro S
  obtain ⟨δ,hd,hh⟩ := h (S.image fun q => a+r*q)
  refine ⟨δ/|r|,by positivity,?_⟩
  filter_upwards [hh] with m hm
  obtain ⟨A,hn,ha,he⟩ := hm
  refine ⟨A,hn,ha,fun i hi q hq => ?_⟩
  rw [show (x i-a)/r - q = (x i-(a+r*q))/r by field_simp; ring,abs_div]
  exact div_le_div_of_nonneg_right (he _ hi _ (mem_image_of_mem _ hq)) (abs_nonneg _)

def Integral (x y : ℕ → ℝ) : Prop :=
  ∀ i j, x i ≠ x j → ∃ n : ℤ, y i-y j = (n:ℝ)*(x i-x j)

structure Flow (x y : ℕ → ℝ) : Prop where
  bound : ∃ B : ℝ, 0 < B ∧ ∀ i, |x i| ≤ B ∧ |y i| ≤ B*(i+1:ℝ)
  separated : ∃ δ : ℝ, 0 < δ ∧ ∀ i j, i ≠ j → δ ≤ |x i-x j| + |y i-y j|
  spread : Dispersed x
  lattice : Integral x y

theorem Flow.inj (h : Flow x y) : Function.Injective (fun i => (x i,y i)) := by
  intro i j he
  obtain ⟨δ,hd,hs⟩ := h.separated
  obtain ⟨hx,hy⟩ := Prod.mk.inj he
  by_contra hn
  have hh := hs i j hn
  simp [hx,hy] at hh
  exact hd.not_ge hh

theorem Flow.move (h : Flow x y) (a b : ℝ) (hr : r ≠ 0) :
    Flow (fun i => (x i-a)/r) (fun i => (y i-b)/r) := by
  constructor
  · obtain ⟨B,hB,hh⟩ := h.bound
    refine ⟨(B+|a|+|b|)/|r|,by positivity,fun i => ⟨?_,?_⟩⟩
    · rw [abs_div]
      exact div_le_div_of_nonneg_right
        ((abs_sub ..).trans (by linarith [(hh i).1,abs_nonneg b])) (abs_nonneg _)
    rw [abs_div,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    apply (abs_sub ..).trans
    nlinarith [(hh i).2,abs_nonneg a,abs_nonneg b,mul_nonneg (abs_nonneg a)
      (Nat.cast_nonneg (α := ℝ) i),mul_nonneg (abs_nonneg b) (Nat.cast_nonneg (α := ℝ) i)]
  · obtain ⟨δ,hd,hs⟩ := h.separated
    refine ⟨δ/|r|,by positivity,fun i j hij => ?_⟩
    rw [← sub_div,← sub_div,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,
      abs_div,abs_div,← add_div]
    exact div_le_div_of_nonneg_right (hs i j hij) (abs_nonneg _)
  · exact h.spread.affine a hr
  intro i j hne
  obtain ⟨n,hn⟩ := h.lattice i j (fun he => hne (by simp only [he]))
  refine ⟨n,?_⟩
  rw [← sub_div,← sub_div,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,hn,mul_div_assoc]

theorem Flow.escape (h : Flow x y) : Tendsto (fun i => |y i|) atTop atTop := by
  obtain ⟨B,_,hb⟩ := h.bound
  obtain ⟨δ,hd,hs⟩ := h.separated
  apply tendsto_atTop.2
  intro C
  by_contra h
  have hf : ∃ᶠ i in atTop, (x i,y i) ∈ Set.Icc (-B) B ×ˢ Set.Icc (-C) C :=
    (show ∃ᶠ i in atTop, ¬ C ≤ |y i| by simpa only [Filter.Frequently,not_not] using h).mono fun i hi =>
      ⟨abs_le.mp (hb i).1,abs_le.mp (not_le.mp hi).le⟩
  obtain ⟨z,_,φ,hφ,hz⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq' hf
  have h₁ := hz.comp (tendsto_add_atTop_nat 1)
  have ha := continuous_fst.tendsto z
  have hb' := continuous_snd.tendsto z
  have hu := ((ha.comp hz).sub (ha.comp h₁)).abs.add ((hb'.comp hz).sub (hb'.comp h₁)).abs
  have hh := ge_of_tendsto hu (Eventually.of_forall (fun i =>
    hs (φ i) (φ (i+1)) (hφ (Nat.lt_succ_self i)).ne))
  simp at hh
  exact hd.not_ge hh

end Directions.BandGap.Escape28.Clock
