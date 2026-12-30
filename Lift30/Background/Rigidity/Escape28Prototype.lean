module

public import Lift30.Background.Rigidity.Escape28Flat

/-!
# Compactness converts the integer-clock obstruction to a finite one

At length n, each of the first n width tests is required, and only slopes
of magnitude at most n are tested. Coincident limiting velocities are allowed.
-/

@[expose] public section
noncomputable section

open Finset Filter
open scoped Topology

namespace Directions.BandGap.Escape28.Clock

variable {x y : ℕ → ℝ} {l T : ℕ → ℕ} {δ : ℕ → ℝ} {C n : ℕ} {s : ℝ}

def Approx (n : ℕ) (r : ℝ) := |r| ≤ (n:ℝ) → ∃ z : ℤ, |r-z| ≤ 1/((n:ℝ)+1)

structure Sample (C : ℕ) (s : ℝ) (T : ℕ → ℕ) (δ : ℕ → ℝ) (n : ℕ)
    (x y : ℕ → ℝ) : Prop where
  bound : ∀ i, |x i| ≤ C ∧ |y i| ≤ C*(i+1:ℝ)
  sep : ∀ i < n, ∀ j < n, i ≠ j → s ≤ |x i-x j|+|y i-y j|
  thin : ∀ k ≤ n, ∀ A ⊆ range n, Narrow x y k (T k) (δ k) A
  approx : ∀ i < n, ∀ j < n, x i ≠ x j → Approx n ((y i-y j)/(x i-x j))

theorem integral_limit {r : ℕ → ℝ} {v : ℝ} (hl : Tendsto l atTop atTop)
    (hr : Tendsto r atTop (𝓝 v)) (ha : ∀ᶠ m in atTop, Approx (l m) (r m)) :
    ∃ z : ℤ, v = z := by
  by_cases he : v = ⌊v⌋
  · exact ⟨_,he⟩
  have hf := (Int.floor_le v).lt_of_ne (Ne.symm he)
  have hu := Int.lt_floor_add_one v
  have hg : Tendsto (fun m => (l m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hl
  have hd : Tendsto (fun m => (l m:ℝ)+1) atTop atTop := by
    apply tendsto_atTop_mono _ hg
    intro m
    simp
  have ht : Tendsto (fun m => 1/((l m:ℝ)+1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hd
  have h₁ := (hr.sub ht).eventually_const_lt (show (⌊v⌋:ℝ) < v-0 by simpa only [sub_zero] using hf)
  have h₂ := (hr.add ht).eventually_lt_const (show v+0 < (⌊v⌋:ℝ)+1 by simpa only [add_zero] using hu)
  have h₃ : ∀ᶠ m in atTop, |r m| ≤ (l m:ℝ) :=
    ((hr.abs.eventually_le_const (lt_add_one |v|)).and
      (hg.eventually (eventually_ge_atTop (|v|+1)))).mono fun _ h => h.1.trans h.2
  obtain ⟨m,h,h₁,h₂,h₃⟩ := (ha.and (h₁.and (h₂.and h₃))).exists
  obtain ⟨z,hz⟩ := h h₃
  have hs : (⌊v⌋:ℝ) < z ∧ (z:ℝ) < (⌊v⌋:ℝ)+1 := by
    obtain ⟨p,q⟩ := abs_le.mp hz
    constructor <;> linarith only [h₁,h₂,p,q]
  have : ⌊v⌋ < z ∧ z < ⌊v⌋+1 := by exact_mod_cast hs
  omega

theorem flow_limit {X Y : ℕ → ℕ → ℝ} (hc : 0 < C) (hs : 0 < s)
    (ht : ∀ i, 0 < T i) (hd : ∀ i, 0 < δ i) (hl : Tendsto l atTop atTop)
    (ha : ∀ m, Sample C s T δ (l m) (X m) (Y m))
    (hx : ∀ i, Tendsto (fun m => X m i) atTop (𝓝 (x i)))
    (hy : ∀ i, Tendsto (fun m => Y m i) atTop (𝓝 (y i))) : Flow x y := by
  have hb (i) : |x i| ≤ C ∧ |y i| ≤ C*(i+1:ℝ) :=
    ⟨le_of_tendsto (hx i).abs <| Eventually.of_forall fun m => ((ha m).bound i).1,
      le_of_tendsto (hy i).abs <| Eventually.of_forall fun m => ((ha m).bound i).2⟩
  have hi (i) : ∀ᶠ m in atTop, i < l m := hl.eventually (eventually_gt_atTop i)
  refine ⟨⟨C,by positivity,hb⟩,⟨s,hs,?_⟩,spread_of_boxes ht hd (fun i => (hb i).2) ?_,?_⟩
  · intro i j hij
    apply ge_of_tendsto (((hx i).sub (hx j)).abs.add ((hy i).sub (hy j)).abs)
    filter_upwards [hi i,hi j] with m h₁ h₂ using (ha m).sep i h₁ j h₂ hij
  · intro k A hA
    have he : ∀ᶠ m in atTop, ∀ i ∈ A, ∀ j ∈ A,
        |X m i-X m j| < δ k ∧ |Y m i-Y m j| < (T k:ℝ) := by
      refine (eventually_all_finset A).mpr fun i h₁ =>
        (eventually_all_finset A).mpr fun j h₂ => ?_
      obtain ⟨p,q⟩ := hA i h₁ j h₂
      exact (((hx i).sub (hx j)).abs.eventually_lt_const p).and
        (((hy i).sub (hy j)).abs.eventually_lt_const q)
    obtain ⟨m,hm,hm₁,hm₂⟩ := (he.and ((hi k).and (hi (A.sup id)))).exists
    exact (ha m).thin k hm₁.le A (fun i h => mem_range.mpr <|
      lt_of_le_of_lt (show i ≤ A.sup id from le_sup (f := id) h) hm₂) hm
  intro i j hne
  have h := (hx i).sub (hx j)
  have hn := sub_ne_zero.mpr hne
  have hv : ∀ᶠ m in atTop, Approx (l m) ((Y m i-Y m j)/(X m i-X m j)) := by
    filter_upwards [hi i,hi j,h.eventually_ne hn] with m h₁ h₂ h₃
    exact (ha m).approx i h₁ j h₂ (sub_ne_zero.mp h₃)
  obtain ⟨z,hz⟩ := integral_limit hl (((hy i).sub (hy j)).div h hn) hv
  exact ⟨z,(div_eq_iff hn).mp hz⟩

theorem obstruction (hc : 0 < C) (hs : 0 < s)
    (ht : ∀ i, 0 < T i) (hd : ∀ i, 0 < δ i) :
    ∃ n, ∀ x y, ¬ Sample C s T δ n x y := by
  by_contra! hn
  choose X Y ha using hn
  let S (i : ℕ) : Set (ℝ × ℝ) := Set.Icc (-(C:ℝ)) C ×ˢ
    Set.Icc (-(C*(i+1:ℝ))) (C*(i+1:ℝ))
  let Z (m i : ℕ) := (X m i,Y m i)
  have hz (m i : ℕ) : Z m i ∈ S i :=
    ⟨abs_le.mp ((ha m).bound i).1,abs_le.mp ((ha m).bound i).2⟩
  have hS (i) : IsCompact (S i) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨z,_,l,hl,h⟩ := (isCompact_pi_infinite hS).tendsto_subseq (x := Z) hz
  have hp := tendsto_pi_nhds.mp h
  exact (flow_limit (x := fun i => (z i).1) (y := fun i => (z i).2) hc hs ht hd hl.tendsto_atTop (fun m => ha (l m))
    (fun i => (continuous_fst.tendsto (z i)).comp (hp i)) (fun i => (continuous_snd.tendsto (z i)).comp (hp i))).impossible

end Directions.BandGap.Escape28.Clock
