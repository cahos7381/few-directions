module

public import Addenda.Asymptotics.Steps28Limit

/-!
# Finite obstruction uniform over all real generators

Only crossings with bounded time are tested. The list of generators
may change with the whole finite configuration.
-/

@[expose] public section
noncomputable section

open Finset Filter

namespace Directions.BandGap.Escape28.Clock.Steps

open scoped Topology

variable {α : Type} [Fintype α]
variable {x y : ℕ → ℝ} {l T : ℕ → ℕ} {δ : ℕ → ℝ} {C n : ℕ} {s : ℝ}

structure Patch (C : ℕ) (s : ℝ) (T : ℕ → ℕ) (δ : ℕ → ℝ) (n : ℕ)
    (g : α → ℝ) (x y : ℕ → ℝ) : Prop where
  bound : ∀ i, |x i| ≤ C ∧ |y i| ≤ C*(i+1:ℝ)
  sep : ∀ i < n, ∀ j < n, i ≠ j → s ≤ |x i-x j|+|y i-y j|
  thin : ∀ k ≤ n, ∀ A ⊆ range n, Narrow x y k (T k) (δ k) A
  direct : ∀ i < n, ∀ j < n, x i ≠ x j → |time x y i j| ≤ n → Near g n (time x y i j)
  common : ∀ i < n, ∀ l < n, ∀ j < n, x i ≠ x j → x l ≠ x j →
    |time x y i j| ≤ n → |time x y l j| ≤ n → Near g n (time x y i j - time x y l j)

theorem no_limit {G : ℕ → α → ℝ} {X Y : ℕ → ℕ → ℝ} (hc : 0 < C) (hs : 0 < s)
    (ht : ∀ i, 0 < T i) (hd : ∀ i, 0 < δ i) (hl : Tendsto l atTop atTop)
    (ha : ∀ m, Patch C s T δ (l m) (G m) (X m) (Y m))
    (hx : ∀ i, Tendsto (fun m => X m i) atTop (𝓝 (x i)))
    (hy : ∀ i, Tendsto (fun m => Y m i) atTop (𝓝 (y i))) : False := by
  have hb (i) : |x i| ≤ C ∧ |y i| ≤ C*(i+1:ℝ) :=
    ⟨le_of_tendsto (hx i).abs <| Eventually.of_forall fun m => ((ha m).bound i).1,
      le_of_tendsto (hy i).abs <| Eventually.of_forall fun m => ((ha m).bound i).2⟩
  have hi (i) : ∀ᶠ m in atTop, i < l m := hl.eventually (eventually_gt_atTop i)
  obtain ⟨g,hg⟩ := simultaneous G
  suffices h : Strip x y ∧ Expressed g x y from h.1.impossible h.2
  refine ⟨⟨⟨C,by positivity,hb⟩,⟨s,hs,?_⟩,spread_of_boxes ht hd (fun i => (hb i).2) ?_⟩,?_⟩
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
  have ht' (i j) (hij : x i ≠ x j) :
      Tendsto (fun m => time (X m) (Y m) i j) atTop (𝓝 (time x y i j)) :=
    ((hy i).sub (hy j)).div ((hx i).sub (hx j)) (sub_ne_zero.mpr hij)
  have hu (i j) (hij : x i ≠ x j) : ∀ᶠ m in atTop,
      X m i ≠ X m j ∧ |time (X m) (Y m) i j| ≤ (l m:ℝ) := by
    have hc' : Tendsto (fun m => (l m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hl
    filter_upwards [((hx i).sub (hx j)).eventually_ne (sub_ne_zero.mpr hij),
      (ht' i j hij).abs.eventually_le_const (lt_add_one _),
      hc'.eventually (eventually_ge_atTop (|time x y i j|+1))] with m h₁ h₂ h₃
    exact ⟨sub_ne_zero.mp h₁,h₂.trans h₃⟩
  constructor
  · intro i j hij
    apply hg _ _ _ hl (ht' i j hij)
    filter_upwards [hi i,hi j,hu i j hij] with m h₁ h₂ h₃
    exact (ha m).direct i h₁ j h₂ h₃.1 h₃.2
  intro i k j hij hik
  have hkj : x k ≠ x j := hik ▸ hij
  apply hg _ _ _ hl ((ht' i j hij).sub (ht' k j hkj))
  filter_upwards [hi i,hi k,hi j,hu i j hij,hu k j hkj] with m h₁ h₂ h₃ h₄ h₅
  exact (ha m).common i h₁ k h₂ j h₃ h₄.1 h₅.1 h₄.2 h₅.2

theorem obstruction (α : Type) [Fintype α] (hc : 0 < C) (hs : 0 < s)
    (ht : ∀ i, 0 < T i) (hd : ∀ i, 0 < δ i) :
    ∃ n, ∀ (g : α → ℝ) x y, ¬ Patch C s T δ n g x y := by
  by_contra! hn
  choose G X Y ha using hn
  let S (i : ℕ) : Set (ℝ × ℝ) := Set.Icc (-(C:ℝ)) C ×ˢ
    Set.Icc (-(C*(i+1:ℝ))) (C*(i+1:ℝ))
  let Z (m i : ℕ) := (X m i,Y m i)
  have hz (m i : ℕ) : Z m i ∈ S i :=
    ⟨abs_le.mp ((ha m).bound i).1,abs_le.mp ((ha m).bound i).2⟩
  have hS (i) : IsCompact (S i) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨z,_,l,hl,h⟩ := (isCompact_pi_infinite hS).tendsto_subseq (x := Z) hz
  have hp := tendsto_pi_nhds.mp h
  exact no_limit (G := G ∘ l) (X := X ∘ l) (Y := Y ∘ l) (x := fun i => (z i).1) (y := fun i => (z i).2) hc hs ht hd hl.tendsto_atTop (fun m => ha (l m))
    (fun i => (continuous_fst.tendsto (z i)).comp (hp i)) (fun i => (continuous_snd.tendsto (z i)).comp (hp i))

end Directions.BandGap.Escape28.Clock.Steps
