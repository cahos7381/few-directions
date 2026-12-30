module

public import Addenda.Asymptotics.Burst29Macro

/-!
# A compactness argument for samples from one observer

A third coordinate records rank, used only to test dispersion. The
physical coordinates satisfy a lower bound on the area of each triangle
with the observer at the origin. The ambient physical scale is arbitrary.
-/

@[expose] public section
noncomputable section

open Finset Filter

namespace Directions.BandGap.Escape28.Clock.Focus

open scoped Topology
open Steps

variable {α : Type} [Fintype α]
variable {x y z : ℕ → ℝ} {l T : ℕ → ℕ} {δ : ℕ → ℝ} {C n : ℕ} {s : ℝ}

theorem det_escape (h : ∀ i, |x i| ≤ C) (hs : 0 < s)
    (hd : ∀ i j, i ≠ j → s ≤ |x i*y j-x j*y i|) :
    Tendsto (fun i => |y i|) atTop atTop := by
  apply tendsto_atTop.2
  intro R
  by_contra h'
  have hf : ∃ᶠ i in atTop, (x i,y i) ∈ Set.Icc (-(C:ℝ)) C ×ˢ Set.Icc (-R) R :=
    (show ∃ᶠ i in atTop, ¬ R ≤ |y i| by simpa only [Filter.Frequently,not_not] using h').mono
      fun i hi => ⟨abs_le.mp (h i),abs_le.mp (not_le.mp hi).le⟩
  obtain ⟨u,_,φ,hφ,hz⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq' hf
  have h₁ := hz.comp (tendsto_add_atTop_nat 1)
  have hu := ((((continuous_fst.tendsto u).comp hz).mul ((continuous_snd.tendsto u).comp h₁)).sub
    (((continuous_fst.tendsto u).comp h₁).mul ((continuous_snd.tendsto u).comp hz))).abs
  have hh := ge_of_tendsto hu (Eventually.of_forall (fun i =>
    hd (φ i) (φ (i+1)) (hφ (Nat.lt_succ_self i)).ne))
  simp at hh
  exact hs.not_ge hh

structure View (C : ℕ) (s : ℝ) (T : ℕ → ℕ) (δ : ℕ → ℝ) (n : ℕ)
    (g : α → ℝ) (x y z : ℕ → ℝ) : Prop where
  bound : ∀ i, |x i| ≤ C ∧ |y i| ≤ C*(i+1:ℝ)
  ranks : ∀ i, |z i| ≤ C*(i+1:ℝ)
  sep : ∀ i < n, ∀ j < n, i ≠ j → s ≤ |x i*y j-x j*y i|
  thin : ∀ k ≤ n, ∀ A ⊆ range n, Narrow x z k (T k) (δ k) A
  direct : ∀ i < n, ∀ j < n, x i ≠ x j → |time x y i j| ≤ n → Near g n (time x y i j)
  common : ∀ i < n, ∀ l < n, ∀ j < n, x i ≠ x j → x l ≠ x j →
    |time x y i j| ≤ n → |time x y l j| ≤ n → Near g n (time x y i j - time x y l j)

theorem no_limit {G : ℕ → α → ℝ} {X Y Z : ℕ → ℕ → ℝ} (hc : 0 < C) (hs : 0 < s)
    (ht : ∀ i, 0 < T i) (hd : ∀ i, 0 < δ i) (hl : Tendsto l atTop atTop)
    (ha : ∀ m, View C s T δ (l m) (G m) (X m) (Y m) (Z m))
    (hx : ∀ i, Tendsto (fun m => X m i) atTop (𝓝 (x i)))
    (hz : ∀ i, Tendsto (fun m => Z m i) atTop (𝓝 (z i)))
    (hy : ∀ i, Tendsto (fun m => Y m i) atTop (𝓝 (y i))) : False := by
  have hb (i) : |x i| ≤ C ∧ |y i| ≤ C*(i+1:ℝ) :=
    ⟨le_of_tendsto (hx i).abs <| Eventually.of_forall fun m => ((ha m).bound i).1,
      le_of_tendsto (hy i).abs <| Eventually.of_forall fun m => ((ha m).bound i).2⟩
  have hi (i) : ∀ᶠ m in atTop, i < l m := hl.eventually (eventually_gt_atTop i)
  have hb' (i) : |z i| ≤ C*(i+1:ℝ) :=
    le_of_tendsto (hz i).abs <| Eventually.of_forall fun m => (ha m).ranks i
  have hsep (i j) (hij : i ≠ j) : s ≤ |x i*y j-x j*y i| := by
    apply ge_of_tendsto ((((hx i).mul (hy j)).sub ((hx j).mul (hy i))).abs)
    filter_upwards [hi i,hi j] with m h₁ h₂ using (ha m).sep i h₁ j h₂ hij
  obtain ⟨g,hg⟩ := simultaneous G
  suffices h : ProperStrip x y ∧ Expressed g x y from h.1.impossible h.2
  refine ⟨⟨⟨C,by positivity,hb⟩,?_,det_escape (fun i => (hb i).1) hs hsep,
    spread_of_boxes ht hd hb' ?_⟩,?_⟩
  · intro i j he hf
    by_contra hh
    have hu := hsep i j hh
    rw [he,hf,sub_self,abs_zero] at hu
    exact hs.not_ge hu
  · intro k A hA
    have he : ∀ᶠ m in atTop, ∀ i ∈ A, ∀ j ∈ A,
        |X m i-X m j| < δ k ∧ |Z m i-Z m j| < (T k:ℝ) := by
      refine (eventually_all_finset A).mpr fun i h₁ =>
        (eventually_all_finset A).mpr fun j h₂ => ?_
      obtain ⟨p,q⟩ := hA i h₁ j h₂
      exact (((hx i).sub (hx j)).abs.eventually_lt_const p).and
        (((hz i).sub (hz j)).abs.eventually_lt_const q)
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
    ∃ n, ∀ (g : α → ℝ) x y z, ¬ View C s T δ n g x y z := by
  by_contra! hn
  choose G X Y Z ha using hn
  let U (i : ℕ) := Set.Icc (-(C*(i+1:ℝ))) (C*(i+1:ℝ))
  let S (i : ℕ) : Set (ℝ × ℝ × ℝ) := Set.Icc (-(C:ℝ)) C ×ˢ U i ×ˢ U i
  let W (m i : ℕ) := (X m i,Y m i,Z m i)
  have hw (m i : ℕ) : W m i ∈ S i := ⟨abs_le.mp ((ha m).bound i).1,
    abs_le.mp ((ha m).bound i).2,abs_le.mp ((ha m).ranks i)⟩
  have hS (i) : IsCompact (S i) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨w,_,l,hl,h⟩ := (isCompact_pi_infinite hS).tendsto_subseq (x := W) hw
  have hp := tendsto_pi_nhds.mp h
  have hp' i := (continuous_snd.tendsto (w i)).comp (hp i)
  exact no_limit (G:=G ∘ l) (X:=X ∘ l) (Y:=Y ∘ l) (Z:=Z ∘ l)
    (x:=fun i => (w i).1) (y:=fun i => (w i).2.1) (z:=fun i => (w i).2.2)
    hc hs ht hd hl.tendsto_atTop (fun m => ha (l m))
    (fun i => (continuous_fst.tendsto (w i)).comp (hp i))
    (fun i => (continuous_snd.tendsto (w i).2).comp (hp' i))
    (fun i => (continuous_fst.tendsto (w i).2).comp (hp' i))

end Directions.BandGap.Escape28.Clock.Focus
