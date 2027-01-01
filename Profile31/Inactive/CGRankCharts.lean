/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Inactive.CGRankRotations

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The three lattice models and the finite case. -/

namespace ComplexGap

namespace Rank

variable {S : Finset Chart} {U : Finset ℂ} {g z : Chart} {d : ℕ}

def around (g : Chart) : ℂ := -g.2 / (g.1-1)

theorem center_of_bracket (ha : g.1 ≠ 1) (h : ∀ z∈S, bracket g z=0) :
    CommonCenter S (around g) := by
  intro z hz
  have he := h z hz
  unfold bracket at he
  unfold around act
  have hn := sub_ne_zero.mpr ha
  field_simp
  linear_combination he

theorem bracket_of_center {c : ℂ} (hc : CommonCenter S c) (hg : g∈S) (hz : z∈S) :
    bracket g z = 0 := by
  have h := hc _ hg
  have h' := hc _ hz
  unfold act at *
  unfold bracket
  linear_combination (g.1-1)*h' - (z.1-1)*h

def draw (g : Chart) (u t : ℂ) : ℂ := (u*t-g.2)/(g.1-1)

theorem draw_step (ha : g.1≠1) {u : ℂ} (hu : z.1*u≠0) (t : ℂ) :
    act z (draw g u t) = draw g (z.1*u) (t + bracket g z/(z.1*u)) := by
  have hn := sub_ne_zero.mpr ha
  simp only [draw,mul_add,mul_div_cancel₀ _ hu,act,bracket]
  field_simp
  ring

def offset_model (h : Rotations S U) (hg : g∈S) (ha : g.1≠1) :
    Model S (offsets S g U) where
  center := 0
  move t x := x+t
  zero := by funext x;simp
  add := by intro a b;funext x;simp only [Function.comp_apply];abel
  free x _ := fun _ _ he => add_left_cancel he
  cheap := by
    intro t ht
    obtain ⟨⟨z,u⟩,hp,rfl⟩ := mem_image.mp ht
    obtain ⟨hz,hu⟩ := mem_product.mp hp
    exact offset_available h hg hz hu
  labels := U
  draw := draw g
  chart := by
    refine ⟨1,h.one,?_⟩
    intro x y he
    exact mul_left_cancel₀ one_ne_zero
      (sub_left_inj.mp ((div_left_inj₀ (sub_ne_zero.mpr ha)).mp he))
  cover := by
    intro z hz u hu
    have hv := h.mul (h.gen hz) hu
    exact ⟨_,hv,_,mem_image_of_mem _ (show (z,z.1*u)∈S ×ˢ U from
      mem_product.mpr ⟨hz,hv⟩),draw_step ha (h.ne _ hv)⟩

def FiniteCase (S : Finset Chart) := Periodic S ∧ ∃ c : ℂ, CommonCenter S c

def Exceptional (S : Finset Chart) := (∀ z∈S,z.1≠0) ∧
  (Periodic S ∨ ∀ g∈S, ∀ z∈S, bracket g z=0)

/-- Algebraic ranks of the exceptional templates. A rank is attached directly to
a finite set of translations, a finite set of multipliers in the multiplicative
group, or a finite set of rotated offsets. -/
inductive AlgebraicRank (S : Finset Chart) : ℕ → Prop
  | finite (h : FiniteCase S) : AlgebraicRank S 0
  | shift (h : ∀ z∈S,z.1=1) (hn : ∃z∈S,z.2≠0) :
      AlgebraicRank S (rankOf (shifts S))
  | scale (hr : ∀z∈S,z.1≠0) (hc : ∃c, CommonCenter S c) (hn : ∃z∈S,Infinite z.1) :
      AlgebraicRank S (rankOf (scales S))
  | offset (g : Chart) (U : Finset ℂ) (h : Rotations S U) (hg : g∈S) (ha : g.1≠1)
      (hn : ∃ z∈S,bracket g z≠0) :
      AlgebraicRank S (rankOf (offsets S g U))

theorem AlgebraicRank.order (hd : AlgebraicRank S d) :
    (d=0 ∧ FiniteCase S) ∨ HasOrder S d := by
  cases hd with
  | finite h => exact Or.inl ⟨rfl,h⟩
  | shift h hn =>
    obtain ⟨z,hz,hu⟩ := hn
    exact Or.inr (additive_order (shift_model h) (mem_image_of_mem _ hz) hu)
  | scale hr hc hn =>
    obtain ⟨c,hc⟩ := hc
    obtain ⟨z,hz,hu⟩ := hn
    exact Or.inr (model_order (scale_model hr hc) (mem_image_of_mem _ hz)
      (scale_infinite (hr _ hz) hu))
  | offset g U h hg ha hn =>
    obtain ⟨z,hz,hu⟩ := hn
    have hm : bracket g z∈offsets S g U :=
      mem_image.mpr ⟨(z,1),mem_product.mpr ⟨hz,h.one⟩,div_one _⟩
    exact Or.inr (additive_order (offset_model h hg ha) hm hu)

theorem classify (h : Exceptional S) : ∃ d, AlgebraicRank S d := by
  by_cases ht : Periodic S
  · by_cases hf : ∃ c, CommonCenter S c
    · exact ⟨0,.finite ⟨ht,hf⟩⟩
    by_cases hg : ∃ g∈S, g.1≠1
    · obtain ⟨g,hg,ha⟩ := hg
      obtain ⟨U,hU⟩ := exists_rotations ht
      refine ⟨_,.offset g U hU hg ha ?_⟩
      by_contra! hb
      exact hf ⟨_,center_of_bracket ha hb⟩
    push Not at hg
    refine ⟨_,.shift hg ?_⟩
    by_contra! hz
    exact hf ⟨0,fun z h => by simp [act,hz _ h]⟩
  have hb := h.2.resolve_left ht
  have hinf : ∃g∈S, Infinite g.1 := by
    unfold Periodic at ht
    push Not at ht
    exact ht
  obtain ⟨g,hg,ha⟩ := hinf
  exact ⟨_,.scale h.1 ⟨_,center_of_bracket ha.ne_one (hb _ hg)⟩ ⟨g,hg,ha⟩⟩

end Rank

end ComplexGap

end Directions.Critical
