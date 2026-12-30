module

public import Addenda.Asymptotics.Escape28Lantern

/-!
# Reading a row from a sequence of finite affine charts

Every finite list of labels is realized simultaneously. The local clock
budget counts actual slope labels with multiplicity under coalescence.
One extra unit of width avoids boundary assumptions.
-/

@[expose] public section
noncomputable section

open Finset Filter
open scoped Classical Topology

namespace Directions.BandGap.Escape28.Clock.Row

variable {α : Type} {R : Row α} {x y : α} {i L : ℕ} {V : Finset α}

def panel (P : Finset ℂ) (L i : ℕ) :=
  (slopeSet P).filter fun s => |s-(i:ℝ)| ≤ (L:ℝ)+1

def data (P : Finset ℂ) (L i : ℕ) := (panel P L i).image wrap

def Converges (R : Row α) (V : Finset α) (p : ℕ → α → ℂ) :=
  ∀ x ∈ V, Tendsto (fun n => (p n x).re) atTop (𝓝 (R.v x)) ∧
    Tendsto (fun n => (p n x).im) atTop (𝓝 (R.u x))

def Approximable (R : Row α) : Prop :=
  ∀ V : Finset α, ↑V ⊆ R.live → ∃ p : ℕ → α → ℂ, R.Converges V p ∧
    (∀ᶠ n in atTop, Set.InjOn (p n) ↑V ∧ General (V.image (p n))) ∧
    ∀ i L : ℕ, ∀ᶠ n in atTop, (panel (V.image (p n)) L i).card ≤ R.lab i L

theorem data_hit {P : Finset ℂ} {a b : ℂ} (ha : a ∈ P) (hb : b ∈ P)
    (he : a.re ≠ b.re)
    (h : |(a.im-b.im)/(a.re-b.re)-i| ≤ (L:ℝ)+1) :
    code (b-a) ∈ data P L i := by
  rcases lt_or_gt_of_ne he with ht|ht
  · refine mem_image.mpr ⟨slope a b,mem_filter.mpr ⟨slope_mem ha hb ht,?_⟩,slope_code ht⟩
    rw [slope_eq ht,← neg_sub a.im,← neg_sub a.re,neg_div_neg_eq]
    exact h
  rw [code_sub_swap]
  refine mem_image.mpr ⟨slope b a,mem_filter.mpr ⟨slope_mem hb ha ht,?_⟩,slope_code ht⟩
  rwa [slope_eq ht]

theorem Converges.read {p : ℕ → α → ℂ} (h : R.Converges V p) (hx : x ∈ V) (hy : y ∈ V)
    (hs : R.ClockEdge L i x y) :
    ∀ᶠ n in atTop, code (p n y-p n x) ∈ data (V.image (p n)) L i := by
  have hu := (h x hx).2.sub (h y hy).2
  have hv := (h x hx).1.sub (h y hy).1
  have he := sub_ne_zero.mpr hs.1
  have ht := ((hu.div hv he).sub_const (i:ℝ)).abs
  have hd : |(R.u x-R.u y)/(R.v x-R.v y)-(i:ℝ)| < (L:ℝ)+1 := by
    apply lt_of_le_of_lt _ (lt_add_one _)
    simpa only [meet,Int.cast_natCast] using hs.2
  filter_upwards [hv.eventually_ne he,ht.eventually (gt_mem_nhds hd)] with n hn hc
  exact data_hit (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) (sub_ne_zero.mp hn) hc.le

theorem Approximable.canRead (h : R.Approximable) : R.CanRead := by
  intro V hv T L
  obtain ⟨p,hp,hg,hc⟩ := h V hv
  have ha (i : ℕ) : ∀ᶠ n in atTop,
      (data (V.image (p n)) L i).card ≤ R.lab i L ∧
      ∀ x ∈ (↑V : Set α), ∀ y ∈ (↑V : Set α), R.ClockEdge L i x y →
        code (p n y-p n x) ∈ data (V.image (p n)) L i := by
    refine (Filter.Eventually.and ((hc i L).mono (fun _ hi => card_image_le.trans hi)) ?_)
    apply (eventually_all_finite V.finite_toSet).mpr
    intro x hx
    apply (eventually_all_finite V.finite_toSet).mpr
    intro y hy
    by_cases he : R.ClockEdge L i x y
    · exact (hp.read hx hy he).mono (fun _ hn _ => hn)
    exact Eventually.of_forall (fun _ hh => (he hh).elim)
  obtain ⟨n,⟨hi,hj⟩,hk⟩ := (hg.and ((eventually_all_finite (range T).finite_toSet).mpr
    (fun i _ => ha i))).exists
  exact ⟨p n,data (V.image (p n)) L,hi,hj,fun i hi => hk i (mem_range.mpr hi)⟩

end Directions.BandGap.Escape28.Clock.Row
