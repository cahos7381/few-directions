module

public import Directions.Rotation.Kinetic27Reach

/-!
# Splicing two opposite paths at a common rank
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology


variable {M : Motion} {A B x y a b e W δ : ℝ} {f g : ℝ → ℝ}

def Return (M : Motion) (b e A B y : ℝ) (g : ℝ → ℝ) : Prop :=
  g B = y ∧ Continuous g ∧ (∀ t, g t ∈ Icc (0:ℝ) 1) ∧
    ∀ t ∈ Icc A B, M.gap t (g t) B y ≤ b*(M.clock B-M.clock t)+e

theorem Regular.backward (hr : Regular M a b) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hAB : A < B) (hy : y ∈ Icc (0:ℝ) 1) :
    ∃ g : ℝ → ℝ, Return M b ((a+2)*δ) A B y g := by
  obtain ⟨f,hf,hc,hv,ht⟩ := hr.reverse.travel ha hb hd (neg_lt_neg hAB) hy
  refine ⟨fun s => f (-s),hf,hc.comp continuous_neg,fun t => hv _,fun t h => ?_⟩
  have hh := ht (-t) ⟨neg_le_neg h.2,neg_le_neg h.1⟩
  rw [M.symm]
  simpa only [Motion.reverse,neg_neg,neg_sub_neg] using hh

/-- Complementary end ranks force almost maximal distance. -/
def EndpointCost (M : Motion) (A B W : ℝ) : Prop :=
  ∀ x y : ℝ, x ∈ Icc (0:ℝ) 1 → y ∈ Icc (0:ℝ) 1 →
    1 ≤ M.gap A x B y + |x+y-1| + W

def Deficit (M : Motion) (A B b e W : ℝ) : Prop :=
  b*(M.clock B-M.clock A)+W+3*e < 1

theorem EndpointCost.forward_gap (h : EndpointCost M A B W)
    (hd : Deficit M A B b e W) (he : 0 < e) (hab : A ≤ B) (hf : Reach M b e A B x f) :
    e < |x+f B-1| := by
  have hx : x ∈ Icc (0:ℝ) 1 := hf.1 ▸ hf.2.2.1 A
  have h₁ := h x (f B) hx (hf.2.2.1 _)
  unfold Deficit at hd
  linarith only [hd,h₁,hf.2.2.2 B ⟨hab,le_rfl⟩,he]

theorem EndpointCost.backward_gap (h : EndpointCost M A B W)
    (hd : Deficit M A B b e W) (he : 0 < e) (hab : A ≤ B) (hg : Return M b e A B y g) :
    e < |g A+y-1| := by
  have hy : y ∈ Icc (0:ℝ) 1 := hg.1 ▸ hg.2.2.1 B
  have h₁ := h (g A) y (hg.2.2.1 _) hy
  unfold Deficit at hd
  linarith only [hd,h₁,hg.2.2.2 A ⟨le_rfl,hab⟩,he]

theorem EndpointCost.no_meeting (h : EndpointCost M A B W)
    (hd : Deficit M A B b e W) (hf : Reach M b e A B x f) (hg : Return M b e A B y g)
    (hxy : |x+y-1| ≤ e) {t : ℝ} (ht : t ∈ Icc A B) : f t ≠ g t := by
  intro he
  have hx : x ∈ Icc (0:ℝ) 1 := hf.1 ▸ hf.2.2.1 A
  have hy : y ∈ Icc (0:ℝ) 1 := hg.1 ▸ hg.2.2.1 B
  have hu := hf.2.2.2 t ht
  rw [he] at hu
  unfold Deficit at hd
  linarith only [h x y hx hy,M.triangle A x t (g t) B y,hu,hg.2.2.2 t ht,hxy,hd]

theorem EndpointCost.order (h : EndpointCost M A B W)
    (hd : Deficit M A B b e W) (hab : A ≤ B) (hf : Reach M b e A B x f)
    (hg : Return M b e A B y g) (hxy : |x+y-1| ≤ e) : x < g A ↔ f B < y := by
  have hp {t : ℝ} (ht : t ∈ Icc A B) := h.no_meeting hd hf hg hxy ht
  have hc := hf.2.1.sub hg.2.1
  constructor
  · intro hx
    by_contra! hy
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab hc.continuousOn
      (show (0:ℝ) ∈ Icc (f A-g A) (f B-g B) from
        ⟨sub_nonpos.mpr (hf.1.le.trans hx.le),sub_nonneg.mpr (hg.1.le.trans hy)⟩)
    exact hp ht (sub_eq_zero.mp he)
  intro hy
  by_contra! hx
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hab hc.continuousOn
    (show (0:ℝ) ∈ Icc (f B-g B) (f A-g A) from
      ⟨sub_nonpos.mpr (hy.le.trans hg.1.ge),sub_nonneg.mpr (hx.trans hf.1.ge)⟩)
  exact hp ht (sub_eq_zero.mp he)

theorem EndpointCost.propagate (h : EndpointCost M A B W)
    (hd : Deficit M A B b e W) (he : 0 < e) (hab : A ≤ B) (hf : Reach M b e A B x f)
    (hg : Return M b e A B (1-x) g) {p : ℝ → ℝ} (hp : Reach M b e A B y p)
    (hxy : |y-x| ≤ e) (hx : f B < 1-x) : p B < 1-y := by
  have hu := (h.order hd hab hf hg (by rw [show x+(1-x)-1 = 0 by ring,abs_zero]; exact he.le)).mpr hx
  have hu' := h.backward_gap hd he hab hg
  have h₁ : x+e < g A := by
    rw [abs_of_pos (show 0 < g A+(1-x)-1 by linarith only [hu])] at hu'
    linarith only [hu']
  have h₂ := (h.order hd hab hp hg (by rwa [show y+(1-x)-1=y-x by ring])).mp
    (by linarith only [(abs_le.mp hxy).2,h₁])
  have h₃ := h.forward_gap hd he hab hp
  rcases lt_abs.mp h₃ with h₃|h₃ <;> linarith only [h₂,h₃,(abs_le.mp hxy).2,he]

end Directions.Kinetic
