/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Grid.GridIdentify
public import Grid31.Grid.GridFormula
public import Mathlib.Data.Int.Interval

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

/-! Statement and assembly of the sharp real-conic result. -/

variable {N : ℕ} {S : Points} {F G : Form ℝ}

theorem Form.disc_scale {c : ℝ} (he : ∀ x y : ℝ, F.val x y = c*G.val x y) :
    F.disc = c^3*G.disc := by
  have h₀ := he 0 0
  have h₁ := he 1 0
  have h₂ := he (-1) 0
  have h₃ := he 0 1
  have h₄ := he 0 (-1)
  have h₅ := he 1 1
  unfold Form.val at h₀ h₁ h₂ h₃ h₄ h₅
  have ha : F.a = c*G.a := by linarith only [h₀,h₁,h₂]
  have hb : F.b = c*G.b := by linarith only [h₀,h₁,h₃,h₅]
  have hc : F.c = c*G.c := by linarith only [h₀,h₃,h₄]
  have hd : F.d = c*G.d := by linarith only [h₁,h₂]
  have he' : F.e = c*G.e := by linarith only [h₃,h₄]
  have hf : F.f = c*G.f := by simpa using h₀
  rw [disc,disc,ha,hb,hc,hd,he',hf]
  ring

theorem Shape.Matches.nonsingular {p : Shape N} (h : p.Matches F) :
    F.disc ≠ 0 := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨b,hb,hf⟩ := p.model_matches
  have hs : ∀ x y : ℝ, F.val x y = (a/b)*p.model.val x y := by
    intro x y
    rw [he,hf,← mul_assoc,div_mul_cancel₀ _ hb]
  rw [Form.disc_scale hs]
  exact mul_ne_zero (pow_ne_zero _ (div_ne_zero ha hb)) p.model_nonsingular

/-- The actual zero set in the lattice square, with both endpoints included. -/
def locus (N : ℕ) (F : Form ℝ) : Points :=
  ((Icc (0:ℤ) (N:ℤ)) ×ˢ (Icc (0:ℤ) (N:ℤ))).filter
    (fun i : ℤ × ℤ => F.val i.1 i.2 = 0)

theorem mem_locus {i : ℤ × ℤ} :
    i ∈ locus N F ↔
    (0 ≤ i.1 ∧ i.1 ≤ (N:ℤ) ∧ 0 ≤ i.2 ∧ i.2 ≤ (N:ℤ)) ∧ F.val i.1 i.2 = 0 := by
  simp only [locus,mem_filter,mem_product,mem_Icc,and_assoc]

theorem locus_inside (N : ℕ) (F : Form ℝ) : Inside N (locus N F) :=
  fun _ h => (mem_locus.mp h).1

theorem locus_on (N : ℕ) (F : Form ℝ) : OnReal F (locus N F) :=
  fun _ h => (mem_locus.mp h).2

theorem locus_contains (hi : Inside N S) (he : OnReal F S) : S ⊆ locus N F :=
  fun i h => mem_locus.mpr ⟨hi i h,he i h⟩

theorem Shape.trace_le {p : Shape N} (he : p.Matches F) : p.trace ⊆ locus N F :=
  locus_contains p.trace_inside (p.on_trace he)

/-- The direct statement of the maximum and all equality cases. -/
structure Sharp (N : ℕ) : Prop where
  upper : ∀ F : Form ℝ, F.disc ≠ 0 → (locus N F).card ≤ 2*count N
  attained : ∃ F : Form ℝ, F.disc ≠ 0 ∧ (locus N F).card = 2*count N
  classify : ∀ F : Form ℝ,
    (F.disc ≠ 0 ∧ (locus N F).card = 2*count N) ↔ ∃ p : Shape N, p.Matches F
  exact_trace : ∀ (F : Form ℝ) (p : Shape N), p.Matches F → locus N F = p.trace

/-- Once the threshold is reached, every sufficiently populated nonsingular
real conic is one of the standard curves, with all its eligible points. -/
def Complete (N : ℕ) : Prop :=
  ∀ F : Form ℝ, F.disc ≠ 0 → ∀ S : Points, Inside N S → OnReal F S →
    2*count N ≤ S.card → ∃ p : Shape N, p.Matches F ∧ p.trace = S

theorem complete_of_inputs (hm : IntegralModel) (hp : NonParabolic) :
    ∀ᶠ N in atTop, Complete N := by
  filter_upwards [hm,hp,few_labels,eventually_ge_atTop 1000]
    with N hmodel hnonpar hf hn F hd T hi he hs
  have hl := count_ge hn
  obtain ⟨G,hb,hg,hdg,ht,c,hc,hval⟩ := hmodel F hd T hi he (by omega)
  have hzero : G.delta = 0 := by
    by_contra hv
    have hur := hnonpar G hb hdg hv T hi ht
    have hus := Nat.pow_le_pow_right (show 0 < T.card by omega) (by decide : 2 ≤ 3)
    have hub := Nat.pow_le_pow_left hs 2
    have hua := count_large hn
    unfold Large at hua
    omega
  obtain ⟨p,haxis,hw⟩ := parabola_witness hzero hdg hg hb hn hf hi ht hs
  have hu := parabola_upper hzero hdg hg hb hn hf hi ht
  exact ⟨p,(Shape.matches_of_witness haxis hw ht hn).scale hc hval,
    p.trace_eq_of_witness hw (hu.antisymm hs)⟩

theorem Complete.upper (h : Complete N) (hd : F.disc ≠ 0) :
    (locus N F).card ≤ 2*count N := by
  rcases le_total (locus N F).card (2*count N) with hh|hh
  · exact hh
  obtain ⟨p,_,he⟩ := h F hd _ (locus_inside N F) (locus_on N F) hh
  exact le_of_eq (he ▸ p.trace_card)

theorem Complete.exact_trace (h : Complete N) {p : Shape N} (he : p.Matches F) :
    locus N F = p.trace := by
  symm
  exact eq_of_subset_of_card_le (Shape.trace_le he) ((h.upper he.nonsingular).trans_eq
    p.trace_card.symm)

theorem Complete.classify (h : Complete N) :
    (F.disc ≠ 0 ∧ (locus N F).card = 2*count N) ↔ ∃ p : Shape N, p.Matches F := by
  constructor
  · rintro ⟨hd,hs⟩
    obtain ⟨p,hp,_⟩ := h F hd _ (locus_inside N F) (locus_on N F) hs.ge
    exact ⟨p,hp⟩
  · rintro ⟨p,hp⟩
    exact ⟨hp.nonsingular,by rw [h.exact_trace hp,p.trace_card]⟩

theorem Complete.sharp (h : Complete N) (hn : 25 ≤ N) : Sharp N := by
  let p := Shape.standard hn
  exact ⟨fun _ hd => h.upper hd,⟨p.model,h.classify.mpr ⟨p,p.model_matches⟩⟩,
    fun _ => h.classify,fun _ _ hp => h.exact_trace hp⟩

theorem sharp_of_inputs (hm : IntegralModel) (hp : NonParabolic) :
    ∀ᶠ N in atTop, Sharp N := by
  filter_upwards [complete_of_inputs hm hp,eventually_ge_atTop 25]
    with N hh hn using hh.sharp hn

end Directions.Grid
