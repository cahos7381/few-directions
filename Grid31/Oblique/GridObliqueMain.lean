/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Oblique.GridObliqueReal
public import Grid31.Pell.PellEnd

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

/-! The exact maximum and characterization for conics with a nonzero mixed term. -/

namespace Oblique

variable {N : ℕ} {S : Points} {F : Form ℝ}

def Saturated (N : ℕ) : Prop :=
  ∀ F : Form ℝ, F.disc ≠ 0 → F.b ≠ 0 → ∀ S : Points, Inside N S → OnReal F S →
    2*count N-2 ≤ S.card → S.card = 2*count N-2 ∧ ∃ p : Copy N, p.Matches F

structure Sharp (N : ℕ) : Prop where
  upper : ∀ F : Form ℝ, F.disc ≠ 0 → F.b ≠ 0 → (locus N F).card ≤ 2*count N-2
  attained : ∃ F : Form ℝ, F.disc ≠ 0 ∧ F.b ≠ 0 ∧ (locus N F).card = 2*count N-2
  classify : ∀ F : Form ℝ,
    (F.disc ≠ 0 ∧ F.b ≠ 0 ∧ (locus N F).card = 2*count N-2) ↔ ∃ p : Copy N, p.Matches F
  exact_trace : ∀ (F : Form ℝ) (p : Copy N), p.Matches F → locus N F = p.trace
  full : ∀ F : Form ℝ, F.disc ≠ 0 → F.b ≠ 0 → ∀ S : Points, Inside N S → OnReal F S →
    2*count N-2 ≤ S.card → ∃ p : Copy N, p.Matches F ∧ p.trace = S

theorem saturated : ∀ᶠ N in atTop, Saturated N := by
  filter_upwards [integralModel,nonParabolic,few_labels,eventually_ge_atTop 10000]
    with N hmodel hnonpar hf hn F hd hb T hi he hs
  have hc := count_near hn
  have h₅ : 5 ≤ T.card := by omega
  obtain ⟨G,hB,hg,hdg,ht,c,_,hval⟩ := hmodel F hd T hi he h₅
  have hb' : G.b ≠ 0 := by
    intro hh
    have hr : G.real.b = 0 := by simp [Form.real,hh]
    apply hb
    rw [Form.mixed_scale hval,hr,mul_zero]
  have hzero : G.delta = 0 := by
    by_contra hv
    have hur := hnonpar G hB hdg hv T hi ht
    have hus := Nat.pow_le_pow_right (show 0 < T.card by omega) (by decide : 2 ≤ 3)
    have hub := Nat.pow_le_pow_left hs 2
    have hua := near_large hn
    unfold Large at hua
    omega
  obtain ⟨hcard,p,hp⟩ := parabola hzero hdg hb' hg hB hn hf hi ht (by omega)
  exact ⟨by omega,p,Copy.identify hd he h₅ hp⟩

theorem Saturated.sharp (h : Saturated N) (hn : 10000 ≤ N) : Sharp N := by
  have upper (F : Form ℝ) (hd : F.disc ≠ 0) (hb : F.b ≠ 0) :
      (locus N F).card ≤ 2*count N-2 := by
    rcases le_total (locus N F).card (2*count N-2) with hi|hi
    · exact hi
    exact (h F hd hb _ (locus_inside N F) (locus_on N F) hi).1.le
  have same (F : Form ℝ) (p : Copy N) (hp : p.Matches F) : locus N F = p.trace := by
    symm
    exact eq_of_subset_of_card_le (hp.on_trace hn)
      ((upper F hp.valid.1 hp.valid.2).trans_eq (p.trace_card hn).symm)
  have classify (F : Form ℝ) :
      (F.disc ≠ 0 ∧ F.b ≠ 0 ∧ (locus N F).card = 2*count N-2) ↔ ∃ p : Copy N, p.Matches F := by
    constructor
    · rintro ⟨hd,hb,hs⟩
      exact (h F hd hb _ (locus_inside N F) (locus_on N F) hs.ge).2
    · rintro ⟨p,hp⟩
      exact ⟨hp.valid.1,hp.valid.2,by rw [same F p hp,p.trace_card hn]⟩
  let p := Copy.standard N
  refine ⟨upper,⟨p.model,(classify _).mpr ⟨p,p.model_matches⟩⟩,classify,same,?_⟩
  intro F hd hb S hi he hs
  obtain ⟨_,q,hq⟩ := h F hd hb S hi he hs
  refine ⟨q,hq,?_⟩
  rw [← same F q hq]
  exact (eq_of_subset_of_card_le (locus_contains hi he) ((upper F hd hb).trans hs)).symm

end Oblique

theorem grid_oblique_sharp : ∀ᶠ N in atTop, Oblique.Sharp N := by
  filter_upwards [Oblique.saturated,eventually_ge_atTop 10000] with N h hn using h.sharp hn

/-- The exact maximum with a nonzero xy coefficient is two less. -/
theorem grid_oblique_maximum : ∀ᶠ N : ℕ in atTop,
    IsGreatest {n : ℕ | ∃ F : Form ℝ, F.disc ≠ 0 ∧ F.b ≠ 0 ∧ (locus N F).card = n}
      (2*((2*((1+Nat.sqrt (24*N+1))/2)+1)/3)-2) := by
  filter_upwards [grid_oblique_sharp] with N h
  rw [← count_formula]
  refine ⟨h.attained,?_⟩
  rintro n ⟨F,hd,hb,rfl⟩
  exact h.upper F hd hb

/-- All extremizers arise from the same diagonal parabola by translations
and reflections. The second clause gives their full lattice traces. -/
theorem grid_oblique_equality : ∀ᶠ N : ℕ in atTop,
    (∀ G : Form ℝ, (G.disc ≠ 0 ∧ G.b ≠ 0 ∧ (locus N G).card = 2*count N-2) ↔
      ∃ p : Oblique.Copy N, p.Matches G) ∧
    (∀ p : Oblique.Copy N, p.model.disc ≠ 0 ∧ p.model.b ≠ 0 ∧
      locus N p.model = p.trace ∧ p.trace.card = 2*count N-2) := by
  filter_upwards [grid_oblique_sharp,eventually_ge_atTop 10000] with N h hn
  exact ⟨h.classify,fun p => ⟨p.model_matches.valid.1,p.model_matches.valid.2,
    h.exact_trace _ p p.model_matches,p.trace_card hn⟩⟩

theorem grid_oblique_full : ∀ᶠ N : ℕ in atTop, ∀ F : Form ℝ, F.disc ≠ 0 → F.b ≠ 0 →
    ∀ S : Points, Inside N S → OnReal F S → 2*count N-2 ≤ S.card →
    ∃ p : Oblique.Copy N, p.Matches F ∧ p.trace = S := by
  filter_upwards [grid_oblique_sharp] with N h using h.full

end Directions.Grid
