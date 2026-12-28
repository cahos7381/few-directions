module

public import Directions.Reduction.SlabSplit

/-!
# No centered quantile profile obeys the two-sided variational inequalities
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Slab

open scoped Classical Pointwise
variable {m t x q a b d z : ℝ}

open MeasureTheory
variable {μ ν γ α β : Measure ℝ}
variable {f g : ℝ → ℝ}

/-- With the mean translated to zero, the two quantile maps are f and -g.
The cut is at a median. The scale is fixed by the mean distance from it. -/
structure Profile (γ : Measure ℝ) (f g : ℝ → ℝ) : Prop where
  support : Bounded γ
  total : mass γ = 1
  mean : first γ = 0
  fmono : Monotone f
  gmono : Monotone g
  order : 0 ≤ f 0 + g 0
  fend : f 1 ≤ 3 / 2
  gend : g 1 ≤ 3 / 2
  scale : (∫ u in (0 : ℝ)..1, average f g u) = 1

/-- The given upper and lower tails, with lower ranks removed, pass the test. -/
def Passes (γ : Measure ℝ) (f g : ℝ → ℝ) (r : ℝ) : Prop :=
  ∃ p n u : Measure ℝ, IsFiniteMeasure p ∧ IsFiniteMeasure n ∧ IsFiniteMeasure u ∧
    γ = n + p + u ∧ Law p f r ∧ Law n (fun x => -g x) r ∧
    Within p (f r) (3 / 2) ∧ Within n (-3 / 2) (-g r) ∧ Within u (-g r) (f r) ∧
    TestPair γ p n

theorem profile_box (h : Profile γ f g) (hr : 0 ≤ t) (hs : t ≤ 1) :
    f t ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2) ∧ g t ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2) ∧
      0 ≤ average f g t ∧ -g t ≤ f t := by
  have p := (h.fmono hs).trans h.fend
  have n := (h.gmono hs).trans h.gend
  have s := h.order.trans (add_le_add (h.fmono hr) (h.gmono hr))
  exact ⟨⟨by linarith, p⟩, ⟨by linarith, n⟩, div_nonneg s (by norm_num), by linarith⟩

theorem passes_trim (h : Profile γ f g) (hr : 0 ≤ t) (hs : t ≤ 1)
    (hh : Passes γ f g t) : Trim γ f g t := by
  obtain ⟨p, n, u, hp, hn, hu, he, lp, ln, ap, an, au, _⟩ := hh
  exact ⟨p, n, u, hp, hn, hu, he, lp, ln, _, _, (profile_box h hr hs).2.2.2, ap, an, au⟩

theorem passes_whole (h : Profile γ f g) (hh : Passes γ f g 0) :
    ∃ p n : Measure ℝ, IsFiniteMeasure p ∧ IsFiniteMeasure n ∧
      Sides γ f g p n ∧ TestPair γ p n := by
  obtain ⟨p, n, u, hp, hn, hu, he, lp, ln, ap, an, _, test⟩ := hh
  have hm := h.total
  rw [he, mass_add, mass_add, law_mass lp zero_le_one, law_mass ln zero_le_one] at hm
  have hm' : mass u = 0 := by linarith
  have hz := Measure.measure_univ_eq_zero.mp
    ((measureReal_eq_zero_iff (measure_lt_top u Set.univ).ne).mp hm')
  rw [hz, add_zero, add_comm] at he
  refine ⟨p, n, hp, hn, ⟨he, lp, ln, f 0, ap, ?_⟩, test⟩
  exact within_mono an le_rfl (by linarith [h.order])

theorem passes_tests (h : Profile γ f g)
    (hh : ∀ r : ℝ, 1 / 2 ≤ r → r < 1 → Passes γ f g r) :
    Tests γ (average f g) := by
  intro m hm hm'
  have ht : 1 / 2 ≤ 1 - m := by linarith
  have ht' : 1 - m < 1 := by linarith
  obtain ⟨p, n, u, hp, hn, hu, _, lp, ln, ap, an, _, test⟩ := hh (1 - m) ht ht'
  obtain ⟨bp, bn, _⟩ := profile_box h (by linarith) ht'.le
  have pp : mass p = m / 2 := by rw [law_mass lp ht'.le, sub_sub_cancel]
  have pn : mass n = m / 2 := by rw [law_mass ln ht'.le, sub_sub_cancel]
  exact ⟨_, _, bp, bn, rfl, fun _ => tails_cut ap an pp pn test⟩

theorem obstruction [IsFiniteMeasure γ] (h : Profile γ f g)
    (h₀ : Passes γ f g 0) (h₁ : Trim γ f g (7 / 20))
    (h₂ : ∀ r : ℝ, 1 / 2 ≤ r → r < 1 → Passes γ f g r) : False := by
  obtain ⟨p, n, hp, hn, he, test⟩ := passes_whole h h₀
  have lo := cut_lower h.fmono h.gmono h.support h.scale he (by norm_num) (by norm_num)
    h₁ (full_cut h.support h.total he.1 test (by norm_num) (by norm_num))
  have e : average f g 1 ≤ 3 / 2 := by unfold average; linarith [h.fend, h.gend]
  have hi := quantile_gap ((average_mono h.fmono h.gmono).monotoneOn _)
    (profile_box h (by norm_num) (by norm_num)).2.2.1 h.scale
    (tests_cap h.support h.total h.mean e (passes_tests h h₂))
  linarith only [lo, hi]

theorem witness [IsFiniteMeasure γ] (h : Profile γ f g) :
    ∃ r ∈ Set.Ico (0 : ℝ) 1, (r = 0 ∨ r = 7 / 20 ∨ 1 / 2 ≤ r) ∧ ¬Passes γ f g r := by
  by_contra! hh
  exact obstruction h (hh 0 (by norm_num) (.inl rfl))
    (passes_trim h (by norm_num) (by norm_num)
      (hh _ (by norm_num) (.inr (.inl rfl))))
    (fun r hr hr' => hh r ⟨by linarith, hr'⟩ (.inr (.inr hr)))

end Slab

end Directions
