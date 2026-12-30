module

public import Addenda.Limits.TransferLists

/-!
# The possible ratios of parallel complex edges form a finite algebraic set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Transfer

open scoped Classical
open Filter Gauge Parcel Atlas Scale
variable {ι : Type} [Fintype ι] {x y : ι → ℂ} {w g : ℕ → ι → ℂ}
  {i j k l o : ι} {t : ℕ → ℂ}
variable (e : Ultra ≃+* ℂ)

omit [Fintype ι] in
theorem represents_bracket {i j k l : ι} (w g : ℕ → ι → ℂ) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), bracket (w n) (g n) i j k l=0 →
      bracket (carry e w) (carry e g) i j k l=0 := by
  by_cases hz : bracket (carry e w) (carry e g) i j k l=0
  · exact Eventually.of_forall fun _ _ => hz
  rw [←carry_bracket,←eval_zero e] at hz
  exact ((eval_ne_iff e).mp hz).mono fun _ hn h => False.elim (hn h)

theorem carry_respects (w g : ℕ → ι → ℂ) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      preserves univ (w n) (g n) (carry e w) (carry e g) := by
  have he : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ i j k l : ι,
      bracket (w n) (g n) i j k l=0 → bracket (carry e w) (carry e g) i j k l=0 := by
    simp only [eventually_all]
    exact fun _ _ _ _ => represents_bracket e w g
  exact he.mono fun _ hn i _ j _ k _ l _ _ _ => hn i j k l

theorem carry_sample (h : ∀ n, sample (w n) (g n)) :
    sample (carry e w) (carry e g) := by
  have hp := carry_proper e fun n => (h n).1
  refine ⟨hp,carry_spans e h,?_⟩
  obtain ⟨n,hn⟩ := (carry_respects e w g).exists
  have ht := hn.card hp.sep
  have hh := (h n).2.2
  unfold short at *
  omega

theorem carry_ratios (h : ∀ n, t n∈ratios i j k l) :
    eval e t∈ratios i j k l := by
  unfold ratios at h
  simp only [Set.mem_ofPred_eq] at h
  choose w g hg using h
  exact ⟨_,_,carry_sample e (fun n => (hg n).1),carry_ratio e (fun n => (hg n).2)⟩

theorem ratios_finite (i j : ι) (hn : k≠l) :
    (ratios i j k l).Finite ∧ ∀ t∈ratios i j k l, IsAlgebraic ℚ t :=
  Transfer.finite (ratios_bounded i j hn) (fun e _ hu => carry_ratios e hu)

end Transfer

end Directions
