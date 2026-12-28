module

public import Directions.Reduction.CanopyDegree

/-!
# Recovering mass and comparison by arbitrarily small fixed fractions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Canopy

open Filter MeasureTheory Frost Fekete BandGap
open scoped Classical Topology
variable {Q R S T : ℕ → Finset ℂ} {μ ν ρ Λ : Measure ℂ}
    {C α B β : ℝ} {φ ψ : ℕ → ℕ} {x v : ℂ} {b : ℕ → ℕ}

variable {u : ℕ → ℂ} {a : ℕ → ℂ → ℂ} {F : ℂ → ℝ}
    {E M ε : ℝ} {r : ℕ → ℕ}
open Bearing
variable [IsProbabilityMeasure μ] {p : ℂ} {t : ℝ}

open Wiring

theorem full_mass (h : Cloud atTop Q Q μ C α B) (hd : DirectionLaw Q Λ)
    (hg : ∀ᶠ i in atTop, Regular (Q i)) (hc : Clear μ) :
    Λ.real Set.univ=3/2 := by
  apply le_antisymm hd.mass
  obtain ⟨x,hx⟩ := live_nonempty (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨δ,hδ,hw⟩ := peak h hd hc (v:=I) (by simp) hx one_pos
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨β,hβ,hlt⟩ := exists_between (lt_min hδ he)
  have hb := fraction h hβ
  obtain ⟨φ,r,E,hφ,hr,_,hpeak⟩ := hw hβ (lt_min_iff.mp hlt).1 hb
  have hm := hb.along hφ
  apply le_trans _ (add_le_add_right (lt_min_iff.mp hlt).2.le _)
  refine floor_ratio (along h hφ) (line_along hd hφ) ?_ hm
  filter_upwards [hφ.tendsto_atTop.eventually hg,small_rank hm hβ hr,hpeak] with i hi hl hu
  exact rank_forces hi (by simp) hl hu

theorem cubic_compare (h : Cloud atTop Q Q μ C α B) (hd : DirectionLaw Q Λ)
    (hg : ∀ᶠ i in atTop, Regular (Q i)) (hc : Clear μ)
    (hp : ∀ y, U μ I p ≤ U μ I y) (hv : v.im≠0) (hx : x∈live μ) :
    cubicField μ Λ v x ≤ cubicField μ Λ I p := by
  apply le_of_forall_pos_le_add
  intro ε he
  have he' : 0<ε/6 := by positivity
  obtain ⟨δ,hδ,hw⟩ := peak h hd hc hv hx he'
  obtain ⟨t,ζ,ht,hti,hζ,hu⟩ := uniform_roof h hd hp he'
  have hr : 0<1+penalty v t := by linarith [penalty_nonneg v t]
  obtain ⟨β,hβ,hlt⟩ := exists_between (lt_min (lt_min hδ hζ) (div_pos he' hr))
  obtain ⟨hs,hpen⟩ := lt_min_iff.mp hlt
  obtain ⟨hδ',hζ'⟩ := lt_min_iff.mp hs
  have hb := fraction h hβ
  obtain ⟨φ,r,E,hφ,hk,hE,hpeak⟩ := hw hβ hδ' hb
  have hroof := hu hβ hζ' hb hφ hk hE
  obtain ⟨i,hg',hn,hm,hL,hH⟩ := ((hφ.tendsto_atTop.eventually hg).and
    (((along h hφ).card_pos).and (((ratio_bound (along h hφ) (line_along hd hφ) hβ)).and
      (hpeak.and hroof)))).exists
  have hi := finite_compare hg' (Nat.cast_pos.mp hn) hv ht hti hβ
    (size_le Q hβ (φ i)) hm hL hH
  linarith only [hi,(lt_div_iff₀ hr).mp hpen,hβ]

end Canopy

end Directions
