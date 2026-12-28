module

public import Directions.Margin.Sift27Sparse

/-!
# Finite deletion and simultaneous control of the marked direction groups
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a : ℕ} {q R B : ℝ} {t : ℂ → ℝ} {d e b : ℂ}
variable {s : ℂ → ℂ} {r : ℂ → ℝ} {Y : ℂ → Finset ℂ} {x y z : ℂ}
variable {E F : Finset (ℂ × ℂ)}
variable {w u v : ℂ} {Q : Finset Five}
open Wiring.Sectors

theorem grouped (g : Geometry P a q R B) (hd : Deletion P A a q R)
    (hn : Isotropic P) (hp : 0 < P.card) (hm : (lines P).card ≤ 2 * P.card)
    (hthin : Thin P a R) (hchief : ¬ Chief P 2) (hN : sparseLimit a ≤ P.card)
    {δ : ℝ} (hδ : 68 * (a:ℝ)⁻¹ ≤ δ) (hq : q ≤ δ) : Grouped P A δ := by
  obtain ⟨s,r,Y,hr⟩ := make_rows g.general hm hd g.two g.radius g.positive g.one hthin
  obtain ⟨T,t,h,hs⟩ := pack hr
  have hf := few_failures g h hr hp hm hchief hN
  refine grouped_of_few g h hr hs hn (card_pos.mp hp) hm hδ hq ?_
  have ha : (0:ℝ) < a := by exact_mod_cast (show 0 < a by have := g.two; omega)
  have hh : (a:ℝ) * (failures P A T a q R s r t).card < (P.card:ℝ)^2 := by exact_mod_cast hf
  have hl := mul_lt_mul_of_pos_left hh (inv_pos.mpr ha)
  rw [← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul] at hl
  exact hl.le.trans (mul_le_mul_of_nonneg_right (by linarith [(inverse_bounds g.two).1])
    (sq_nonneg (P.card:ℝ)))

theorem choose_step {δ : ℝ} (ha : 4 ≤ a) (hδ : 68 * (a:ℝ)⁻¹ ≤ δ)
    (hB : 1 ≤ B) (hR : 0 < R) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ q ≤ δ ∧ 4*a*a*(q*B) ≤ R ∧
      64*q ≤ R ∧ q^2 ≤ (a:ℝ)⁻¹ := by
  have h₁ : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have h₂ : 0 < B := by linarith
  obtain ⟨hi,hj⟩ := inverse_bounds (show 2 ≤ a by omega)
  let q := min (a:ℝ)⁻¹ (min (R/(4*a*a*B)) (R/64))
  have hp : 0 < q := by unfold q; positivity
  obtain ⟨hq,hw,ht⟩ := (show q ≤ (a:ℝ)⁻¹ ∧ q ≤ R/(4*a*a*B) ∧ q ≤ R/64 by
    simpa only [q,le_min_iff] using (le_refl q))
  rw [le_div_iff₀ (by positivity)] at hw ht
  exact ⟨q,hp,by linarith,by linarith,by linarith,by linarith,by nlinarith⟩

/-- Prescribing a small allowance and a coarse separation scale gives a single power
law for all retained samples, including disks containing just two retained points.
The real test functions on the marked rows can be chosen independently by direction. -/
theorem finite {a : ℕ} {B R δ : ℝ} (ha : 4 ≤ a) (hδ : 68 * (a:ℝ)⁻¹ ≤ δ)
    (hB : 1 ≤ B) (hR : 0 < R) (hR₁ : R ≤ 1) (hcut : (R/2)^2 ≤ (a:ℝ)⁻¹) :
    ∃ (C α : ℝ) (N : ℕ), 0 < C ∧ 0 < α ∧ ∀ P : Finset ℂ, General P → Isotropic P →
      N ≤ P.card → (lines P).card ≤ 2 * P.card →
      (∀ x ∈ P, ∀ y ∈ P, ‖x-y‖ ≤ B) → Thin P a R → ¬ Wiring.Sectors.Chief P 2 →
      ∃ A ⊆ P, Grouped P A δ ∧ Power P A C α := by
  obtain ⟨q,hq,hu,hqδ,hw,ht,hc⟩ := choose_step ha hδ hB hR
  have ha' : 2 ≤ a := by omega
  refine ⟨constant a q R,alpha a q,max 1 (sparseLimit a),constant_pos a hq hR,
    alpha_pos ha' hq hu,?_⟩
  intro P hg hn hN hm hdiam hthin hchief
  have g : Geometry P a q R B := ⟨hg,ha,hdiam,hR,hR₁,hB,hq,hw,ht,hc,hcut⟩
  obtain ⟨A,hA⟩ := delete P a q R
  obtain ⟨hp,hN'⟩ := max_le_iff.mp hN
  exact ⟨A,hA.sub,grouped g hA hn hp hm hthin hchief hN' hδ hqδ,
    power_of_deletion hA ha' hR hq hu⟩

end Directions.BandGap.Sift
