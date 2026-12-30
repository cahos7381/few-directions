module

public import Directions.Margin.Sift27Reduction

/-!
# Power control on a residual set and a direction budget with an explicit exceptional set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open BandGap BandGap.Sift
open scoped Classical
variable {P A T : Finset ℂ} {a : ℕ} {q R B δ : ℝ}

theorem jamison_sift_reduction (g : Geometry P a q R B)
    (hn : Isotropic P) (hp : P.Nonempty) (hm : (lines P).card ≤ 2 * P.card)
    (hthin : Thin P a R) (hδ : 68 * (a:ℝ)⁻¹ ≤ δ) (hq : q ≤ δ) :
    ∃ A ⊆ P, Power P A (constant a q R) (alpha a q) ∧
      ∃ s r Y T t, Rows P A a q R s r Y ∧ Packing (codes P) T a q t ∧
        Serves A T r Y t ∧
        (∑ d ∈ T, price (codes P) a q t d) ≤
          2 * ((lines P).card : ℝ) - (2 - 68 * (a:ℝ)⁻¹) * P.card ∧
        (((failures P A T a q R s r t).card:ℝ) ≤ δ / 4 * (P.card:ℝ)^2 →
          Grouped P A δ) := by
  obtain ⟨A,hd⟩ := BandGap.Sift.delete P a q R
  obtain ⟨s,r,Y,hr⟩ := make_rows g.general hm hd g.two g.radius g.positive g.one hthin
  obtain ⟨T,t,h,hs⟩ := pack hr
  exact ⟨A,hd.sub,power_of_deletion hd g.two g.radius g.positive (by linarith [g.qle]),
    s,r,Y,T,t,hr,h,hs,h.allowance g.general hn hp hm g.two g.radius g.positive g.one
      g.dia g.width g.angle g.short,grouped_of_few g h hr hs hn hp hm hδ hq⟩

end Directions
