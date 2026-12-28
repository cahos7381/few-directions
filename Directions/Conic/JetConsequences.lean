module

public import Directions.Conic.JetRigid
public import Directions.Conic.JetColumns
public import Directions.Conic.JetProjection
public import Directions.Conic.TenthLinear
public import Directions.Occupancy.Upper

/-!
# Sharp examples, and geometric forms of the remaining obstruction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Jet

open scoped Classical
open Wiring Corners Polynomial
variable {P A B V U : Finset ℂ} {x y z p q a b c : ℂ} {t u d h : ℝ}
  {m n k i j l r s : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}
theorem enough_directions (hn : 2 ≤ P.card) : 0 < (lines P).card := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hn
  exact card_pos.mpr ⟨_,mem_image_of_mem _
    (show (x,y)∈P.offDiag from mem_offDiag.mpr ⟨hx,hy,hxy⟩)⟩

theorem conic_of_fits (hn : 2 ≤ P.card) (hf : fits P) : OnConic P := by
  obtain ⟨F,hF⟩ := hf
  exact OnEllipse.onConic ⟨F,fun _ hx => roots_unit (enough_directions hn) (hF (mem_image_of_mem _ hx))⟩

/-- Arbitrarily large examples at equality, failing the conclusion itself. -/
theorem sharp_examples (N : ℕ) :
    ∃ P : Finset ℂ, N ≤ P.card ∧ General P ∧ SingleInterior P 0 ∧
      2 * (lines P).card + 3 = 3 * P.card ∧ ¬ fits P := by
  let h := 2*(N+1)+1
  obtain ⟨hs,hg,hi,hm,hc⟩ := model_spec (h:=h) (by unfold h; omega) ⟨N+1,rfl⟩
  exact ⟨_,by unfold h at *; omega,hg,hi,by omega,
    fun hf => hc (conic_of_fits (by unfold h at *; omega) hf)⟩

/-- The remaining obstruction has no convex subset even of size n-1. -/
theorem near_convex (hg : General P) (hn : 2500 ≤ P.card)
    (hm : 2*(lines P).card+3 < 3*P.card)
    (hs : V ⊆ P) (hv : ∀ p∈V, Vertex V p) (hc : P.card ≤ V.card+1) : fits P := by
  have he := Corners.force hg hs hv rfl (by omega) (by omega)
  exact Wiring.polygon_of_ellipse hg he (by omega) hm

theorem near_conic (hg : General P) (hn : 2500 ≤ P.card)
    (hm : 2*(lines P).card+3 < 3*P.card)
    (hs : A ⊆ P) (he : OnConic A) (ha : P.card ≤ A.card+2) : fits P := by
  apply Wiring.polygon_of_ellipse hg _ (by omega) hm
  apply Corners.conic_rigid hg hs (by omega) he (by omega)
  nlinarith [show P.card ≤ 3*(2*A.card-(lines P).card) by omega]

/-- No restriction on the number of interior points. -/
theorem large_convex_subset (hg : General P) (hn : 1152000000 ≤ P.card)
    (hm : 2*(lines P).card+3 < 3*P.card)
    (hs : V ⊆ P) (hv : ∀ p∈V, Vertex V p)
    (ht : 2*10^93*P.card^7 ≤ V.card^10) : fits P := by
  obtain ⟨A,ha,hc,he,-⟩ := linear_conic_tenth (D:=2) (by decide) hg hs hv hn (by omega) ht
  exact near_conic hg (by omega) hm ha hc he

/-- Equivalent form asking only for two thirds of the set on a conic. -/
theorem two_thirds_iff (hg : General P) (hn : 1152000000 ≤ P.card)
    (hm : 2*(lines P).card+3 < 3*P.card) :
    fits P ↔ ∃ A⊆P, OnConic A ∧ 2*P.card ≤ 3*A.card := by
  refine ⟨fun hf => ⟨P,Subset.refl _,conic_of_fits (by omega) hf,by omega⟩,?_⟩
  rintro ⟨A,ha,hc,he⟩
  obtain ⟨B,hb,-,hq,hs⟩ :=
    LinearBound.improve (D:=2) hg ha hc (by decide) he hn (by omega)
  exact near_conic hg (by omega) hm hb hq hs

end Jet

end Directions
