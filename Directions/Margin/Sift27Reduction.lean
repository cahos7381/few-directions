module

public import Directions.Margin.Sift27Exceptions

/-!
# Complete reduction of the grouping estimate to a bound on repeated labels
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a : ℕ} {q R B : ℝ} {t : ℂ → ℝ} {d e b : ℂ}
variable {s : ℂ → ℂ} {r : ℂ → ℝ} {Y : ℂ → Finset ℂ} {x y z : ℂ}
variable {E F : Finset (ℂ × ℂ)}

theorem extra_loss (P A T : Finset ℂ) (r t : ℂ → ℝ) (R : ℝ) (F : Finset (ℂ × ℂ)) :
    (incident P A \ T.biUnion (remaining P A r t R F)).card ≤
      (incident P A \ T.biUnion (links P A r t R)).card + 2 * F.card := by
  have hsub : incident P A \ T.biUnion (remaining P A r t R F) ⊆
      (incident P A \ T.biUnion (links P A r t R)) ∪ removeBoth F := by
    intro e he
    obtain ⟨hi,hn⟩ := mem_sdiff.mp he
    by_cases h : e ∈ removeBoth F
    · exact mem_union_right _ h
    · apply mem_union_left
      refine mem_sdiff.mpr ⟨hi,?_⟩
      intro hg
      obtain ⟨d,hd,hg'⟩ := mem_biUnion.mp hg
      exact hn (mem_biUnion.mpr ⟨d,hd,mem_sdiff.mpr ⟨hg',h⟩⟩)
  have hcard : (removeBoth F).card ≤ 2 * F.card := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hcard _))

theorem grouped_of_few (g : Geometry P a q R B) (h : Packing (codes P) T a q t)
    (hr : Rows P A a q R s r Y) (hs : Serves A T r Y t)
    (hn : Isotropic P) (hp : P.Nonempty) (hm : (lines P).card ≤ 2 * P.card)
    {δ : ℝ} (hδ : 68 * (a:ℝ)⁻¹ ≤ δ) (hq : q ≤ δ)
    (hf : ((failures P A T a q R s r t).card:ℝ) ≤ δ / 4 * (P.card:ℝ)^2) :
    Grouped P A δ := by
  let F := failures P A T a q R s r t
  refine ⟨T,remaining P A r t R F,price (codes P) a q t,h.sub,?_,?_,?_,?_,
    fun _ hd => h.price_nonneg g.positive g.one hd,?_,?_⟩
  · intro x hx y hy hne
    exact Disjoint.mono (remaining_sub ..) (remaining_sub ..)
      (h.links_disjoint A r R hx hy hne)
  · exact fun d _ => (remaining_sub ..).trans (links_sub ..)
  · refine (Nat.cast_le.mpr (extra_loss P A T r t R F)).trans ?_
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    have hl := links_loss g.general h hr hs g.two g.radius g.positive g.qle hm
    have h₁ : 8 * (a:ℝ)⁻¹ ≤ δ/2 := by linarith [(inverse_bounds g.two).1]
    have h₂ : (F.card:ℝ) ≤ _ := hf
    linarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (P.card:ℝ))]
  · exact fun _ hd _ he => (h.links_angle hd ((remaining_sub ..) he)).trans hq
  · apply le_trans (h.allowance g.general hn hp hm g.two g.radius g.positive g.one
      g.dia g.width g.angle g.short)
    linarith [mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α:=ℝ) P.card)]
  · exact fun _ hd => remaining_bound g h hr hd

end Directions.BandGap.Sift
