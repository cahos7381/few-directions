/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleChord

/-!
# A dichotomy for directions between two sets
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {D' : Finset ℝ} {E : Finset (ℂ × ℂ)}

theorem Cross.short (h : Cross X Y D')
    (he : ∀ e ∈ E, e ∈ X ×ˢ Y ∧ Rich.occupancy (X ∪ Y) e.1 e.2 < K) :
    E.card ≤ K*(X.card*D'.card) := by
  rw [←card_product]
  let f := fun e : ℂ × ℂ => (e.1,slope e.1 e.2)
  apply card_le_mul_card_image_of_maps_to (f:=f)
  · intro e he'
    obtain ⟨hx,hy⟩ := mem_product.mp (he _ he').1
    exact mem_product.mpr ⟨hx,(h _ hx _ hy).2⟩
  intro a _
  let U := E.filter fun e => f e = a
  change U.card ≤ K
  rcases U.eq_empty_or_nonempty with h₀|⟨e,he'⟩
  · simp [h₀]
  obtain ⟨he₁,he₂⟩ := mem_filter.mp he'
  obtain ⟨he₃,he₄⟩ := he _ he₁
  obtain ⟨hx,hy⟩ := mem_product.mp he₃
  have hxy := (h _ hx _ hy).1
  apply le_trans _ ((Rich.mate_count (X ∪ Y) (ne_of_apply_ne Complex.re hxy)).trans he₄.le)
  apply card_le_card_of_injOn Prod.snd
  · intro b hb
    obtain ⟨hb₁,hb₂⟩ := mem_filter.mp hb
    obtain ⟨hu,hv⟩ := mem_product.mp (he _ hb₁).1
    have huv := (h _ hu _ hv).1
    refine mem_filter.mpr ⟨mem_union_right _ hv,?_⟩
    have hf : b.1 = e.1 ∧ slope b.1 b.2 = slope e.1 e.2 := Prod.mk.inj (hb₂.trans he₂.symm)
    rw [←hf.1]
    have hc {p q : ℂ} (hpq : p.re ≠ q.re) : wrap (slope p q) = code (q-p) := by
      rcases lt_or_gt_of_ne hpq with h|h
      · exact slope_code h
      rw [slope_symm,code_sub_swap]
      exact slope_code h
    rw [←hc huv,hf.2,hf.1,hc hxy]
  intro b hb c hc hh
  exact Prod.ext (congrArg (@Prod.fst ℂ ℝ) ((mem_filter.mp hb).2.trans (mem_filter.mp hc).2.symm)) hh

theorem cross_cap (hx : LineBound X B) (hy : LineBound Y B) :
    LineBound (X ∪ Y) (2*B) := by
  intro Q hq h
  have h₁ := hx (Q ∩ X) inter_subset_right (h.subset (Finset.coe_subset.mpr inter_subset_left))
  have h₂ := hy (Q ∩ Y) inter_subset_right (h.subset (Finset.coe_subset.mpr inter_subset_left))
  have hs : Q ⊆ (Q ∩ X) ∪ (Q ∩ Y) := by
    intro p hp
    rcases mem_union.mp (hq hp) with hu|hv
    · exact mem_union_left _ (mem_inter.mpr ⟨hp,hu⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hp,hv⟩)
  exact (card_le_card hs).trans ((card_union_le ..).trans ((Nat.add_le_add h₁ h₂).trans_eq
    (two_mul _).symm))

theorem Cross.equal (h : Cross X Y D')
    (hx : LineBound X D'.card) (hy : LineBound Y D'.card)
    (hnx : X.card = n) (hny : Y.card = n) :
    n ≤ 20000*D'.card := by
  let V := Rich.richPairs (X ∪ Y) 10000
  let U := (X ×ˢ Y) \ V
  have h₁ : U.card ≤ 10000*(n*D'.card) := by
    rw [←hnx]
    apply h.short
    intro e he
    obtain ⟨hp,he'⟩ := mem_sdiff.mp he
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    refine ⟨hp,lt_of_not_ge (fun he'' => he' (mem_filter.mpr ⟨mem_offDiag.mpr
      ⟨mem_union_left _ hu,mem_union_right _ hv,ne_of_apply_ne Complex.re (h _ hu _ hv).1⟩,he''⟩))⟩
  have h₂ : (X ∪ Y).card ≤ 2*n := by
    exact (card_union_le ..).trans (by omega)
  have h₃ : 10000*V.card ≤ 9*10000*(2*D'.card)*(2*n)+1152*(2*n)^2 :=
    (Rich.richPairs_size (cross_cap hx hy) (show 0 < 10000 by decide)).trans
      (by gcongr)
  have h₄ : n*n ≤ U.card+V.card := by
    have h₅ : X ×ˢ Y ⊆ U ∪ V := by
      intro e he
      by_cases h : e ∈ V
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨he,h⟩)
    simpa only [card_product,hnx,hny] using (card_le_card h₅).trans (card_union_le ..)
  by_contra! h'
  have hn : 0 < n := by omega
  have hh := Nat.mul_lt_mul_of_pos_right h' hn
  nlinarith only [h₁,h₃,h₄,hh]

theorem Cross.bound (h : Cross X Y D') (hc : Rank.Projection.Clean X)
    (hc' : Rank.Projection.Clean Y) :
    min X.card Y.card ≤ 20000*D'.card ∨ SingleChord X Y D' := by
  by_cases hs : SingleChord X Y D'
  · exact .inr hs
  left
  by_contra! hh
  have hx : LineBound X D'.card := by
    by_contra hn
    exact hs (h.common hc hc' (by omega) hn)
  have hy : LineBound Y D'.card := by
    by_contra hn
    exact hs (h.flip.common hc' hc (by omega) hn).flip
  obtain ⟨U,hu,hu'⟩ := exists_subset_card_eq (min_le_left X.card Y.card)
  obtain ⟨V,hv,hv'⟩ := exists_subset_card_eq (min_le_right X.card Y.card)
  have he : Cross U V D' := fun _ h₁ _ h₂ => h _ (hu h₁) _ (hv h₂)
  exact hh.not_ge (he.equal (hx.mono hu) (hy.mono hv) hu' hv')

end Directions.BandGap.Lift.Angles
