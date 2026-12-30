/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AnglePacking

/-!
# One-dimensional maximal density with arbitrary radii at the centres
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {ι κ : Type*} {E : Finset ι} {Q : Finset κ} {f : ι → ℝ} {g : κ → ℝ}
  {δ r : ℝ}

theorem pack_charge (hδ : 0 < δ) (hr : δ ≤ r)
    (hs : ∀ e ∈ E, (aisle E f (f e) δ).card ≤ M) {b : ℝ}
    (hh : (q:ℝ)*r ≤ (aisle Q g b r).card*δ) :
    q*(aisle E f b (2*r)).card ≤ 5*M*(aisle Q g b r).card := by
  have hp := pack_size hδ hr hs b
  have h : (q:ℝ)*(aisle E f b (2*r)).card ≤ 5*(M:ℝ)*(aisle Q g b r).card := by
    apply le_of_mul_le_mul_right _ hδ
    calc
      _ = q*((aisle E f b (2*r)).card*δ) := by ring
      _ ≤ q*(5*r*M) := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
      _ = 5*M*(q*r) := by ring
      _ ≤ _ := by
        rw [mul_assoc (5*(M:ℝ))]
        exact mul_le_mul_of_nonneg_left hh (by positivity)
  exact_mod_cast h

theorem maximal (hδ : 0 < δ) (hs : ∀ e ∈ E, (aisle E f (f e) δ).card ≤ M)
    (hh : ∀ e ∈ E, ∃ r : ℝ, δ ≤ r ∧ (q:ℝ)*r ≤ (aisle Q g (f e) r).card*δ) :
    q*E.card ≤ 5*M*Q.card := by
  choose! r hr h using hh
  let I := fun e => aisle Q g (f e) (r e)
  have h₁ (U : Finset ι) (hu : U ⊆ E) : q*U.card ≤ 5*M*(U.biUnion I).card := by
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      rcases U.eq_empty_or_nonempty with h|hU
      · simp [h]
      obtain ⟨u,hu',hm⟩ := exists_max_image U r hU
      let V := aisle U f (f u) (2*r u)
      have hv : V ⊆ U := filter_subset ..
      have hn : V.Nonempty := by
        have h₂ := hr _ (hu hu')
        exact ⟨u,mem_filter.mpr ⟨hu',by rw [sub_self,abs_zero];linarith⟩⟩
      have hi := ih _ (sdiff_ssubset hv hn) (sdiff_subset.trans hu)
      have hd : Disjoint (I u) ((U \ V).biUnion I) := by
        apply disjoint_left.mpr
        intro p hp hp'
        obtain ⟨x,hx,hp'⟩ := mem_biUnion.mp hp'
        obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
        apply hx' ∘ mem_filter.mpr
        refine ⟨hx,?_⟩
        have h₂ := abs_le.mp (mem_filter.mp hp).2
        have h₃ := abs_le.mp (mem_filter.mp hp').2
        exact abs_le.mpr ⟨by linarith [hm _ hx],by linarith [hm _ hx]⟩
      have h₂ : I u ∪ ((U \ V).biUnion I) ⊆ U.biUnion I :=
        union_subset (fun _ hp => mem_biUnion.mpr ⟨u,hu',hp⟩)
          (biUnion_subset_biUnion_of_subset_left I sdiff_subset)
      have h₃ : q*V.card ≤ 5*M*(I u).card := by
        apply le_trans _ (pack_charge hδ (hr _ (hu hu')) hs (h _ (hu hu')))
        exact Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ hu))
      apply le_trans _ (Nat.mul_le_mul_left _ (card_le_card h₂))
      rw [card_union_of_disjoint hd,←card_sdiff_add_card_eq_card hv,mul_add,mul_add,add_comm]
      exact Nat.add_le_add h₃ hi
  exact (h₁ E (Subset.refl _)).trans
    (Nat.mul_le_mul_left _ (card_le_card (biUnion_subset.mpr fun _ _ => filter_subset ..)))

end Directions.BandGap.Lift.Angles
