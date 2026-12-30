module

public import Lift30.Background.Rigidity.Escape28Prototype

/-!
# A deterministic center for a dense row of observations

The center is selected from the observations after the row is fixed.
Ties of the real-valued intercept are kept, not deduplicated.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace Directions.BandGap.Escape28.Clock

variable {α : Type} {S : Finset α} {u : α → ℝ} {C : ℝ} {n : ℕ}

theorem center (hn : 2*n ≤ S.card) (hs : S.Nonempty) (hc : 0 < C)
    (hu : ∀ a ∈ S, ∀ b ∈ S, 2*(u a-u b) ≤ C*S.card) :
    ∃ a ∈ S, ∀ i < n, i < (S.filter fun p => |u p-u a| ≤ C*(i+1:ℝ)).card := by
  let L (a : α) := S.filter fun b => u b ≤ u a
  obtain ⟨a,ha,ha'⟩ := S.exists_max_image (fun p => C*(L p).card-u p) hs
  obtain ⟨b,hb,hb'⟩ := S.exists_max_image u hs
  have hlb : L b = S := filter_true_of_mem hb'
  have hla : n ≤ (L a).card := by
    have h := ha' b hb
    rw [hlb] at h
    have hn' : 2*(n:ℝ) ≤ S.card := by exact_mod_cast hn
    have hv : (n:ℝ) ≤ (L a).card := by
      apply le_of_mul_le_mul_left _ hc
      linarith only [h,hu b hb a ha,mul_le_mul_of_nonneg_left hn' hc.le]
    exact_mod_cast hv
  refine ⟨a,ha,fun i hi => ?_⟩
  let W := S.filter fun p => |u p-u a| ≤ C*(i+1:ℝ)
  by_cases he : (L a \ W).Nonempty
  · obtain ⟨p,hp,hp'⟩ := (L a \ W).exists_max_image u he
    obtain ⟨hl,hw⟩ := mem_sdiff.mp hp
    obtain ⟨hpS,hpA⟩ := mem_filter.mp hl
    have hh : C*(i+1:ℝ) < u a-u p := by
      rw [← abs_of_nonneg (sub_nonneg.mpr hpA),abs_sub_comm]
      exact lt_of_not_ge fun h => hw (mem_filter.mpr ⟨hpS,h⟩)
    have hsub : L a \ W ⊆ L p := fun q hq =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hq).1).1,hp' q hq⟩
    have hv : L a ⊆ L p ∪ W := fun q hq => by
      by_cases h : q ∈ W
      · exact mem_union_right _ h
      exact mem_union_left _ (hsub (mem_sdiff.mpr ⟨hq,h⟩))
    have hv' : ((L a).card:ℝ) ≤ (L p).card + (W.card:ℝ) := by
      exact_mod_cast (card_le_card hv).trans (card_union_le ..)
    have ht : (i:ℝ) < W.card := by
      apply lt_of_mul_lt_mul_left _ hc.le
      linarith only [hh,ha' p hpS,mul_le_mul_of_nonneg_left hv' hc.le,hc]
    change i < W.card
    exact_mod_cast ht
  have hsub : L a ⊆ W := fun q hq => by
    by_contra h
    exact he ⟨q,mem_sdiff.mpr ⟨hq,h⟩⟩
  exact hi.trans_le (hla.trans (card_le_card hsub))

theorem enumerate_near {a : α} (ha : a ∈ S) (hc : 0 < C)
    (h : ∀ i < n, i < (S.filter fun p => |u p-u a| ≤ C*(i+1:ℝ)).card) :
    ∃ f : ℕ → α, Set.InjOn f ↑(range n) ∧
      ∀ i, f i ∈ S ∧ |u (f i)-u a| ≤ C*(i+1:ℝ) := by
  induction n with
  | zero =>
    refine ⟨fun _ => a,by simp,fun i => ⟨ha,?_⟩⟩
    rw [sub_self,abs_zero]
    positivity
  | succ n ih =>
    obtain ⟨f,hin,hf⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hle := card_image_le (s := range n) (f := f)
    rw [card_range] at hle
    obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card (hle.trans_lt (h n (Nat.lt_succ_self n)))
    refine ⟨Function.update f n z,?_,?_⟩
    · intro i hi j hj he
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      by_cases p : i = n
      · subst i
        rw [Function.update_self] at he
        by_contra hjn
        rw [Function.update_of_ne (Ne.symm hjn)] at he
        exact hz' (he.symm ▸ mem_image_of_mem f (mem_range.mpr (by omega)))
      by_cases q : j = n
      · subst j
        rw [Function.update_self,Function.update_of_ne p] at he
        exact False.elim (hz' (he ▸ mem_image_of_mem f (mem_range.mpr (by omega))))
      rw [Function.update_of_ne p,Function.update_of_ne q] at he
      exact hin (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) he
    intro i
    by_cases hi : i = n
    · rw [hi,Function.update_self]
      exact mem_filter.mp hz
    rw [Function.update_of_ne hi]
    exact hf i

theorem select_near (hn : 2*n ≤ S.card) (hs : S.Nonempty) (hc : 0 < C)
    (hu : ∀ a ∈ S, ∀ b ∈ S, 2*(u a-u b) ≤ C*S.card) :
    ∃ a ∈ S, ∃ f : ℕ → α, Set.InjOn f ↑(range n) ∧
      ∀ i, f i ∈ S ∧ |u (f i)-u a| ≤ C*(i+1:ℝ) := by
  obtain ⟨a,ha,h⟩ := center hn hs hc hu
  exact ⟨a,ha,enumerate_near ha hc h⟩

end Directions.BandGap.Escape28.Clock
