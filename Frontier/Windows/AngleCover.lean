/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleCompare

/-!
# Three representatives per size class throughout a large angular block
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

theorem one_best (U : Finset ℂ) (f : ℂ → ℝ) :
    ∃ V ⊆ U, V.card ≤ 1 ∧ ∀ u ∈ U, ∃ p ∈ V, f p ≤ f u := by
  rcases U.eq_empty_or_nonempty with h|h
  · exact ⟨∅,empty_subset _,by simp,by simp [h]⟩
  obtain ⟨p,hp,he⟩ := exists_min_image U f h
  exact ⟨{p},singleton_subset_iff.mpr hp,by simp,fun u hu =>
    ⟨p,mem_singleton_self _,he _ hu⟩⟩

theorem covers_scale (hc : Rank.Projection.Clean P) (hx : x ∈ P) (a b k : ℕ) :
    ∃ V ⊆ options P x a b k, V.card ≤ 3 ∧ Useful P x a b (options P x a b k) V := by
  let D := options P x a b k
  let E := D.filter fun u => tick P x u < a
  let F := D.filter fun u => b ≤ tick P x u
  obtain ⟨V,hv,hv',hv''⟩ := one_best D (fun _ => 0)
  obtain ⟨W,hw,hw',hw''⟩ := one_best E (fun u => -slope x u)
  obtain ⟨Z,hz,hz',hz''⟩ := one_best F (slope x)
  refine ⟨V ∪ W ∪ Z,union_subset (union_subset hv (hw.trans (filter_subset ..)))
    (hz.trans (filter_subset ..)),?_,?_⟩
  · exact (card_union_le ..).trans ((Nat.add_le_add_right (card_union_le ..) _).trans (by omega))
  intro j hj hs ha hb u hu
  obtain ⟨hu',hne,hd,hk,ho⟩ := mem_filter.mp hu
  by_cases hf : steep x u
  · obtain ⟨p,hp,_⟩ := hv'' _ hu
    have hm := (mem_filter.mp (hv hp)).2.2.2.1
    exact ⟨p,mem_union_left _ (mem_union_left _ hp),steep_compare hx hf hd (hm.trans hk.symm) hs⟩
  rcases ho with hl|hr
  · obtain ⟨p,hp,he⟩ := hw'' u (mem_filter.mpr ⟨hu,hl⟩)
    obtain ⟨hp',hl'⟩ := mem_filter.mp (hw hp)
    obtain ⟨hp'',hn,_,hm,_⟩ := mem_filter.mp hp'
    refine ⟨p,mem_union_left _ (mem_union_right _ hp),flat_compare hc hx hu' hp'' hne hn
      hf hd (hm.trans hk.symm) ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr (tilt_left hj (hl'.trans_le ha))),
      abs_of_nonpos (sub_nonpos.mpr (tilt_left hj (hl.trans_le ha)))]
    linarith only [he]
  obtain ⟨p,hp,he⟩ := hz'' u (mem_filter.mpr ⟨hu,hr⟩)
  obtain ⟨hp',hr'⟩ := mem_filter.mp (hz hp)
  obtain ⟨hp'',hn,_,hm,_⟩ := mem_filter.mp hp'
  refine ⟨p,mem_union_right _ hp,flat_compare hc hx hu' hp'' hne hn hf hd (hm.trans hk.symm) ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (tilt_right hj (hb.trans_le hr'))),
    abs_of_nonneg (sub_nonneg.mpr (tilt_right hj (hb.trans_le hr)))]
  linarith only [he]

def eligible (P : Finset ℂ) (x : ℂ) (a b : ℕ) :=
  (range (depth P.card)).biUnion (options P x a b)

theorem eligible_mem (hu : u ∈ P) (hne : x ≠ u) (hd : Doubles P x u)
    (ho : tick P x u < a ∨ b ≤ tick P x u) :
    u ∈ eligible P x a b :=
  mem_biUnion.mpr ⟨_,mem_range.mpr (scale_small P x u),mem_filter.mpr ⟨hu,hne,hd,rfl,ho⟩⟩

theorem eligible_point (h : u ∈ eligible P x a b) : u ∈ P ∧ x ≠ u := by
  obtain ⟨k,_,hu⟩ := mem_biUnion.mp h
  exact ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2.1⟩

theorem cover (hc : Rank.Projection.Clean P) (hx : x ∈ P) (a b : ℕ) :
    ∃ V ⊆ eligible P x a b, V.card ≤ 3*depth P.card ∧ Useful P x a b (eligible P x a b) V := by
  choose V hV hn hu using covers_scale hc hx a b
  refine ⟨(range (depth P.card)).biUnion V,?_,?_,?_⟩
  · intro p hp
    obtain ⟨k,hk,hp⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨k,hk,hV k hp⟩
  · apply card_biUnion_le.trans
    simpa [mul_comm] using sum_le_card_nsmul (range (depth P.card)) (fun k => (V k).card)
      3 (fun k _ => hn k)
  intro j hj hs ha hb u h
  obtain ⟨k,hk,he⟩ := mem_biUnion.mp h
  obtain ⟨p,hp,hl⟩ := hu k j hj hs ha hb u he
  exact ⟨p,mem_biUnion.mpr ⟨k,hk,hp⟩,hl⟩

end Directions.BandGap.Lift.Angles
