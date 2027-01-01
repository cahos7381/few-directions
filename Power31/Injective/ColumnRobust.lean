/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.ColumnStock

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open _root_.Lift30.Second

namespace Column
variable {L : ℝ} {d m n K : ℕ} {t a b : ℤ}

/-- A cover of all separated edges must include each safe participant
or its whole remaining class. Two safe survivors cannot share a partner. -/
theorem cover_size (hx : Drawn x) (hK : K ≤ n) (hm : 2*n ≤ m)
    (U : Finset ℤ) (hU : ¬Pair L K x m U) :
    (parts L x n).card ≤ (Rank.badSet (unsafeAt L K) x n).card + 2*U.card := by
  let Y := Rank.badSet (unsafeAt L K) x n
  let V := parts L x n \ (Y ∪ U)
  have active (i : ℤ) (hi : i ∈ V) :
      i ∈ Tail.axis m ∧ i ∉ U ∧ Safe L K x i ∧ ∃ k, link L x i k := by
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have hi' : i ∈ Tail.axis m := on_axis.mpr ((on_axis.mp hi).trans (by omega))
    refine ⟨hi',fun hu => hn (mem_union_right _ hu),?_,he⟩
    by_contra hs
    exact hn (mem_union_left _ (mem_filter.mpr ⟨hi,hs⟩))
  choose! f hf using fun i hi => (active i hi).2.2.2
  have hv : V.card ≤ U.card := by
    apply card_le_card_of_injOn f
    · intro i hi
      obtain ⟨ha,hb,hs,_⟩ := active i hi
      obtain ⟨hc,hd⟩ := hs _ (hf i hi)
      by_contra hh
      apply hU
      refine ⟨i,ha,f i,?_,hb,hh,hf i hi,hd⟩
      have hi' := (mem_filter.mp (mem_sdiff.mp hi).1).1
      simp only [Tail.axis,mem_Icc] at hi' hc ⊢
      omega
    intro i hi j hj he
    by_contra hij
    obtain ⟨ha,hb,hs,_⟩ := active i hi
    obtain ⟨hc,hd,_⟩ := active j hj
    have hl := (hf i hi).join (he.symm ▸ hf j hj) hx hij
    exact hU ⟨i,ha,j,hc,hb,hd,hl,(hs _ hl).2⟩
  have hs : parts L x n ⊆ V ∪ (Y ∪ U) := by
    intro i hi
    by_cases hz : i ∈ Y ∪ U
    · exact mem_union_right _ hz
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hz⟩)
  have ht := (card_le_card hs).trans (card_union_le _ _)
  have hy := card_union_le Y U
  change (parts L x n).card ≤ Y.card + 2*U.card
  omega

theorem Good.robust (h : Good L x) (hb : Bright L d x) : ∃ K, Robust L d K x := by
  obtain ⟨K,hK⟩ := h.safe (2*(d+1))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hK.and (hb.and (eventually_ge_atTop K)))
  let M := K + 2*N
  refine ⟨M,fun m hm U hU => ?_⟩
  let n := m/2
  obtain ⟨hs,hd,hk⟩ := hN n (by unfold n; unfold M at hm; omega)
  have hp : Pair L K x m U := by
    by_contra hn
    have he := cover_size h.drawn hk (by unfold n;omega) U hn
    have hf := hd.trans (Nat.mul_le_mul_left (d+1) he)
    have hu : 4*(d+1)*U.card ≤ n := by
      rw [show 8*(d+1)*U.card = 2*(4*(d+1)*U.card) by ring] at hU
      unfold n
      omega
    linarith only [hs,hf,hu]
  obtain ⟨i,hi,k,hk',hi',hu,he,hh⟩ := hp
  exact ⟨i,hi,k,hk',hi',hu,he,(level_anti (show K ≤ M by unfold M;omega)).trans hh⟩

theorem Good.ready (h : Good L x) (d : ℕ) :
    ∀ᶠ K : ℕ in atTop, Ready L d K x := by
  suffices ∃ K, Ready L d K x from by
    obtain ⟨K,hK⟩ := this
    filter_upwards [eventually_ge_atTop K] with n hn
    exact hK.mono hn
  by_cases hb : Bright L d x
  · obtain ⟨K,hK⟩ := h.robust hb
    exact ⟨K,fun _ => hK,fun hh => (hh hb).elim⟩
  obtain ⟨K,hK⟩ := h.scarce hb
  exact ⟨K,fun hh => (hb hh).elim,fun _ => hK⟩

end Column
end Drawing
end Directions.BandGap.Lift.Rank.Wild
