module

public import Addenda.Limits.TraceNormalize
public import Directions.NearMinimum.FreePoles

/-!
# The smallest six-point count for a fixed circle sample
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound

theorem figures (hu : Phase.UnitSet A) (ha : 7 ≤ A.card)
    (hg : General (figure A u)) (hn : u ≠ 0) (ho : ‖u‖ ≠ 1) :
    twoAway (figure A u) ∧
    count (figure A u) 5 + 6*count (figure A u) 6 + A.card.choose 5 = (A.card+2).choose 5 ∧
    count (figure A u) 6 = (diameters A).card.choose 2 + extra A (code u) := by
  have p := figure_pair hu hg hn ho
  have he := figure_out hu ho
  have hf := p.full (by omega) he
  have hc := size hu hn ho
  refine ⟨?_,by rw [←hc];exact hf.identity hg ha (by rw [he];exact card_le_two),
    p.formula ha he⟩
  intro X hx hq
  by_cases ht : 5 ≤ (A ∩ X).card
  · have := card_le_card (hf.inside hx hq ht)
    omega
  have hs : X \ A ⊆ figure A u \ A := sdiff_subset_sdiff hx (Subset.refl _)
  have h₂ := card_le_card hs
  rw [he] at h₂
  have hh := h₂.trans card_le_two
  have hx' := card_inter_add_card_sdiff X A
  rw [inter_comm] at hx'
  omega

theorem many_minimal (hu : Phase.UnitSet A) (ha : 7 ≤ A.card) {U : Set ℂ}
    (ho : IsOpen U) (hne : U.Nonempty) (ho' : ∀ z ∈ U, ‖z‖ ≠ 1) :
    ∃ S : Set ℝ, Cardinal.mk S = Cardinal.continuum ∧ ∃ f : ℝ → ℂ, Set.InjOn f S ∧
      ∀ t ∈ S, f t ∈ U ∧ General (figure A (f t)) ∧ twoAway (figure A (f t)) ∧
      (figure A (f t)).card = A.card+2 ∧
      (lines (figure A (f t))).card = (lines A).card+(both A).card+1 ∧
      count (figure A (f t)) 6 = (diameters A).card.choose 2 := by
  obtain ⟨S,hs,f,hi,h⟩ := Moving.fresh_family (insert 0 (both A ∪ axes A)) ho hne
  refine ⟨S,hs,f,hi,fun t ht => ?_⟩
  obtain ⟨hu',hf⟩ := h t ht
  obtain ⟨hg,hn,hb⟩ := minimal ha hu hf (ho' _ hu')
  exact ⟨hu',hg,(figures hu ha hg hn (ho' _ hu')).1,hb⟩

theorem puncture (hn : 9 ≤ n) :
    ∃ A : Finset ℂ, Phase.UnitSet A ∧ A.card+2 = n ∧
      (lines A).card+(both A).card+4 = 2*n+2*(n%2) ∧
      (diameters A).card = (n-2)/2 := by
  let h := n-2+n%2
  have hh : 0 < h := by unfold h;omega
  have he : Even h := by rw [Nat.even_iff];unfold h;omega
  have hl := card_roots hh
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq (show n-2 ≤ (roots h).card by rw [hl];unfold h;omega)
  have hu : Phase.UnitSet A := fun _ hx => roots_unit hh (hA hx)
  have hp := OneLayer.of_dense hh hA (by unfold h;omega)
  have hd : (lines A).card = h := by rw [card_lines,hp.card hh]
  have ht : (both A).card ≤ h := (card_le_card (double hh he hA)).trans hl.le
  have hb : A.card ≤ (both A).card := card_le_card subset_union_left
  have hc := diam_count (show 0 ∉ A from fun hm => unit_ne (hu _ hm) rfl)
  rw [←imbalance_card,imbalance] at hc
  refine ⟨A,hu,by omega,?_,?_⟩ <;> unfold h at * <;> omega


theorem sharp (hn : 9 ≤ n) :
    ∃ P A : Finset ℂ, P.card = n ∧ General P ∧ A ⊆ P ∧ OnConic A ∧
      P.card = A.card+2 ∧ twoAway P ∧
      (lines P).card+3 = 2*n+2*(n%2) ∧ count P 6 = ((n-2)/2).choose 2 ∧
      count P 5 + 6*((n-2)/2).choose 2 + (n-2).choose 5 = n.choose 5 := by
  obtain ⟨A,hu,ha,hm,hd⟩ := puncture hn
  obtain ⟨u,hb,hf⟩ := fresh_open (insert 0 (both A ∪ axes A))
    (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1/2)) ⟨0,Metric.mem_ball_self (by norm_num)⟩
  rw [Metric.mem_ball,dist_zero_right] at hb
  have ho : ‖u‖ ≠ 1 := by linarith
  have hc : 7 ≤ A.card := by omega
  obtain ⟨hg,hn',hs,h₁,h₂⟩ := minimal hc hu hf ho
  obtain ⟨hw,h₃,_⟩ := figures hu hc hg hn' ho
  have ht := (figure_pair hu hg hn' ho).full (by omega) (figure_out hu ho)
  refine ⟨figure A u,A,hs.trans ha,hg,Trim.sub ..,ht.curve,hs,hw,by omega,by rw [h₂,hd],?_⟩
  rwa [h₂,hd,ha,show A.card = n-2 by omega] at h₃

end Trace

end Directions
