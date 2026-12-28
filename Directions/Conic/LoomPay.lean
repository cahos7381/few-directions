module

public import Directions.Conic.LoomWindow
public import Directions.Conic.SectorMass

/-!
A complete rectangle forces many marked pairs. Discarding rows
that ever encounter a mixed label avoids any metric buffering.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers
variable {P A B X V U T W : Finset ℂ} {i j t k u r s C : ℕ} {x y z : ℂ}

def width := 5024*65536

structure Sized (r s C u : ℕ) : Prop where
  widths : Widths 96 r C s
  room : 2^24*s ≤ r
  take : 32*width*u ≤ r

theorem Sized.pos (h : Sized r s C u) : 0 < s ∧ 0 < r := by
  have := h.widths.second.obs
  have := h.widths.first
  omega

theorem Sized.span_bound (h : Sized r s C u) (hp : Regular P)
    (hf : Full P X) {α : ℝ} (hi : Set.InjOn (level α) ↑P) (hs : Span P W α)
    (hn : W.card ≤ 2*(96*r)) (he : (W \ X).card ≤ 6*s) :
    64*((W \ marks P X width).card+1) ≤ r := by
  have hm := unmarked_span hp hf (show 0 < 65536 by decide) hi hs
  have := h.pos.1
  have := h.room
  unfold width
  omega

theorem many_ends {a b c d : ℕ} (hr : 0 < r)
    (ha : 3*r ≤ a) (hb : 3*r ≤ b)
    (hc : a*b ≤ 96*r*(c+d+1)) (he : 64*(d+1) ≤ r) : r ≤ 16*c := by
  apply Nat.le_of_mul_le_mul_left _ hr
  linarith only [Nat.mul_le_mul ha hb,hc,Nat.mul_le_mul_left r he,Nat.zero_le (r*c)]

theorem marked_rectangle (hp : Regular P)
    (ha : A ⊆ safe P i (i+96*r)) (hb : B ⊆ teamL P i (i+96*r))
    (hc : ∀ x ∈ A, ∀ y ∈ B, meeting P i (i+96*r) x y)
    (hna : 3*r ≤ A.card) (hnb : 3*r ≤ B.card)
    (h : Sized r s C u) :
    ∃ X ∈ bright P width u, (A ∩ marks P X width).Nonempty ∧
      r ≤ 16*(B ∩ marks P X width).card := by
  have hr := h.pos.2
  have h₁ := ha.trans (safe_sub ..)
  have h₂ : B ⊆ P := hb.trans (filter_subset ..)
  have hA : 0 < A.card := by omega
  have hB : 0 < B.card := by omega
  obtain ⟨X,hX,hE⟩ := whole_rectangle hp h₁ h₂
    ((safe_still hp _ _).mono ha) ((teamL_still hp _ _).mono hb) hc hna hnb h.widths
  obtain ⟨W,α,hα,hs,hw,hh⟩ := cut_interval hp ha hb hc (Nat.mul_pos hA hB)
  have hn := (card_le_card hw).trans (hull_size hp h₁ h₂ (card_pos.mp hA) (card_pos.mp hB) _ _)
  rw [Nat.add_sub_cancel_left] at hn
  have he := (card_le_card (sdiff_subset_sdiff hw (Subset.refl _))).trans hE
  have hv := h.span_bound hp hX hα hs hn he
  obtain ⟨ha',hb'⟩ := hh (marks P X width)
  rw [Nat.add_sub_cancel_left] at ha' hb'
  have hna' := many_ends hr hna hnb ha' hv
  have hnb' := many_ends hr hna hnb hb' hv
  refine ⟨X,bright_of_marks hX (by unfold width;positivity) ?_,card_pos.mp (by omega),hnb'⟩
  apply le_trans _ (card_le_card (inter_subset_right (s₁:=B)))
  linarith only [h.take,hnb']

def events (P : Finset ℂ) (u i j : ℕ) :=
  (tagged P width u).filter fun z => i ≤ tick P z.1 z.2 ∧ tick P z.1 z.2 < j

def charge (P : Finset ℂ) (u i j : ℕ) (x : ℂ) :=
  ((events P u i j).filter fun z => z.1 = x).card

theorem tags_pay (hX : X ∈ bright P width u) (hx : x ∈ marks P X width)
    (hc : ∀ y ∈ B, meeting P i j x y) :
    (B ∩ marks P X width).card ≤ charge P u i j x := by
  apply card_le_card_of_injOn (fun y => (x,y))
  · intro y hy
    obtain ⟨hb,hy⟩ := mem_inter.mp hy
    have hh : (x,y) ∈ tagged P width u :=
      mem_biUnion.mpr ⟨X,hX,mem_product.mpr ⟨hx,hy⟩⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hh,(hc _ hb).2⟩,rfl⟩
  exact fun _ _ _ _ h => (Prod.mk.inj h).2

theorem unpaid (hp : Regular P) (h : Sized r s C u)
    (ha : A ⊆ safe P i (i+96*r)) (hb : B ⊆ teamL P i (i+96*r))
    (hl : ∀ x ∈ A, 16*charge P u i (i+96*r) x < r) :
    (∑ a ∈ A, (B.filter (meeting P i (i+96*r) a)).card) ≤
      (P.card+P.card)*(3*r-1) := by
  by_contra! hd
  have ha' := ha.trans (safe_sub ..)
  have hb' : B ⊆ P := hb.trans (filter_subset ..)
  have hr := h.pos.2
  have hs := lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add (card_le_card ha')
    (card_le_card hb'))) hd
  obtain ⟨U,hU,V,hV,hU',hV',hc,_,_⟩ :=
    meeting_rectangle hp ha' hb' (by omega) ((safe_still hp _ _).mono ha)
      ((teamL_still hp _ _).mono hb) (by omega) hs
  obtain ⟨X,hX,⟨x,hx⟩,hv⟩ :=
    marked_rectangle hp (hU.trans ha) (hV.trans hb) hc hU' hV' h
  obtain ⟨hu,hx⟩ := mem_inter.mp hx
  exact (hl x (hU hu)).not_ge (hv.trans (Nat.mul_le_mul_left 16 (tags_pay hX hx (hc _ hu))))

theorem unsafe_card (hp : Regular P) (i j : ℕ) :
    (teamR P i j \ safe P i j).card ≤ (mixed P i j).card * (j-i) := by
  let bad (z : ℂ) := (teamR P i j).filter fun x => meeting P i j x z
  have hl (z) (hz : z ∈ mixed P i j) : (bad z).card ≤ j-i := by
    apply ordered_cap hp ((filter_subset ..).trans (filter_subset ..)) (mem_filter.mp hz).1
    · intro y hy
      rw [tick_symm]
      exact (mem_filter.mp hy).2.2
    exact fun y hy => ne_of_apply_ne _ (mem_filter.mp hy).2.1.ne'
  have hs : teamR P i j \ safe P i j ⊆ (mixed P i j).biUnion bad := by
    intro x hx
    obtain ⟨hx,hh⟩ := mem_sdiff.mp hx
    by_contra hn
    exact hh (mem_filter.mpr ⟨hx,fun z hz he =>
      hn (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hx,he⟩⟩)⟩)
  exact ((card_le_card hs).trans card_biUnion_le).trans ((sum_le_sum hl).trans_eq (by simp))

theorem clean_to_tags (hp : Regular P) (i : ℕ) (h : Sized r s C u) :
    (clean P i (i+96*r)).card ≤
      (P.card+P.card)*(3*r-1) + 1536*(events P u i (i+96*r)).card +
      (mixed P i (i+96*r)).card * (96*r)^2 := by
  let j := i + 96*r
  let U := safe P i j
  let V := teamL P i j
  let f := charge P u i j
  let A := U.filter fun x => 16*f x < r
  let E (x : ℂ) := (V.filter (meeting P i j x)).card
  have hv₀ : V ⊆ P := filter_subset _ _
  have hu₀ : U ⊆ teamR P i j := filter_subset _ _
  have he (x) (hx : x ∈ teamR P i j) : E x ≤ 96*r := by
    simpa only [Nat.add_sub_cancel_left] using
      row_le (i:=i) (j:=i+96*r) hp hv₀ (mem_filter.mp hx).1
  have h₁ : (∑ a ∈ A, E a) ≤ (P.card+P.card)*(3*r-1) :=
    unpaid hp h (filter_subset ..) (Subset.refl _) (fun _ hx => (mem_filter.mp hx).2)
  have h₂ : (∑ a ∈ U, f a) ≤ (events P u i j).card := by
    unfold f charge
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  have h₃ : (∑ a ∈ teamR P i j \ U, E a) ≤ (mixed P i j).card * (96*r)^2 := by
    apply (sum_le_sum (s:=teamR P i j \ U)
      (g:=fun _ => 96*r) (fun x hx => he x (mem_sdiff.mp hx).1)).trans
    rw [sum_const,smul_eq_mul,sq,← mul_assoc (mixed P i j).card]
    have hh := unsafe_card hp i (i+96*r)
    rw [Nat.add_sub_cancel_left] at hh
    exact Nat.mul_le_mul_right _ hh
  rw [clean_card]
  change (∑ a ∈ teamR P i j, E a) ≤ _
  rw [← sum_sdiff hu₀,add_comm]
  apply Nat.add_le_add _ h₃
  calc
    _ ≤ ∑ a ∈ U, ((if 16*f a < r then E a else 0) + 1536*f a) := by
      apply sum_le_sum
      intro a ha
      split
      · exact Nat.le_add_right _ _
      next h => exact (he a (hu₀ ha)).trans (by omega)
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,← mul_sum]
      exact Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂)
end Directions.Wiring.Sectors
