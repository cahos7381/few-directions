/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.WindowFill
public import Lift30.Incidence.CapMarksSpan
public import Lift30.Incidence.CapMarksTotals

/-!
# Choosing the finite scale before sampling any points
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.SpanCount

open Wiring Wiring.Sectors Observers Rank.Projection
variable {P X A Y U V W : Finset ℂ} {x y z p q : ℂ}
  {B D i j t r s K H L M k u : ℕ} {e f : ℂ × ℂ} {G : Finset (ℂ × ℂ)}

def markWidth (D : ℕ) := 5024*(32*D+1)

theorem mark_pos (D : ℕ) : 0 < markWidth D := by unfold markWidth; positivity

structure Scale (B D u r s : ℕ) : Prop where
  count : crossThreshold B D ≤ r
  part : crossFactor B D*s ≤ r
  large : 2*B < s
  room : 2^20*s ≤ r
  marks : 8*markWidth D*u ≤ r
  next : ∃ K, D*r = K*s ∧ crossThreshold B K ≤ s ∧ crossFactor B K*5 ≤ s

theorem scale (B D u : ℕ) : ∃ r s, Scale B D u r s := by
  let F := crossFactor B D + 2^20
  let K := D*F
  let s := 2*B+1 + crossThreshold B D + 8*markWidth D*u +
    crossThreshold B K + crossFactor B K*5
  have hf : 0 < F := by unfold F; positivity
  have he : 2*B+1 + crossThreshold B D + 8*markWidth D*u +
      crossThreshold B K + crossFactor B K*5 ≤ F*s := Nat.le_mul_of_pos_left _ hf
  refine ⟨F*s,s,?_,?_,?_,?_,?_,?_⟩
  · omega
  · exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  · unfold s; omega
  · exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  · omega
  exact ⟨K,(mul_assoc D F s).symm,by unfold s;omega,by unfold s;omega⟩

theorem Scale.pos (h : Scale B D u r s) : 0 < r := (crossThreshold_pos _ _).trans_le h.count

theorem Scale.usable {a b c : ℕ} (h : Scale B D u r s)
    (ha : a ≤ 2*(D*r)) (hb : b ≤ 2*s)
    (hc : (32*D+1)*c ≤ a + 10051*(32*D+1)*b + 10050*(32*D+1)) :
    4*c < r := by
  have hs : 1 ≤ s := by have := h.large; omega
  have he := h.room
  have hsmall : 16*(10051*b+10050) ≤ r := by norm_num at he;omega
  apply Nat.lt_of_mul_lt_mul_left (a:=32*D+1)
  have hh := Nat.mul_le_mul_left (32*D+1) hsmall
  have hr := h.pos
  change (32*D+1)*(4*c) < (32*D+1)*r
  linarith only [ha,hc,hh,hr,Nat.zero_le (D*r)]

theorem Center.marked {α : ℝ} (h : Center P i (i+D*r) r G U V W α)
    (hp : Clean P) (hb : LineBound P B) (hc : Scale B D u r s) :
    ∃ e ∈ G, e ∈ tagged P (markWidth D) u := by
  obtain ⟨K,hw,ha,hh⟩ := hc.next
  obtain ⟨X,hx,hg,hf⟩ := h.teams.fill hp hb h.left h.right hc.count hc.part hc.large hw ha hh
  have hl := h.teams.size hp (card_pos.mp (h.left.symm ▸ hc.pos))
    (card_pos.mp (h.right.symm ▸ hc.pos))
  rw [Nat.add_sub_cancel_left] at hl
  have he := hc.usable ((card_le_card h.enclosed).trans hl)
    ((card_le_card (sdiff_subset_sdiff h.enclosed (Subset.refl _))).trans hf)
    (CapMarks.unmarked_span hp.sep hx hg (by positivity : 0 < 32*D+1) h.inj h.span)
  let Z := marks P X (markWidth D)
  change 4*(W \ Z).card < r at he
  have hw' := h.many ∅ (by simp)
  rw [sdiff_empty] at hw'
  have hz : X ∈ bright P (markWidth D) u := by
    apply bright_of_marks hx (mark_pos _)
    change _ ≤ Z.card
    have h₀ := card_sdiff_add_card_inter W Z
    have h₁ := card_le_card (show W ∩ Z ⊆ Z from inter_subset_right)
    linarith only [hc.marks,he,hw',h₀,h₁]
  by_contra! hno
  have hg' := h.many Z (fun e he h' => hno _ he (mem_biUnion.mpr ⟨X,hz,mem_product.mpr h'⟩))
  omega

end Directions.BandGap.Lift.SpanCount
