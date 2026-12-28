module

public import Directions.Conic.WireUnits

/-!
# A filled window with monotone gaps supplies a mark
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep
variable {F G H D E : ℕ → ℝ} {α β γ δ u₁ u₂ : ℝ}
variable {Q R : ℕ → ℂ} {L J : ℂ → ℝ} {θ : Shade} {side : Bool}

def Fills (P X : Finset ℂ) (Q : ℕ → ℂ) (L : ℂ → ℝ) :=
  ∀ z∈P, L (Q 0)≤L z → L z≤L (Q 193) → z∈X

theorem mark_forward (hx : Full P X) (hd : Distinct X Q 193) (hl : Law Q 192 γ)
    (hb : β≠0) (h : Climbs (proj α β ∘ Q)) (hr : Rises (dif (proj α β ∘ Q)))
    (hf : Fills P X Q (proj α β)) (hs : Straight (re ∘ Q)) :
    ∃ t, Mark P X (Q 96) (Q 97) t := by
  let J := proj α β
  let d := dif (J ∘ Q) 96
  have he : 0<d := h _ (by decide)
  have hn : dif (re ∘ Q) 96≠0 := hs.1.elim (fun hh => (hh _ (by decide)).ne') (fun hh => (hh _ (by decide)).ne)
  obtain ⟨hu,hv⟩ := normal_rise h hr
  obtain ⟨ha,hc⟩ := normal_reference (J:=re) hs.1 hs.2
  rw [unit_re] at ha hc
  have hw : dif (unit J Q ∘ Q) 96=1 := (unit_gap J Q 96).trans (div_self he.ne')
  have hw' : dif (horizontal (Q 96) (Q 97) ∘ Q) 96=1 := by
    rw [←unit_re,unit_gap,div_self hn]
  have hl' : Rec (dif (unit J Q ∘ Q)) γ 192 := by
    rw [show J=proj α β from rfl,unit_view]
    exact hl _ _
  obtain ⟨θ,hθ⟩ := choose_grade hu ha hl' (hl _ _) hw hw' hv hc
  have hs' : ∃ side, RaySide side (β/d) := by
    rcases lt_or_gt_of_ne (div_ne_zero hb he.ne') with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  obtain ⟨side,hside⟩ := hs'
  refine ⟨(θ,side),Q,unit J Q,γ,β/d,hx,hd,rfl,rfl,⟨⟨_,unit_view Q α β⟩,hw⟩,hside,hu,?_,hθ⟩
  intro z hz hh₁ hh₂
  exact hf _ hz ((div_le_div_iff_of_pos_right he).mp hh₁)
    ((div_le_div_iff_of_pos_right he).mp hh₂)

theorem mark_window (hx : Full P X) (hd : Distinct X Q 193) (hl : Law Q 192 γ)
    (hb : β≠0) (h : Climbs (proj α β ∘ Q)) (hr : Steady (dif (proj α β ∘ Q)))
    (hf : Fills P X Q (proj α β)) (hs : Straight (re ∘ Q)) :
    ∃ t, Mark P X (Q 96) (Q 97) t ∨ Mark P X (Q 97) (Q 96) t := by
  rcases hr with hu|hu
  · obtain ⟨t,ht⟩ := mark_forward hx hd hl hb h hu hf hs
    exact ⟨t,.inl ht⟩
  let J := proj α β
  let V := proj (-α) (-β)
  have he (z) : V z= -J z := by unfold V J proj;ring
  have hv (i) (hi : i≤192) : dif (V ∘ reverseBlock Q) i=dif (J ∘ Q) (192-i) := by
    have hh := flip_gap (J ∘ Q) hi
    simp only [dif,Function.comp_apply,reverseBlock,he] at hh ⊢
    linarith only [hh]
  have hc : Climbs (V ∘ reverseBlock Q) := by
    intro i hi
    rw [hv _ hi]
    exact h _ (by omega)
  have hc' : Rises (dif (V ∘ reverseBlock Q)) := by
    intro i j hij hj
    rw [hv _ (by omega),hv _ hj]
    exact hu _ _ (by omega) (by omega)
  have ha : Fills P X (reverseBlock Q) V := by
    intro z hz h₀ h₁
    rw [he,he,neg_le_neg_iff] at h₀ h₁
    exact hf _ hz h₁ h₀
  obtain ⟨t,ht⟩ := mark_forward hx hd.rev hl.rev (neg_ne_zero.mpr hb) hc hc' ha hs.rev
  exact ⟨t,.inr ht⟩

end Wiring

end Directions
