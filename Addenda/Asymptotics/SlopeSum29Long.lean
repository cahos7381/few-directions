module

public import Addenda.Asymptotics.SlopeSum29Cover

/-!
# The small sumset obstruction for long pairs

The order of the choices matters. First fix the number of elements
in a short interval. Then choose the magnification and reach. Finally
use the bounded number of corrections to solve for a usable scale.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.SlopeSum

open scoped Classical Pointwise

open BandGap.Escape28.Clock BandGap.Escape28.Clock.Focus

variable {S T A B U V X Y F : Finset ℝ} {x y a b t u v g : ℝ}
    {L K M N n r q C H R i j : ℕ}


open Steps Burst
variable {D : ℕ}

theorem one_bound (hd : 2 ≤ D) {B : ℕ} (hb : 0 < B)
    (hC : 0 < C) (hq : 0 < q) (H : ℕ) :
    ∃ R N : ℕ, 1 ≤ R ∧
    ∀ P : Finset ℂ, Wiring.Regular P → Bounded P B → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬Chief P D →
      ∀ Y F, Approx (slopeSet P) Y F C P.card → ∀ g, Scale Y F H R g →
      ∀ E : Finset (ℂ × ℂ), (∀ e ∈ E, Long P B e) → q*E.card < P.card^2 := by
  let L := rate q C
  have hq' : 0 < 2*q := by positivity
  have hA : 0 < 2*H*C+1 := by omega
  choose M J N _ hJ _ ho using fun p : ℕ => no_cover (Fin (slots C H)) hd hb hA
    (show 0 < 2*(L+1)*(max 2 p) by positivity) hq'
  obtain ⟨a,ha⟩ := usable J hJ H
  let I := range (a+1)
  refine ⟨4*(L*I.sup M+1),I.sup N,by omega,fun P hp hP hn hm hc Y F h g hs E he => ?_⟩
  obtain ⟨p,hp',hp₀,hk⟩ := ha Y g hs.pos hs.count
  have hi : p ∈ I := mem_range.mpr (Nat.lt_succ_of_le hp')
  have ht : 4*(L*M p+1) ≤ 4*(L*I.sup M+1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (le_sup (f:=M) hi)) _)
  obtain ⟨f,hf⟩ := letters h hs p
  obtain ⟨G,hG,hw,hg⟩ := slower hp (E:=E) (fun e hx => (he e hx).mem) hC q h.budget
  have hu : 2*q*G.card < P.card^2 := by
    apply ho p P hp hP ((le_sup (f:=N) hi).trans hn) hm hc (fun _ => (p:ℝ)/g)
    intro e hx
    have hl := he e (hG hx)
    have hx' := hl.direction
    have hh := hg e hx
    have hg' := hs.pos
    have hp₁ : 0 < p := by omega
    refine ⟨⟨hl,by positivity,?_,?_⟩,f,hh.covers h hs hp₀ hk hf hx' ht⟩
    · intro r _ y hy hr
      obtain ⟨h₁,h₂⟩ := hs.density h hx' hp₁ r y hy hr
      have hh' := Nat.mul_le_mul_right (r+1) (Nat.le_succ (2*H*C))
      exact ⟨h₁.trans (Nat.add_le_add_left hh' _),h₂.trans (Nat.add_le_add_left hh' _)⟩
    rw [max_eq_right hp₀]
    exact hh.calm h hs hx' (show 2*(L*M p+1) ≤ 4*(L*I.sup M+1) by omega) p
  linarith only [hu,hw]

theorem obstruction (hd : 2 ≤ D) {B : ℕ} (hb : 0 < B)
    (hC : 0 < C) (hq : 0 < q) :
    ∃ N : ℕ,
    ∀ P : Finset ℂ, Wiring.Regular P → Bounded P B → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬Chief P D →
      ∀ Y F, Approx (slopeSet P) Y F C P.card →
      ∀ E : Finset (ℂ × ℂ), (∀ e ∈ E, Long P B e) → q*E.card < P.card^2 := by
  choose R N hr h using one_bound hd hb hC hq
  obtain ⟨a,b,ha⟩ := scales C R hr
  let I := range (a+1)
  refine ⟨b+I.sup N,fun P hp hP hn hm hc Y F hh => ?_⟩
  obtain ⟨H,hi,_,g,hs⟩ := ha _ _ _ _ (by omega) hh
  have hl := le_sup (f:=N) (show H ∈ I from mem_range.mpr (Nat.lt_succ_of_le hi))
  exact h H P hp hP (by omega) hm hc Y F hh g hs

end Directions.SlopeSum
