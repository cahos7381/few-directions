module

public import Directions.Conic.PencilAll
public import Directions.Conic.JamisonTurnDensity

/-!
# A necessary motion condition for counterexamples below the sharp threshold
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Directions.ViewPencils
open Grid

variable {D : Finset ℝ} {L R : ℕ} {u v w e f g : ℝ}

open Wiring Wiring.Sectors
variable {P : Finset ℂ} {a b c p q x y : ℂ} {K i j H d A N Q : ℕ}
  {E : Finset (ℂ × ℂ)} {t r : ℂ × ℂ}

theorem chief_fits (hg : General P) (hn : 2000≤P.card)
    (hm : 2*(lines P).card+3<3*P.card) (hc : Chief P 2) : Jet.fits P := by
  obtain ⟨A,ha,he,hl,-⟩ := hc
  apply Wiring.polygon_of_ellipse hg _ hn hm
  apply Corners.conic_rigid hg ha (by omega) he (by omega)
  nlinarith [show P.card ≤ 3*(2*A.card-(lines P).card) by omega]

theorem sharp_abundant (hq : 0<Q) :
    ∃ C N : ℕ, 0<C ∧ ∀ (P : Finset ℂ), General P → N≤P.card →
      2*(lines P).card+3<3*P.card → ¬Jet.fits P → ∀ H : ℕ, C*H^5≤P.card →
        Q*(sparse P H).card < P.card^2 := by
  obtain ⟨C,N,hc,h⟩ := abundant (d:=2) (by decide) hq
  refine ⟨C,max N 2000,hc,?_⟩
  intro P hg hn hm he
  obtain ⟨hn,hn'⟩ := max_le_iff.mp hn
  exact h P hg hn (by omega) (fun hx => he (chief_fits hg hn' hm hx))

theorem large_motion (hn : 2≤P.card) (hh : 0<H)
    (hs : 2*(sparse P H).card < P.card^2) :
    ∃ s : ℝ, s≠0 ∧ ∃ m : ℂ, (s≠1 ∨ m≠0) ∧ H≤(P.filter fun p => m+s•p∈P).card := by
  have he : ∃ t ∈ P.offDiag, t∉sparse P H := by
    by_contra! h
    have hi := card_le_card (show P.offDiag ⊆ sparse P H from fun t ht => h t ht)
    rw [offDiag_card] at hi
    have hq : P.card+P.card ≤ P.card*P.card := by nlinarith
    rw [sq] at hs
    omega
  obtain ⟨t,ht,he⟩ := he
  have hi : H≤(images P H t.1 t.2).card := le_of_not_gt fun h => he (mem_filter.mpr ⟨ht,h⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (hh.trans_le hi)
  obtain ⟨_,hne,s,hs,m,ht,_,hh⟩ := mem_filter.mp hx
  refine ⟨s,hs,m,?_,hh⟩
  by_contra! he
  obtain ⟨rfl,rfl⟩ := he
  exact hne (by simpa using ht.symm)

theorem threshold {C : ℕ} (hc : 0<C) (hn : C≤N) :
    ∃ H : ℕ, 0<H ∧ C*H^5≤N ∧ N<32*C*H^5 := by
  have h : ∃ r : ℕ, N<C*r^5 :=
    ⟨N+1,(Nat.lt_succ_self N).trans_le ((Nat.le_self_pow (by decide) _).trans
      (Nat.le_mul_of_pos_left _ hc))⟩
  let r := Nat.find h
  have hs : N<C*r^5 := Nat.find_spec h
  have hr : 2≤r := by
    by_contra! h
    have he := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (show r≤1 by omega) 5)
    rw [one_pow,mul_one] at he
    omega
  refine ⟨r-1,by omega,le_of_not_gt (Nat.find_min h (show r-1<r by omega)),hs.trans_le ?_⟩
  calc
    _ ≤ C*(2*(r-1))^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 32*C*(r-1)^5 := by ring

theorem necessary_motion :
    ∃ B N : ℕ, 0<B ∧ ∀ (P : Finset ℂ), General P → N≤P.card →
      2*(lines P).card+3<3*P.card → ¬Jet.fits P →
        ∃ s : ℝ, s≠0 ∧ ∃ m : ℂ, (s≠1 ∨ m≠0) ∧
           P.card < B*(P.filter fun p => m+s•p∈P).card^5 := by
  obtain ⟨C,N,hc,h⟩ := sharp_abundant (show 0<2 by decide)
  refine ⟨32*C,max (max N C) 2,by positivity,?_⟩
  intro P hg hn hm he
  obtain ⟨hn,hn'⟩ := max_le_iff.mp hn
  obtain ⟨hn,hi⟩ := max_le_iff.mp hn
  obtain ⟨H,hh,hu,hv⟩ := threshold hc hi
  obtain ⟨s,hs,m,hne,hq⟩ := large_motion hn' hh (h P hg hn hm he H hu)
  exact ⟨s,hs,m,hne,hv.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _))⟩

end Directions.ViewPencils
