/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleRadialClass

/-!
# A common radial scale without an endpoint choice
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {A₀ : ℝ} {E : Finset (ℂ × ℂ)} {g : Test}

def Along (g : Test) (P : Finset ℂ) (S T : ℕ) (A : ℝ) (x y : ℂ) :=
  ∃ u ∈ P, x ≠ u ∧ length P (x,u) y*T ≤ (lines P).card ∧
    ∃ (ρ : ℝ) (Z : Finset ℂ), 0 ≤ ρ ∧ 64*(ρ*(32*A)^2) ≤ 1 ∧ Z ⊆ P ∧
      (∀ z ∈ Z, x ≠ z → tick P x z = tick P x u ∧ reach x z ≤ ρ*reach x y) ∧
      Lens P S (length P (x,u) y*T) (tick P x y) (tick P x u) (ρ*(32*A)^2) ∧
      (∀ Q : Finset ℂ, Z ⊆ Q → Q ⊆ P → (x,u) ∈ g Q)

def sweeps (g : Test) (P : Finset ℂ) (S T L : ℕ) (A : ℝ) :=
  P.offDiag.filter fun e => Support P A L e ∧ Along g P S T A e.1 e.2

def radialShelf (g : Test) (P : Finset ℂ) (S T L : ℕ) (A : ℝ) (k j : ℕ) :=
  (sweeps g P S T L A).filter fun e => Broad P A k e.1 e.2 ∧ width P A k e.1 e.2 = j

theorem shelf_radial (hc : Rank.Projection.Clean P) (hA : 1 ≤ A₀)
    (hs : 0 < S) (g : Test) (T L k j : ℕ) :
    Pass g P S T (radialShelf g P S T L A₀ k j) := by
  rintro ⟨x,y⟩ he
  obtain ⟨he,hb,hy⟩ := mem_filter.mp he
  obtain ⟨hh,_,u,hu,hxu,ht,ρ,Z,hρ,hr,hz,hc',hl,hg⟩ := mem_filter.mp he
  obtain ⟨hx,_,_⟩ := mem_offDiag.mp hh
  refine ⟨u,hu,ht,?_⟩
  intro p hp hclose
  obtain ⟨hp,_,hk⟩ := mem_filter.mp hp
  obtain ⟨hh,_⟩ := mem_filter.mp hp
  obtain ⟨_,hp,hxp⟩ := mem_offDiag.mp hh
  have hn := width_le hx hA hb (hy.trans hk.symm)
  apply hg _ _ (filter_subset ..)
  intro z hz'
  by_cases he : x = z
  · subst z
    exact mem_filter.mpr ⟨hx,by simp [Close]⟩
  obtain ⟨ht,hz₀⟩ := hc' _ hz' he
  have hw : reach x z ≤ ρ*(32*A₀)^2*reach x p := by
    rw [mul_assoc]
    exact hz₀.trans (mul_le_mul_of_nonneg_left hn hρ)
  have hn' : reach x p ≤ 32*reach x p := by linarith [reach_nonneg x p]
  apply Lens.sector _ hc hs hx hp (hz hz') hxp he (hc.re_ne hx hp hxp) hn' hw hr hclose
  rwa [ht]

def radialPrice (q L : ℕ) := radialCost q (2304*q) L

theorem radial_loss (hc : Rank.Projection.Clean P) (hA : 1 ≤ A₀)
    (hb : LineBound P B) (hq : 0 < q) (hn : 18*q*B ≤ P.card) (hn' : 0 < P.card)
    (he : E ⊆ P.offDiag) (hh : ∀ e ∈ E, Support P A₀ L e)
    (hs : ∀ e ∈ E, ¬Broad P A₀ (radialPrice q L) e.1 e.2) :
    q*E.card ≤ 3*P.card^2 := by
  let U := E.filter (Short P (2304*q))
  let V := Rich.richPairs P (2304*q)
  have hu : U.card*q ≤ 2*P.card^2 :=
    narrow hc hA hn' hq (K:=2304*q) (fun _ h => (mem_filter.mp h).2)
      (fun _ h => hh _ (mem_filter.mp h).1) (fun _ h => hs _ (mem_filter.mp h).1)
  have hv : q*V.card ≤ P.card^2 := rich_charge hq hb hn
  have h : E ⊆ U ∪ V := by
    intro e hh
    by_cases ht : 2304*q ≤ Rich.occupancy P e.1 e.2
    · exact mem_union_right _ (mem_filter.mpr ⟨he hh,ht⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hh,he hh,lt_of_not_ge ht⟩)
  have ht := Nat.mul_le_mul_left q ((card_le_card h).trans (card_union_le ..))
  rw [mul_add,mul_comm q U.card] at ht
  omega

theorem sweep_bound (q : ℕ) (hc : Rank.Projection.Clean P) (hA : 1 ≤ A₀)
    (hb : LineBound P B) (hh : 18*(4*(q+1))*B ≤ P.card)
    (hs : 0 < S) (hn : S ≤ P.card)
    (h : ∀ E : Finset (ℂ × ℂ), E ⊆ P.offDiag → Pass g P S T E →
      4*(q+1)*(radialPrice (4*(q+1)) L+1)*E.card < P.card^2) :
    q*(sweeps g P S T L A₀).card < P.card^2 := by
  let a := 4*(q+1)
  let k := radialPrice a L
  let U := (sweeps g P S T L A₀).filter fun e => ¬Broad P A₀ k e.1 e.2
  let V := radialShelf g P S T L A₀ k
  have h₁ : sweeps g P S T L A₀ ⊆ U ∪ (range (k+1)).biUnion V := by
    intro e he
    by_cases ht : Broad P A₀ k e.1 e.2
    · exact mem_union_right _ (mem_biUnion.mpr ⟨_,width_bound P _ k e.1 e.2,
        mem_filter.mpr ⟨he,ht,rfl⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨he,ht⟩)
  have h₂ : a*(∑ i ∈ range (k+1), (V i).card) ≤ P.card^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k+1 by omega)
    rw [←mul_assoc,mul_comm (k+1),mul_sum]
    calc
      _ ≤ ∑ _ ∈ range (k+1), P.card^2 := by
        apply sum_le_sum
        intro i _
        exact (h _ (fun _ he => (mem_filter.mp (mem_filter.mp he).1).1)
          (shelf_radial hc hA hs g T L k i)).le
      _ = _ := by rw [sum_const,smul_eq_mul,card_range]
  have h₃ : a*U.card ≤ 3*P.card^2 :=
    radial_loss hc hA hb (show 0 < a by unfold a;omega) hh (hs.trans_le hn)
      (fun _ h => (mem_filter.mp (mem_filter.mp h).1).1)
      (L:=L) (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2.1)
      (fun _ h => (mem_filter.mp h).2)
  have h' := Nat.mul_le_mul_left a ((card_le_card h₁).trans
    ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _)))
  rw [mul_add] at h'
  have ha : a*(sweeps g P S T L A₀).card ≤ 3*P.card^2+P.card^2 :=
    h'.trans (Nat.add_le_add h₃ h₂)
  unfold a at ha
  rw [mul_assoc,add_mul,one_mul] at ha
  by_cases he : (sweeps g P S T L A₀).card = 0
  · rw [he,mul_zero];exact pow_pos (hs.trans_le hn) _
  omega

end Directions.BandGap.Lift.Angles
