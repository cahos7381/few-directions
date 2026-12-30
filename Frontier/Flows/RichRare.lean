/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichQuad
public import Lift30.Flows.LiftStraight

/-!
# Exceptional points for a high multiplicity cutoff
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

open _root_.Directions.BandGap.Lift.Incidence Filter Function
open Directions.LatticeGap

variable {P : Finset ℂ} {Q F : ℤ → ℂ} {g : ℤ → ℤ → ℤ}
  {S X U Y Z E : Finset ℤ} {K n L m N H C B J A : ℕ} {x a b d e i j : ℤ}
  {v u z τ c : ℤ → ℝ} {δ : ℝ}

def pairCut (A : ℕ) := 2304*A^2+1

theorem pair_limit (hb : LineBound P B) (hn : 18*A^2*B < P.card)
    (hs : P.card ≤ A*m) :
    (richPairs P (pairCut A)).card < m^2 := by
  let K := pairCut A
  have hk : 0 < K := Nat.succ_pos _
  have hc : 2304*A^2 < K := Nat.lt_succ_self _
  have hp : 0 < P.card := by omega
  have h₁ := Nat.mul_lt_mul_of_pos_right hn (mul_pos hk hp)
  have h₂ := Nat.mul_lt_mul_of_pos_right hc (pow_pos hp 2)
  have h₃ := Nat.mul_le_mul_left (2*K) (Nat.pow_le_pow_left hs 2)
  have h₄ := Nat.mul_le_mul_left (2*A^2) (richPairs_size hb hk)
  change (richPairs P K).card < m^2
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2*K*A^2))
  linarith only [h₁,h₂,h₃,h₄]

def long (S : Finset ℤ) (Q : ℤ → ℂ) (K : ℕ) (x : ℤ) :=
  S.filter fun y => (Q x,Q y) ∈ richPairs (S.image Q) K

def rare (S : Finset ℤ) (Q : ℤ → ℂ) (K m : ℕ) :=
  S.filter fun x => m ≤ (long S Q K x).card

theorem rare_count (hi : Set.InjOn Q ↑S) (K m : ℕ) :
    (rare S Q K m).card*m ≤ (richPairs (S.image Q) K).card := by
  let R := rare S Q K m
  have hd : R.card*m ≤ (chain R (long S Q K)).card :=
    chain_lower (le_refl _) fun _ hx => (mem_filter.mp hx).2
  apply hd.trans
  apply card_le_card_of_injOn (fun v => (Q v.1,Q v.2))
  · rintro ⟨x,y⟩ h
    exact (mem_filter.mp (chain_mem.mp h).2).2
  rintro ⟨a,b⟩ h ⟨c,d⟩ h' he
  obtain ⟨ha,hb⟩ := chain_mem.mp h
  obtain ⟨hc,hd⟩ := chain_mem.mp h'
  exact Prod.ext (hi (mem_filter.mp ha).1 (mem_filter.mp hc).1 (congrArg Prod.fst he))
    (hi (mem_filter.mp hb).1 (mem_filter.mp hd).1 (congrArg Prod.snd he))

theorem rare_small (hi : Set.InjOn Q ↑S) (hb : LineBound (S.image Q) B)
    (hn : 18*A^2*B < S.card) (hs : S.card ≤ A*m) :
    (rare S Q (pairCut A) m).card < m := by
  rw [←card_image_of_injOn hi] at hn hs
  have h := (rare_count hi (pairCut A) m).trans_lt (pair_limit hb hn hs)
  rw [sq] at h
  exact lt_of_mul_lt_mul_right h (Nat.zero_le _)

theorem light_of_avoid (hi : Set.InjOn Q ↑S) (hx : x ∈ S) (hj : j ∈ S) (hne : x ≠ j)
    (hh : j ∉ long S Q K x) : shortEdge (S.image Q) K (Q x) (Q j) := by
  have he : Q x ≠ Q j := fun h => hne (hi hx hj h)
  apply (mate_count _ he).trans
  by_contra! hf
  exact hh (mem_filter.mpr ⟨hj,mem_filter.mpr ⟨mem_offDiag.mpr
    ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hj,he⟩,hf.le⟩⟩)

end Directions.BandGap.Lift.Rich
