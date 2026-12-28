module

public import Directions.NearMinimum.SpreadCharge

/-!
# Peeling uses whole triangles, arbitrary observation sets, and no ordering
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

namespace Spread

variable {I : Finset ℕ} {R : ℕ → Finset Key} {P S O X Y : Finset ℂ}
    {D : Finset ℝ} {i j n r k b q c m N H J K L T W s α β : ℕ}
    {A B : Shape} {z u : Coeff} {p l x y : ℂ} {w μ t : ℝ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {Q : ℕ × ℂ → Coeff}

    {U V : ℕ → Finset ℂ} {d : Tri} {G : ℕ × ℂ → Finset ℂ}

theorem peel (a : Diagram P I) (hf : Diffuse a V n) (hm : 8*n ≤ mass I V)
    (hx : X ⊆ P) (hk : X.card ≤ (k+1)*b) :
    ∃ U : ℕ → Finset ℂ, (∀ i ∈ I, U i ⊆ V i ∩ X) ∧ a.Thin U (b+4*k) ∧
      fee (mass I V) n I.card*mass I (restrictTo V X) ≤
        fee (mass I V) n I.card*mass I U + allowance a X (mass I V) n := by
  have base (k) (X : Finset ℂ) (h : ∀ z : Coeff, z ≠ 0 → (locus X z).card ≤ b) :
      a.Thin (restrictTo V X) (b+4*k) := by
    intro i hi z hz _
    exact (card_le_card (filter_subset_filter _ (show V i ∩ X ⊆ X from inter_subset_right))).trans
      ((h z hz).trans (Nat.le_add_right ..))
  induction k generalizing X with
  | zero =>
    rw [zero_add,one_mul] at hk
    exact ⟨restrictTo V X,fun _ _ => Subset.refl _,base _ _ (fun z _ =>
      (card_le_card (locus_subset _ z)).trans hk),Nat.le_add_right ..⟩
  | succ k ih =>
    by_cases h : ∀ z : Coeff, z ≠ 0 → (locus X z).card ≤ b
    · exact ⟨restrictTo V X,fun _ _ => Subset.refl _,base _ _ h,Nat.le_add_right ..⟩
    push Not at h
    obtain ⟨z,hz,h₁⟩ := h
    have he := card_sdiff_add_card_eq_card (locus_subset X z)
    have hn : (X \ locus X z).card ≤ (k+1)*b := by rw [Nat.succ_mul] at hk;omega
    obtain ⟨U,hs,hu,ht⟩ := ih (sdiff_subset.trans hx) hn
    refine ⟨_,restore_sub a z hs,?_,?_⟩
    · rw [Nat.mul_succ,←add_assoc]
      exact restore_thin a V z hx hu
    have hl := spend a hf hm hx hz (card_pos.mp (by omega))
    have hcost := congrArg (fun t => fee (mass I V) n I.card * t) (restore_mass a z hs)
    simp only [mul_add] at hcost
    omega

theorem prune (a : Diagram P I) (hf : Diffuse a V O.card)
    (hm : 8*O.card ≤ mass I V) (ho : O ⊆ P) (hn : 0 < O.card)
    (hr : 0 < I.card) (hs : ∀ i ∈ I, V i ⊆ O) (hb : O.card ≤ b^2) :
    ∃ U : ℕ → Finset ℂ, (∀ i ∈ I, U i ⊆ V i) ∧ a.Thin U (5*b) ∧ mass I V ≤ 2*mass I U := by
  obtain ⟨U,hU,ht,hl⟩ := peel a hf hm ho (k:=b) (b:=b) (by nlinarith)
  rw [show b+4*b=5*b by omega] at ht
  refine ⟨U,fun i hi => (hU i hi).trans inter_subset_left,ht,?_⟩
  have hz : mass I (restrictTo V O) = mass I V := sum_congr rfl (fun i hi =>
    congrArg card (inter_eq_left.mpr (hs i hi)))
  rw [hz] at hl
  have hh : (pool a O).card ≤ I.card^2 :=
    (card_le_card (show pool a O ⊆ I.offDiag from filter_subset ..)).trans
      (by rw [offDiag_card,sq];omega)
  have hm' : 0<mass I V := by omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*O.card*I.card^2*(mass I V)^2 by positivity)
  unfold allowance fee at hl
  linarith only [hl,Nat.mul_le_mul_left ((mass I V)^3*O.card) hh]

end Spread

end Views

end Directions
