module

public import Addenda.Angles.AngleSieveStep

/-!
# Bounding every least representative by a descending chain of distinct residues
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleSieve

open scoped Classical
open AngleGrid AngleRay
variable {ι : Type} {a i j k l : ι} {t : ℤ} {M N J K d u m n b : ℕ}
  {f g : ι → ℝ} {z v w : ι → ℤ}
variable {S B : Set ℕ} {h H T L : ℕ}

def stairs (S : Set ℕ) (h N : ℕ) := (range (N+1)).filter (least S h)

theorem on_stairs : N∈stairs S h L ↔ N≤L ∧ least S h N := by
  simp only [stairs,mem_filter,mem_range,Nat.lt_succ_iff]

theorem stair_limit (S : Set ℕ) (N : ℕ) (hh : 0<h) :
    (stairs S h N).card≤h := by
  apply le_trans (b:=(range h).card) _ (card_range _).le
  apply Finset.card_le_card_of_injOn (fun t => t%h)
  · intro x _
    exact mem_range.mpr (Nat.mod_lt _ hh)
  intro x hx y hy he
  have ax := (on_stairs.mp hx).2
  have ay := (on_stairs.mp hy).2
  change x ≡ y [MOD h] at he
  exact le_antisymm (ax.2 _ ay.1 he.symm) (ay.2 _ ax.1 he)

theorem least.predecessor (ha : least S h (M+K)) (hm : M∈S) (hs : shift S K) :
    least S h M := by
  refine ⟨hm,fun u hu he => ?_⟩
  exact Nat.le_of_add_le_add_right (ha.2 _ (hs _ hu) (he.add_right K))

theorem least.stair_lt (ha : least S h N) (hm : M<N) :
    (stairs S h M).card<(stairs S h N).card := by
  apply Finset.card_lt_card
  refine ⟨fun v hv => ?_,fun he => ?_⟩
  · exact on_stairs.mpr ⟨(on_stairs.mp hv).1.trans hm.le,(on_stairs.mp hv).2⟩
  exact hm.not_ge (on_stairs.mp (he (on_stairs.mpr ⟨le_rfl,ha⟩))).1

def descends (S : Set ℕ) (H T : ℕ) := ∀ N∈S,H<N →
  ∃ M K : ℕ,N=M+K ∧ M∈S ∧ 0<K ∧ K≤T ∧ shift S K

theorem stair_bound (hs : descends S H T) (ha : least S h N) :
    N+T≤H+(stairs S h N).card*T := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hn : N≤H
    · have hp := Finset.card_pos.mpr (show (stairs S h N).Nonempty from
        ⟨N,on_stairs.mpr ⟨le_rfl,ha⟩⟩)
      exact Nat.add_le_add hn (Nat.le_mul_of_pos_left _ hp)
    obtain ⟨M,K,he,hm,hk,hb,hu⟩ := hs _ ha.1 (not_le.mp hn)
    subst N
    have hl := Nat.lt_add_of_pos_right (n:=M) hk
    have hh := ih _ hl (ha.predecessor hm hu)
    have hw := Nat.mul_le_mul_right T (show (stairs S h M).card+1≤_ from ha.stair_lt hl)
    rw [Nat.succ_mul] at hw
    omega

end AngleSieve

end Directions
