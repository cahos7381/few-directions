module

public import Directions.Conic.WireBoard

/-!
# Motion of a branch between the two endpoint columns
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
variable {T : ℕ} {U : Finset (Path P r)} {a₀ a₁ : Path P r}
variable {v₀ v₁ : Slot P r} {D Z : Finset (Slot P r)} {L : ℕ}

namespace Board
variable (G : Board P)

def motion (f : ℕ → ℕ) (v : Slot P r) :=
  Sweep.gap (travel f (G.source v)) (travel f (G.target v))

theorem motion_le (hP : Regular P) (a : Path P r) (f : ℕ → ℕ) :
    (∑ i∈range r,G.motion f (a,i)) ≤ travel f P.card := by
  let h := fun i => travel f (G.atCol a i)
  have he (i) : G.motion f (a,i)=Sweep.gap (h i) (h (i+1)) := by
    rw [motion,source_eq,target_eq]
  simp_rw [he]
  change travel h r ≤ _
  have hl (i) (hi : i≤r) : h i≤travel f P.card :=
    travel_mono f (G.endpoint hP a hi).1.le
  rcases G.walk hP a with hm|hm
  · have hh (i : ℕ) (hi : i≤r) : travel h i ≤ h i := by
      induction i with
      | zero => simp [travel]
      | succ i ih =>
        have ht : h i≤h (i+1) := travel_mono f (hm _ _ (by omega) hi).le
        have := ih (by omega)
        rw [show travel h (i+1)=travel h i+Sweep.gap (h i) (h (i+1)) from sum_range_succ ..]
        unfold Sweep.gap
        omega
    exact (hh r le_rfl).trans (hl _ le_rfl)
  have hh (i : ℕ) (hi : i≤r) : travel h i+h i ≤ h 0 := by
    induction i with
    | zero => simp [travel]
    | succ i ih =>
      have ht : h (i+1)≤h i := travel_mono f (hm _ _ (by omega) hi).le
      have := ih (by omega)
      rw [show travel h (i+1)=travel h i+Sweep.gap (h i) (h (i+1)) from sum_range_succ ..]
      unfold Sweep.gap
      omega
  exact le_trans (Nat.le_add_right _ _) ((hh r le_rfl).trans (hl _ (Nat.zero_le _)))

def change (U : Finset (Path P r)) (v : Slot P r) :=
  G.motion ((G.frame U).low v.1) v + G.motion ((G.frame U).high v.1) v

theorem change_le (hP : Regular P) (U : Finset (Path P r)) :
    (∑ v∈sites U,G.change U v)≤156*U.card^2 := by
  rw [sites,sum_product]
  have he (a) (ha : a∈U) : (∑ i∈range r,G.change U (a,i)) ≤ 156*U.card := by
    have ht := (G.frame U).variation (G.stable U) ha
    rw [frame_mass] at ht
    rw [show 156=2*78 by decide]
    simp only [change,sum_add_distrib]
    exact le_trans (Nat.add_le_add (G.motion_le hP a _) (G.motion_le hP a _)) ht
  apply (sum_le_sum he).trans_eq
  rw [sum_const,smul_eq_mul]
  ring

theorem at_intermediate (f : ℕ → ℕ) (v : Slot P r) (t : ℕ)
    (ht : G.source v ≤ t ∧ t≤G.target v ∨ G.target v≤t ∧ t≤G.source v) :
    Sweep.gap (f (G.source v)) (f t)≤G.motion f v := by
  unfold motion
  rcases ht with ⟨hx,hy⟩|⟨hx,hy⟩
  · have := (travel_bound f hx).trans (travel_mono f hy)
    unfold Sweep.gap at *
    omega
  have := travel_bound f hy
  have := travel_mono f hx
  unfold Sweep.gap at *
  omega

end Board

end Wiring

end Directions
