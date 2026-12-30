/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.PacketBands

/-!
# A simultaneous contact estimate over any fixed finite list of classes
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

namespace Bands

variable {T R M N : ℕ} {A : Finset ℝ} {v : ℤ → ℝ} {f : ℤ → ℤ → ℤ} {x y : ℤ}

def faultsIn (v : ℤ → ℝ) (f : ℤ → ℤ → ℤ) (A : Finset ℝ) (N R T M : ℕ) :=
  (A ×ˢ A).biUnion fun p => faults v f p.1 p.2 N R T M

theorem faultsIn_mem (hx : x ∈ Tail.axis N) (hy : y ∈ Tail.axis N)
    (ha : v x ∈ A) (hb : v y ∈ A) (hv : v x ≠ v y) (ht : f x y ∈ Tail.axis T)
    (hn : ¬Quick v f R M x y) : (x,y) ∈ faultsIn v f A N R T M :=
  mem_biUnion.mpr ⟨(v x,v y),mem_product.mpr ⟨ha,hb⟩,mem_filter.mpr
    ⟨mem_product.mpr ⟨hx,hy⟩,rfl,rfl,hv,ht,hn⟩⟩

theorem bins (hM : M ≤ T) {S : ℕ} (hs : S ≤ 2*T) :
    M*(2*(S/M+1)+1) ≤ 7*T := by
  linarith only [Nat.div_mul_le_self S M,hM,hs]

theorem axis_bins (hM : M ≤ T) :
    M*(Tail.axis (T/M+1)).card ≤ 7*T := by
  rw [Tail.size_axis]
  exact bins hM (by omega)

theorem axis_lin (C : ℕ) (ht : 0 < T) :
    (Tail.axis (C*T)).card ≤ (2*C+1)*T := by
  rw [Tail.size_axis,add_mul,one_mul,mul_assoc]
  omega

theorem few_faults (hb : BetweenRows v f) (hs : ∀ i j, f i j = f j i)
    (A : Finset ℝ) (R C L q : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ T : ℕ in atTop,
      q*(faultsIn v f A (C*T) R (T+L) M).card < T^2 := by
  let c := (A ×ˢ A).card
  let M := 7*q*c*cost R*(2*C+1)+1
  have hm : 0 < M := Nat.succ_pos _
  refine ⟨M,hm,?_⟩
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop L] with T hT hL
  have ht := hm.trans_le hT
  let n := 2*((T+L)/M+1)+1
  have hh : (faultsIn v f A (C*T) R (T+L) M).card ≤ c*(n*(cost R*(2*(C*T)+1))) :=
    card_biUnion_le_card_mul _ _ _ (fun _ _ => faults_bound hm hb hs ..)
  have ha : 2*(C*T)+1 ≤ (2*C+1)*T := by simpa only [Tail.size_axis] using axis_lin C ht
  have hn : M*n ≤ 7*T := bins hT (by omega)
  apply Nat.lt_of_mul_lt_mul_left (a:=M)
  calc
    _ ≤ M*(q*(c*(n*(cost R*((2*C+1)*T))))) := by
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_left
      exact hh.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha)))
    _ = (M*n)*(q*c*cost R*(2*C+1)*T) := by ring
    _ ≤ (7*T)*(q*c*cost R*(2*C+1)*T) := Nat.mul_le_mul_right _ hn
    _ = 7*q*c*cost R*(2*C+1)*T^2 := by ring
    _ < M*T^2 := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)

end Bands

end Flow

end Directions.BandGap.Lift.Rank.Wild
