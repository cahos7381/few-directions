module

public import Directions.Reduction.UngarWindow

/-!
# Each middle exchange reserves positions on both sides
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Ungar

open scoped Classical
open Wiring Grid
variable {P A B V U : Finset ℂ} {x y z p q a b c : ℂ} {t u d : ℝ}
  {m n k i j l r s h : ℕ} {f g : ℂ → ℕ} {E : Finset ℕ}

theorem sep.later (hp : sep P) (hh : P.card = 2*h) (hi : i < (slopeSet P).card)
    (hk : k ≤ amount P h i) (hb : k ≤ (slopeSet P).card) (hr : r < k) :
    circle P h i (k-r) (i+(slopeSet P).card+1+r) := by
  induction r with
  | zero =>
    rw [Nat.add_zero,Nat.sub_zero,hp.wrap hh (by omega),Nat.add_mod_right,Nat.mod_eq_of_lt hi]
    exact (hp.shift i).large' hp hh hk
  | succ r ih =>
    have he := ih (by omega)
    rw [show k-r=k-(r+1)+1 by omega] at he
    rw [← Nat.add_assoc]
    exact hp.forward hh (by omega) he (right_ne hi (by omega) (by omega))

theorem sep.earlier (hp : sep P) (hh : P.card = 2*h) (hi : i < (slopeSet P).card)
    (hk : k ≤ amount P h i) (hb : k ≤ (slopeSet P).card) (hr : r < k) :
    circle P h i (k-r) (i+(slopeSet P).card-r) := by
  induction r with
  | zero =>
    unfold circle
    rw [Nat.sub_zero,Nat.sub_zero,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
    exact (hp.shift i).large hp hh hk
  | succ r ih =>
    have he := ih (by omega)
    rw [show k-r=k-(r+1)+1 by omega,
      show i+(slopeSet P).card-r=i+(slopeSet P).card-(r+1)+1 by omega] at he
    exact hp.backward hh (by omega) he (left_ne hi (by omega) (by omega))

theorem sep.reach (hp : sep P) (hh : P.card = 2*h) (hi : i < (slopeSet P).card)
    (hk : k ≤ amount P h i) (hb : k ≤ (slopeSet P).card)
    (ht : s ∈ window (slopeSet P).card i k) :
    ∃ l, Band P h (slot P s) i (l+1) := by
  obtain ⟨t,ht',rfl⟩ := mem_image.mp ht
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp ht'
  by_cases he : i+(slopeSet P).card < t
  · let r := t-(i+(slopeSet P).card+1)
    have hr : r < k := by unfold r;omega
    have hu := hp.later hh hi hk hb hr
    rw [show i+(slopeSet P).card+1+r=t by unfold r;omega,show k-r=(k-r-1)+1 by omega] at hu
    exact ⟨_,hu⟩
  let r := i+(slopeSet P).card-t
  have hr : r < k := by unfold r;omega
  have hu := hp.earlier hh hi hk hb hr
  rw [show i+(slopeSet P).card-r=t by unfold r;omega,show k-r=(k-r-1)+1 by omega] at hu
  exact ⟨_,hu⟩

end Ungar

end Directions
