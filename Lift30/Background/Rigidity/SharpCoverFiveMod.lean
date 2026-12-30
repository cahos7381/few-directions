module

public import Lift30.Background.Rigidity.SharpCoverFifthRow

/-!
# The residue table for the fivefold identity
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure.Cover

open scoped Classical Pointwise
open Energy Incidence CompleteViews.Rates
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}
variable {c d p q : G} {l i j : ℕ}
variable {H X Y U V : Finset G}
theorem c5_congr (hn : n ≡ u [MOD 5]) (hb : b ≡ v [MOD 5]) :
    constant5 n b ≡ constant5 u v [MOD 5] := by
  unfold constant5
  have h₂ : 2 ≡ 2 [MOD 5] := Nat.ModEq.rfl
  exact (((h₂.mul (hn.pow 3)).add (h₂.mul (hn.pow 2))).add
    (h₂.mul hn)).add ((h₂.mul hn).mul hb)

theorem five_inside (he : n=b+2) (hv : v≤1)
    (hm : constant5 n b+2*b*3+2+b*(b+1) ≡ v [MOD 5]) : n%5=1 ∨ n%5=2 := by
  have h₂ : 2 ≡ 2 [MOD 5] := Nat.ModEq.rfl
  have hx : ∀ u w, n ≡ u [MOD 5] → b ≡ w [MOD 5] →
      constant5 u w+2*w*3+2+w*(w+1) ≡ v [MOD 5] := by
    intro u w hn hb
    have ha := ((c5_congr hn hb).add ((h₂.mul hb).mul
      (show 3 ≡ 3 [MOD 5] from Nat.ModEq.rfl))).add h₂
    exact (ha.add (hb.mul (hb.add Nat.ModEq.rfl))).symm.trans hm
  unfold Nat.ModEq at hx
  by_contra! h
  rcases show (n%5=0 ∧ b%5=3) ∨ (n%5=3 ∧ b%5=1) ∨ (n%5=4 ∧ b%5=2) by omega with
    ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have := hx 0 3 h₁ h₂
    norm_num [constant5] at this
    omega
  · have := hx 3 1 h₁ h₂
    norm_num [constant5] at this
    omega
  have := hx 4 2 h₁ h₂
  norm_num [constant5] at this
  omega

theorem five_outside (he : n=b+2) (hn : n%5=1 ∨ n%5=2) (hw : w=0 ∨ w=3)
    (hm : constant5 n b+2*b*w ≡ v [MOD 5]) : 3≤v := by
  have hx : ∀ a c, n ≡ a [MOD 5] → b ≡ c [MOD 5] →
      constant5 a c+2*c*w ≡ v [MOD 5] := by
    intro a c ha hc
    exact ((c5_congr ha hc).add (((show 2 ≡ 2 [MOD 5] from Nat.ModEq.rfl).mul hc).mul
      Nat.ModEq.rfl)).symm.trans hm
  unfold Nat.ModEq at hx
  rcases hn with h|h
  · have h₁ := hx 1 4 h (by omega)
    rcases hw with rfl|rfl <;> norm_num [constant5] at h₁ <;> omega
  have h₁ := hx 2 0 h (by omega)
  norm_num [constant5] at h₁
  omega

end Pressure.Cover

end Directions
