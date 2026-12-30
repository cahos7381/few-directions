module

public import Lift30.Background.Rigidity.SharpCoverPower

/-!
# Only the hexad can reach the bound in a cyclic group
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure.Cover

open scoped Classical Pointwise
open Energy Incidence CompleteViews.Rates Turn Turn.Shapes
variable {A B H U : Finset ℂˣ} {x y z p : ℂˣ} {P : Finset ℂ}
  {k a b n m N u v w h t l i j : ℕ}
theorem no_edge (f : Edge A) (hp : 0<N) (he : restricted A=cyc N) : False := by
  have hn := f.index
  rw [he,cyc_card hp] at hn
  have h' := size23 (lost A)
  rw [←hn] at h'
  have hi : SqInj A := by
    rw [SqInj,he]
    simpa only [sq] using power_inj hp (Nat.coprime_two_left.mpr h'.1)
  have hc : CubeInj A := by
    rw [CubeInj,he]
    exact power_inj hp (Nat.prime_three.coprime_iff_not_dvd.mpr h'.2)
  have hh : A⊆cyc 5 := fun _ hz => (cyc_mem (by decide)).mpr (f.exponent hi hc (f.sub hz))
  have hv := card_le_card hh
  rw [cyc_card (by decide : 0<5)] at hv
  have := f.large
  omega

theorem strictly (f : Full A (parityCost N)) (hp : 0<N) (he : restricted A=cyc N)
    (hn : 8≤A.card) : A.card≤2*lost A+1 := by
  have hv := last f hp he hn
  by_contra! hh
  have hs : A.card=2*lost A+2 := by omega
  have ht := budget A
  rw [he,cyc_card hp] at ht
  have hu : N=2*lost A^2+2*lost A+1 := by nlinarith [congrArg (·^2) hs]
  have ho : Odd N := hu.symm ▸ (size23 (lost A)).1
  rw [parityCost,ite_eq_left ho] at f
  exact no_edge (A:=A) ⟨f,by omega,hs⟩ hp he

end Pressure.Cover

end Directions
