module

public import Lift30.Background.Groups.AbelianCoverOrder

/-!
# Only twenty-five survives the two prime-power conditions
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
theorem powers5_force {d e : ℕ} (hd : 3≤d) (hn : N=2*d^2+2*d+1)
    (hp : 8*d+1=5^k) (hq : N=5^e) : d=3 ∧ N=25 := by
  have ht : 32*N=(8*d+1)^2+6*(8*d+1)+25 := by rw [hn];ring
  by_cases hk : k≤2
  · interval_cases k <;> norm_num at hp <;> constructor <;> nlinarith
  have hs : 3≤e := by
    by_contra! he
    have hu := Nat.pow_le_pow_right (by decide : 0<5) (show e≤2 by omega)
    have hv := Nat.pow_le_pow_right (by decide : 0<5) (show 3≤k by omega)
    nlinarith
  have hd₁ : 125∣8*d+1 := hp.symm ▸ Nat.pow_dvd_pow 5 (show 3≤k by omega)
  have hd₂ : 125∣N := hq.symm ▸ Nat.pow_dvd_pow 5 hs
  have hm : 125∣(8*d+1)^2 := dvd_pow hd₁ (by decide)
  omega

theorem Hollow.parameters (f : Hollow A) :
    A.card=8 ∧ (restricted A).card=25 := by
  obtain ⟨hi,hc⟩ := abelian_inj f.group f.index
  have hp := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : 8*lost A+1≠0)
    (fun hl hd => f.disc_prime hi hc hl hd)
  obtain ⟨e,he⟩ := fifth_order f.group (fun _ hz => f.exponent hi hc hz)
  obtain ⟨hh,hg⟩ := powers5_force f.depth f.index hp he
  exact ⟨by rw [f.size,hh],hg⟩

theorem Edge.parameters (f : Edge A) : A.card=8 ∧ (restricted A).card=25 := by
  obtain ⟨hi,-⟩ := abelian_inj f.group f.index
  obtain ⟨B,hb,hc,he⟩ := f.normalize hi
  rw [←hc,←he]
  exact hb.parameters

end Pressure.Cover

end Directions
