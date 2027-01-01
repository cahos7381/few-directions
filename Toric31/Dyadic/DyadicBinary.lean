/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Dyadic.DyadicFreeze
public import Toric31.TransferDescent

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Transfer

namespace Dyadic

open Fibres Levels Label
open scoped Topology
variable {d n k s : ℕ} {x : Fin (d+1) → ℂ}

variable {P : Plan d n}

variable {m : ℕ} {T : Finset Point}

def Binary (T : Finset Point) : Prop :=
  ∀ u∈T, (u.1=0 ∨ ∃ a : ℕ,u.1=2^a) ∧ ∃ b : ℕ,u.2=2^b

theorem two_injective : Function.Injective fun a : ℕ => (2:ℂ)^a := by
  intro a b he
  apply (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective
  change (2:ℕ)^a=2^b
  change (2:ℂ)^a=2^b at he
  exact_mod_cast he

theorem power_regular (hm : 1≤m) : Regular (power_point (d:=d+1) m) := by
  have h : 1<m+1 := by omega
  have he (i : Fin (d+1)) : 0<m*(m+1)^i.val := by positivity
  refine ⟨fun _ => pow_ne_zero _ (by norm_num),multiplier_inj ?_ ?_,?_⟩
  · intro i hi
    exact (he i.succ).ne' (two_injective (hi.trans (pow_zero _).symm))
  · intro i j hij
    have hh := Nat.eq_of_mul_eq_mul_left hm (two_injective hij)
    exact Fin.succ_injective _ (Fin.ext ((pow_right_strictMono₀ h).injective hh))
  intro i j hij
  simp only [power_point,Fin.val_zero,pow_zero,mul_one,←pow_mul] at hij
  exact Nat.eq_of_mul_eq_mul_left hm (two_injective hij)

theorem power_height (m : ℕ) (l : Option (Fin d)) :
    ∃ b : ℕ,ordinate (power_point m) l=2^b := by
  refine ⟨∑ i∈keep l,m*(m+1)^i.succ.val,?_⟩
  rw [←prod_pow_eq_pow_sum]
  rfl

theorem Plan.binary (P : Plan d n) (m : ℕ) : Binary (P.points (power_point m)) := by
  intro w hw
  rcases P.cases hw with rfl|rfl|⟨j,rfl⟩
  · exact ⟨Or.inl rfl,power_height m (d:=d) none⟩
  · exact ⟨Or.inl rfl,power_height m (some P.base)⟩
  exact ⟨Or.inr ⟨m*j.val,by simp [site,power_point,pow_mul]⟩,power_height m (P.row j)⟩

theorem Binary.rational (h : Binary T) : ∀ p∈T, ∃ x y : ℚ, p=((x:ℂ),(y:ℂ)) := by
  intro p hp
  obtain ⟨hh,b,hb⟩ := h p hp
  rcases hh with ha|⟨a,ha⟩
  · exact ⟨0,2^b,Prod.ext (by simpa only [Rat.cast_zero] using ha)
      (by dsimp only;rw [Rat.cast_pow,Rat.cast_ofNat,hb])⟩
  exact ⟨2^a,2^b,Prod.ext (by dsimp only;rw [Rat.cast_pow,Rat.cast_ofNat,ha])
    (by dsimp only;rw [Rat.cast_pow,Rat.cast_ofNat,hb])⟩


end Dyadic

end Transfer

end ComplexGap

end Directions.Critical
