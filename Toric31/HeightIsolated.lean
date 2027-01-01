/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Spectrum.HJDyadic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Joint

open Label Fibres Levels RealModel GrowthTypes
open scoped Pointwise Topology

variable {d n m h D r s f N : ℕ} {B : Finset (Grid d)}
variable {T : Finset Point} {p z w : Point} {q : Fin d → ℂ} {L U : Finset ℂ}

variable {k L₀ E : ℕ}

/-- Around some positive coefficients the admissible height count is much
larger than at any of a prescribed number of neighbours on either side. -/
theorem cap_peak (d k L₀ : ℕ) :
    ∃ D : ℕ, k<D ∧ L₀<D ∧ 4*k*(d+1)*D<cap d D ∧
      ∀ E : ℕ, D≤E+k → E≤D+k → E≠D → cap d E≤4*k*(d+1)*D := by
  let c := 4*k*(d+1)
  obtain ⟨f,hf,hl⟩ := rich (c+1)
  let N := 2^(k+L₀)
  let D := f.totient*N
  have ht := Nat.totient_pos.mpr hf
  have hN : k+L₀<N := Nat.lt_two_pow_self
  have hD : k+L₀<D := hN.trans_le (Nat.le_mul_of_pos_left N ht)
  have hdv : 2^k∣D := dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ (by omega : k≤k+L₀)) _
  have hs : f*(d+N)≤cap d D := (le_cap_iff (by positivity)).mpr
    ⟨f,N,hf,by omega,rfl,le_rfl⟩
  refine ⟨D,by omega,by omega,?_,fun E h₁ h₂ he => near_cap d hdv (by omega) he.symm h₁ h₂⟩
  calc
    c*D < (c+1)*D := by rw [Nat.succ_mul]; omega
    _ = ((c+1)*f.totient)*N := by rw [mul_assoc]
    _ ≤ f*N := Nat.mul_le_mul_right _ hl
    _ ≤ f*(d+N) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := hs

/-- Every positive dimension admits arbitrarily large positive coefficients
isolated on both sides. The assertion holds with every height distinct. -/
theorem isolated (hd : 1≤d) (k L₀ : ℕ) :
    ∃ D h : ℕ, k<D ∧ L₀<D ∧ d+2≤h ∧
      ∀ m : ℕ, h≤m → ∀ E : ℕ, D≤E+k → E≤D+k →
      ((∃ T : Finset Point, T.card=m ∧ (Free.heights T).card=h ∧
        (∀ w∈T,w.2≠0) ∧ ¬Flat T ∧ Free.limitAt T d E) ↔ E=D) := by
  obtain ⟨D,hk,hL,hc,hg⟩ := cap_peak d k L₀
  have hs := signed_le_cap d (by omega : 0<D)
  have hh : d+2≤cap d D := by omega
  refine ⟨D,cap d D,hk,hL,hh,?_⟩
  intro m hm E h₁ h₂
  rw [large_iff hd hh hm (by omega : 0<E)]
  constructor
  · intro h
    by_contra he
    exact hc.not_ge (h.trans (hg E h₁ h₂ he))
  rintro rfl
  exact le_rfl

end Toric.Joint

end ComplexGap


end Directions.Critical
