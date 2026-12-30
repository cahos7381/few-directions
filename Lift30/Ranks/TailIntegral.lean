/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.TailMajority
public import Lift30.Fields.LatticePlace

/-!
# The subrings obtained by inverting small primes
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Tail

open NumberField Directions.LatticeGap

variable {K : Type*} [Field K] [NumberField K] {x y : K} {N M : ℕ}

theorem outside_mono (h : Outside N x) (hm : N ≤ M) : Outside M x :=
  outside_iff.mpr fun v hv => outside_iff.mp h v (lt_of_le_of_lt hm hv)

theorem outside_add (hx : Outside N x) (hy : Outside N y) : Outside N (x+y) :=
  fun v hv => ((v.valuation K).map_add ..).trans (max_le (hx v hv) (hy v hv))

theorem outside_sub (hx : Outside N x) (hy : Outside N y) : Outside N (x-y) :=
  fun v hv => ((v.valuation K).map_sub ..).trans (max_le (hx v hv) (hy v hv))

theorem outside_mul (hx : Outside N x) (hy : Outside N y) : Outside N (x*y) := by
  intro v hv
  rw [map_mul]
  exact (mul_le_mul (hx v hv) (hy v hv) zero_le zero_le).trans_eq (one_mul _)

theorem outside_eventually (x : K) : ∀ᶠ N : ℕ in atTop, Outside N x := by
  have hx : IsAlgebraic ℚ x := Algebra.IsAlgebraic.isAlgebraic _
  obtain ⟨d,hd,hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr hx).exists_integral_multiple
  rw [zsmul_eq_mul] at hi
  filter_upwards [eventually_ge_atTop d.natAbs] with n hn
  apply outside_iff.mpr
  intro v hv
  have he : v.valuation K (d.natAbs : K) = 1 := by
    apply eq_of_le_of_not_lt (val_nat v _)
    rw [val_nat_lt_one]
    exact fun he => hv.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.mpr hd) he).trans hn)
  have hf : v.valuation K (d : K) = 1 := by
    rcases Int.natAbs_eq d with hh | hh
    · exact (congrArg (fun z : ℤ => v.valuation K (z:K)) hh).trans (by simpa using he)
    exact (congrArg (fun z : ℤ => v.valuation K (z:K)) hh).trans (by simpa using he)
  let y : 𝓞 K := ⟨(d:K)*x,hi⟩
  have hy : v.valuation K ((d:K)*x) ≤ 1 := v.valuation_le_one (K:=K) y
  rwa [map_mul,hf,one_mul] at hy

theorem exhausts_exterior {ι : Type*} (Q : ι → K × K) :
    Exhausts (fun N i => Exterior N (Q i)) :=
  fun i => (outside_eventually (Q i).1).and (outside_eventually (Q i).2)

def affine (a b : K) (x y z : K) := x + a*(y-x) + b*(z-x)

theorem affine_outside {a b x y z : K} (ha : Outside N a) (hb : Outside N b)
    (hx : Outside N x) (hy : Outside N y) (hz : Outside N z) :
    Outside N (affine a b x y z) :=
  outside_add (outside_add hx (outside_mul ha (outside_sub hy hx)))
    (outside_mul hb (outside_sub hz hx))

def spans (a b : K) (X Y Z U : K × K) : Prop :=
  U.1 = affine a b X.1 Y.1 Z.1 ∧ U.2 = affine a b X.2 Y.2 Z.2

theorem spans.exterior {a b : K} {X Y Z U : K × K} (h : spans a b X Y Z U)
    (ha : Outside N a) (hb : Outside N b) (hx : Exterior N X) (hy : Exterior N Y)
    (hz : Exterior N Z) : Exterior N U := by
  rw [Exterior,h.1,h.2]
  exact ⟨affine_outside ha hb hx.1 hy.1 hz.1,affine_outside ha hb hx.2 hy.2 hz.2⟩

end Directions.BandGap.Lift.Tail
