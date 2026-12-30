/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTenRadius

/-!
# Excluding a torsion axis from the radius-two model
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
open _root_.Directions.Torsion
open scoped ComplexConjugate
namespace Panel
open Six
namespace Ten

variable {m : ℕ} {p q k : ℂ}

theorem forbidden_trace {u v : ℂ} (hm : Odd m) (hu : u^m=1) (hv : v^m=1)
    (hmul : u*v=1) (hs : 4*(u+v)= -7) : False := by
  obtain ⟨σ,hσ⟩ := powers (positive hm) (Nat.coprime_two_left.mpr hm)
  have ht := congrArg σ hs
  rw [map_mul,map_add,map_ofNat,map_neg,map_ofNat,hσ _ hu,hσ _ hv] at ht
  have h : (-45:ℂ)=0 := by
    linear_combination (4*(u+v)-7)*hs - 4*ht - 32*hmul
  norm_num at h

namespace Radius
variable (d : Radius m p k)
include d

theorem pos : 0<m := positive d.odd
theorem nonzero : p ≠ 0 := by
  intro h
  have h' := d.norm
  rw [h,zero_mul] at h'
  norm_num at h'

theorem regular : ‖p‖ ≠ 1 := by
  intro h
  have h' := (unit_conj h).symm.trans d.norm
  norm_num at h'

theorem proper : (chord p).Proper := pole_proper d.regular
theorem mixed : (chord p).Mixed := pole_mixed d.nonzero
theorem cube_one : k^3=1 := by linear_combination (k-1)*d.cube

theorem axis_free : AxisFree (chord p) := by
  intro h hh x y hx hy he he'
  rw [chord,ray_iff] at he he'
  have e : p=conj p*x^2 := by
    linear_combination ((1+conj p*x)*he+(1-conj p*x)*he')/2
  have hn : conj p≠0 := by simpa using d.nonzero
  have hq : conj p∈cyc m := map_cyc d.pos d.field starRingAut
  have h₂ : (x^2)^(2*m)=1 := by
    apply torsion_order d.pos _ hh
    · rw [←pow_mul,mul_comm,pow_mul,hx,one_pow]
    · rw [show x^2=p/conj p by rw [eq_div_iff hn,mul_comm];exact e.symm]
      exact div_mem d.field hq
  let u := p^4*k/4
  let v := (conj p)^4*k^2/4
  have hu : u^m=1 := by
    have hz : u=(x^2)^2*k := by
      have hf : p^2=2*x^2 := by
        linear_combination p*e+x^2*d.norm
      unfold u
      linear_combination k*(p^2+2*x^2)*hf/4
    rw [hz,mul_pow,←pow_mul,h₂,d.phase,one_mul]
  have hv : u*v=1 := by
    unfold u v
    calc
      _ = (p*conj p)^4*k^3/16 := by ring
      _ = 1 := by rw [d.norm,d.cube_one];norm_num
  have hw : v^m=1 := by rw [←one_mul (v^m),←hu,←mul_pow,hv,one_pow,hu]
  apply forbidden_trace d.odd hu hw hv
  unfold u v
  linear_combination k*d.direction+7*d.cube

theorem equation : (p^4)^2-7*(k+1)*p^4+16*k=0 := by
  linear_combination p^4*d.direction-k*((p*conj p)^3+2*(p*conj p)^2+4*(p*conj p)+8)*d.norm

end Radius
end Ten
end Panel
end Fu

end Directions.BandGap.Lift
