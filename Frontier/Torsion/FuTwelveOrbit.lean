/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTwelveFive

/-!
# Decomposition into two zero-sum triples of real traces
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

variable {M N : Multiset ℂ} {m : ℕ} {A B x y z ω : ℂ}

theorem triple_trace (hx : ‖x‖=1) : triple (echo x)=echo (x^3) := by
  unfold triple echo
  rw [map_pow]
  linear_combination 3*(x+conj x)*unit_conj hx

theorem cube_sum (h : IsPrimitiveRoot ω 3) : 1+ω+ω^2=0 := by
  have ht := geom h.pow_eq_one (h.ne_one (by decide))
  simpa [sum_range_succ] using ht

theorem orbit_formulas (hw : IsPrimitiveRoot ω 3) (hx : ‖x‖=1) :
    echo x+echo (ω*x)+echo (ω^2*x)=0 ∧
      echo (ω*x)*echo (ω^2*x)=(echo x)^2-3 := by
  have h₁ : conj ω=ω^2 := by simpa using conj_power (i:=1) (j:=2) hw (by decide) (by decide)
  have h₂ : conj (ω^2)=ω := by simpa using conj_power (i:=2) (j:=1) hw (by decide) (by decide)
  simp only [echo,map_mul,h₁,h₂]
  constructor
  · linear_combination (x+conj x)*cube_sum hw
  linear_combination (x^2+(conj x)^2+ω*x*conj x)*hw.pow_eq_one+
    x*conj x*cube_sum hw-3*unit_conj hx

theorem orbit_distinct (hm : Odd m) (hw : IsPrimitiveRoot ω 3) (hx : x^m=1)
    (hn : x^3≠1) :
    echo (ω*x)≠echo x ∧ echo (ω^2*x)≠echo x ∧ echo (ω*x)≠echo (ω^2*x) := by
  have hu := root_unit (positive hm) hx
  have hu' := unit_ne hu
  have hw' := root_unit (by decide) hw.pow_eq_one
  have h : x^3≠conj (x^3) := by
    intro he
    apply hn
    apply coprime_one hm.coprime_two_left
    · rw [sq,←unit_conj (show ‖x^3‖=1 by rw [norm_pow,hu,one_pow]),←he]
    rw [←pow_mul,mul_comm,pow_mul,hx,one_pow]
  have hd (i j : ℕ) (hi : i<3) (hj : j<3) (hd : i≠j) :
      echo (ω^i*x)≠echo (ω^j*x) := by
    have hp (k : ℕ) : ‖ω^k*x‖=1 := by rw [norm_mul,norm_pow,hw',hu,one_pow,one_mul]
    have hv (k : ℕ) : (ω^k*x)^3=x^3 := by
      rw [mul_pow,←pow_mul,mul_comm k,pow_mul,hw.pow_eq_one,one_pow,one_mul]
    intro ht
    rcases (echo_iff (hp i) (hp j)).mp ht with hh|hh
    · exact hd (hw.pow_inj hi hj (mul_right_cancel₀ hu' hh))
    exact h ((hv i).symm.trans (by rw [hh,←map_pow,hv j]))
  exact ⟨by simpa using hd 1 0 (by decide) (by decide) (by decide),
    by simpa using hd 2 0 (by decide) (by decide) (by decide),
    by simpa using hd 1 2 (by decide) (by decide) (by decide)⟩

theorem choose_orbit (hm : Odd m) (hw : IsPrimitiveRoot ω 3) (hx : x^m=1)
    (hn : x^3≠1) (he : x∈M)
    (h : ∀ y, traceProd M y=(triple y)^2-A*triple y+B) :
    ∃ y z N, M=x ::ₘ y ::ₘ z ::ₘ N ∧ echo x+echo y+echo z=0 := by
  have hu := root_unit (positive hm) hx
  have hw' := root_unit (by decide) hw.pow_eq_one
  have hv (k : ℕ) : traceProd M (echo (ω^k*x))=0 := by
    have ht : (ω^k*x)^3=x^3 := by
      rw [mul_pow,←pow_mul,mul_comm k,pow_mul,hw.pow_eq_one,one_pow,one_mul]
    rw [h,triple_trace (by rw [norm_mul,norm_pow,hw',hu,one_pow,one_mul]),ht,
      ←triple_trace hu,←h,trace_zero he]
  obtain ⟨N,rfl⟩ := Multiset.exists_cons_of_mem he
  obtain ⟨h₁,h₂,h₃⟩ := orbit_distinct hm hw hx hn
  have ha := hv 1
  have hb := hv 2
  rw [pow_one,trace_cons] at ha
  rw [trace_cons] at hb
  obtain ⟨y,z,R,rfl,hy,hz⟩ := pair_pick h₃ ((mul_eq_zero.mp ha).resolve_left (sub_ne_zero.mpr h₁))
    ((mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr h₂))
  exact ⟨y,z,R,rfl,by rw [hy,hz];exact (orbit_formulas hw hu).1⟩

theorem orbit_pair (hm : Odd m) (hw : IsPrimitiveRoot ω 3) (hx : x^m=1)
    (hy : y^m=1) (hz : z^m=1) (hs : echo x+echo y+echo z=0) :
    (echo y=echo (ω*x) ∧ echo z=echo (ω^2*x)) ∨
    (echo y=echo (ω^2*x) ∧ echo z=echo (ω*x)) := by
  have hp := positive hm
  obtain ⟨σ,hσ⟩ := powers hp hm.coprime_two_left
  have ht := congrArg σ hs
  rw [map_add,map_add,map_zero,echo_map hp hx hσ,echo_map hp hy hσ,echo_map hp hz hσ] at ht
  obtain ⟨hu,hv⟩ := orbit_formulas hw (root_unit hp hx)
  have he : (echo y-echo (ω*x))*(echo y-echo (ω^2*x))=0 := by
    linear_combination ht/2-echo y*hu+hv+(echo x+echo y-echo z)*hs/2
  rcases mul_eq_zero.mp he with h|h
  · exact Or.inl ⟨sub_eq_zero.mp h,by linear_combination hs-hu-h⟩
  exact Or.inr ⟨sub_eq_zero.mp h,by linear_combination hs-hu-h⟩

end Panel
end Fu

end Directions.BandGap.Lift
