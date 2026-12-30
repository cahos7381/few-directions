/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTwelveMultiset

/-!
# The five and seven decomposition of the noncubic trace polynomial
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

variable {M N : Multiset ℂ} {m : ℕ} {a b c d e f x y : ℂ}

theorem seven_of_trace (ha : ‖a‖=1) (he : (echo a-2)*((echo a)^3+(echo a)^2-2*echo a-1)=0) :
    a^7=1 := by
  have hn := unit_ne ha
  unfold echo at he
  rw [←Complex.inv_eq_conj ha] at he
  rcases mul_eq_zero.mp he with h|h
  · have hh : (a-1)^2=0 := by
      field_simp at h
      linear_combination h
    rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hh),one_pow]
  field_simp at h
  linear_combination (a-1)*h

theorem five_traces (hx : IsPrimitiveRoot x 5) :
    echo x+echo (x^2)= -1 ∧ echo x*echo (x^2)= -1 ∧ echo x≠echo (x^2) := by
  have ht := geom hx.pow_eq_one (hx.ne_one (by decide))
  norm_num [sum_range_succ] at ht
  have h₁ : conj x=x^4 := by simpa using conj_power (i:=1) (j:=4) hx (by decide) (by decide)
  have h₂ := conj_power (i:=2) (j:=3) hx (by decide) (by decide)
  have ha : echo x+echo (x^2)= -1 := by
    rw [echo,echo,h₁,h₂]
    linear_combination ht
  have hb : echo x*echo (x^2)= -1 := by
    rw [echo,echo,h₁,h₂]
    linear_combination ht+(x+x^2)*hx.pow_eq_one
  refine ⟨ha,hb,fun e => ?_⟩
  rw [e] at ha hb
  have hh : (5:ℂ)=0 := by linear_combination 4*hb-(2*echo (x^2)-1)*ha
  norm_num at hh

theorem five_seven (hu : ∀ x∈M,‖x‖=1)
    (h : ∀ y, traceProd M y=(triple y)^2-y-2) :
    ∃ a b N, M=a ::ₘ b ::ₘ N ∧ a^5=1 ∧ b^5=1 ∧ echo a≠echo b ∧
      ∀ x∈N,x^7=1 := by
  obtain ⟨x,hx⟩ : ∃ x : ℂ, IsPrimitiveRoot x 5 := ⟨_,Complex.isPrimitiveRoot_exp 5 (by decide)⟩
  obtain ⟨ha,hb,hn⟩ := five_traces hx
  have hv (y : ℂ) : traceProd M y=(y-echo x)*(y-echo (x^2))*((y-2)*(y^3+y^2-2*y-1)) := by
    rw [h]
    unfold triple
    linear_combination (y*ha-hb)*((y-2)*(y^3+y^2-2*y-1))
  obtain ⟨a,b,N,rfl,h₁,h₂⟩ := pair_pick (M:=M) hn (by rw [hv];ring) (by rw [hv];ring)
  have hw {u v : ℂ} (h : ‖u‖=1) (h' : v^5=1) (he : echo u=echo v) : u^5=1 := by
    rcases (echo_iff h (root_unit (by decide) h')).mp he with rfl|rfl
    · exact h'
    rw [←map_pow,h',map_one]
  refine ⟨a,b,N,rfl,hw (hu _ (by simp)) hx.pow_eq_one h₁,
    hw (hu _ (by simp)) (by rw [←pow_mul,mul_comm (2:ℕ),pow_mul,hx.pow_eq_one,one_pow]) h₂,
    by rwa [h₁,h₂],fun z hz => ?_⟩
  have hr := trace_remainder (a:=a) (b:=b) (N:=N) (by simpa only [h₁,h₂] using hv)
  exact seven_of_trace (hu z (by simp [hz])) ((hr _).symm.trans (trace_zero hz))

theorem seven_prod (hn : ∀ x∈N,x^7=1) : N.prod^7=1 := by
  have h : ∀ y∈N.map (fun x => x^7),y=(1:ℂ) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hy
    exact hn x hx
  simpa only [Multiset.prod_map_pow,Multiset.map_id'] using Multiset.prod_eq_one h

end Panel
end Fu

end Directions.BandGap.Lift
