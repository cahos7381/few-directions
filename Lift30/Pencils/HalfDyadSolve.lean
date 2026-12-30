/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfDyadAngles

/-!
# Solving for the three dyadic patterns
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu
namespace Dyad

variable {a d r s t ε : ℂ} {k : ℕ}

namespace Angles
variable (h : Angles k a d r s t)
include h

theorem tiny (hk : k=0) (hc : tr d*(1+tr t)=tr r-tr a*tr s) : Mark a d r s t := by
  subst k
  have ha := h.input
  have hs := h.slope
  have h₀ := h.split
  have hr := sign_half h.high
  norm_num at ha hs h₀ hr
  have ha' := (tr_zero h.ax).mpr ha
  have hs' := (tr_zero h.sy).mpr hs
  rw [h₀,tr_neg,ha',hs',zero_mul,sub_zero] at hc
  left
  refine ⟨r,hr,by rw [ha',hs',mul_zero],Or.inl ?_⟩
  rw [ha,h₀,tr_neg]
  rcases hr with e|e <;> rw [e] at hc ⊢ <;> norm_num [tr] at hc ⊢
  · linear_combination (-1/2)*hc
  linear_combination (1/2)*hc

theorem signed (hk : 0<k) (he : Sign ε) (hs : tr s=ε*tr a) (ht : tr t= -ε*tr r)
    (hc : tr d*(1+tr t)=tr r-tr a*tr s) : Mark a d r s t := by
  obtain ⟨σ,hσ⟩ := switches (show 0<2^k by positivity) (quarter hk)
  have hh : tr d*(1+ -ε*tr r)=tr r-ε*(tr (a^2)+2) := by
    rw [←ht,←tr_square h.ax,hc,hs]; ring
  have hg := congrArg σ hh
  have he' : σ ε=ε := by rcases he with e|e <;> simp [e]
  obtain ⟨h₁,h₂,h₃⟩ := h.parity hσ
  simp only [map_mul,map_add,map_sub,map_neg,map_one,map_ofNat,h₁,h₂,h₃,he'] at hg
  left
  refine ⟨ε,he,hs,?_⟩
  rcases sign_half h.high with h'|h'
  · rw [h'] at hg
    have hr : tr r=2*ε := by linear_combination (-1/2)*hh - (1/2)*hg
    have ht' : tr t= -2 := by rw [ht,hr];rcases he with e|e <;> rw [e] <;> ring
    refine Or.inl ⟨hr,ht',?_⟩
    rw [←ht,ht',hr] at hh
    linear_combination -hh
  rw [h'] at hg
  have hd : tr d= -2*ε := by linear_combination (1/2)*hh + (1/2)*hg
  have hr : tr r= -ε*tr (a^2) := by
    rw [hd] at hh
    rcases he with e|e <;> rw [e] at hh ⊢ <;> linear_combination hh
  refine Or.inr ⟨hd,hr,?_⟩
  rw [ht,hr];rcases he with e|e <;> rw [e] <;> ring

theorem solve (he : (tr d-tr r)*(1+tr t)=(tr t-tr s)*(tr a-tr r)) : Mark a d r s t := by
  obtain ⟨hv,hc⟩ := h.split_traces he
  rcases Nat.eq_zero_or_pos k with hk|hk
  · exact h.tiny hk hc
  have hh := h.equal_sq hk hv
  by_cases hr : tr r=0
  · rw [hr] at hc hh
    have ht : tr t=0 := by rw [zero_pow (by decide : (2:ℕ)≠0)] at hh;exact sq_eq_zero_iff.mp hh
    rw [ht,add_zero,mul_one,zero_sub] at hc
    exact Or.inr ⟨ht,hr,hc⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with ht|ht
  · rw [ht] at hv
    refine h.signed hk (ε:= -1) (Or.inr rfl) ?_ (by rw [ht];ring) hc
    apply mul_right_cancel₀ hr
    linear_combination hv
  rw [ht] at hv
  refine h.signed hk (ε:=1) (Or.inl rfl) ?_ (by rw [ht];ring) hc
  apply mul_right_cancel₀ hr
  linear_combination hv

end Angles


end Dyad
end Residue
end HalfFan

end Directions.BandGap.Lift
