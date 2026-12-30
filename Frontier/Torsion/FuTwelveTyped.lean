/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTwelveCyclotomic

/-!
# Excluding the unaltered triangles by simultaneous antipodes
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

variable {m : ℕ} {U : Finset ℂ} {e f A b c C x : ℂ} {F : Form} {σ : ℂ ≃+* ℂ}

namespace Column
variable (d : Column m F U e f)
include d

theorem last_pair (hs : Shift m σ) (q : Expansion F (shade σ F) A b c C (e*f))
    (x : ℂ) (hx : x^2-(bundle U e f).sum*x-1=0) :
    (quartic F ((shade σ F).scale (-1) 1)).eval x=0 := by
  have ha := (d.first_coeffs hs q).1
  obtain ⟨hb,hc⟩ := d.next_coeffs hs q
  rw [bundle_sum,←ha] at hx
  rw [q.negative]
  apply mul_eq_zero_of_right
  linear_combination (x+e)*(x+f)*hx+x^2*hb+x*hc

theorem no_single (hs : Shift m σ) (q : Expansion F (shade σ F) A b c C (e*f))
    (x) (hx : x∈bundle U e f) : (bundle U e f).sum≠x-x⁻¹ := by
  intro h
  have hn := unit_ne (root_unit d.pos ((d.sextet hs q).all_roots _ hx))
  apply d.neg_not hs hx
  apply d.last_pair hs q
  rw [h,sub_mul,inv_mul_cancel₀ hn]
  ring

theorem no_zero (hs : Shift m σ) (q : Expansion F (shade σ F) A b c C (e*f)) :
    (bundle U e f).sum≠0 := by
  intro h
  have h₁ := d.defined (x:=-1) (by simp)
  have h₂ := d.defined (x:=1) (by simp)
  have hv := (quartic_iff d.proper h₁).mp (d.last_pair hs q _ (by rw [h];norm_num))
  have hw := (quartic_iff d.proper h₂).mp (d.last_pair hs q _ (by rw [h];norm_num))
  rw [Form.scale_iff,neg_sq,one_pow,mul_one,one_mul] at hv
  rw [Form.scale_iff,one_pow,mul_one,one_mul] at hw
  have hg := shade_proper σ d.proper
  have hne : value F (-1)≠value F 1 := by
    intro he
    rw [he] at h₁
    exact (by norm_num : (-1:ℂ)≠1) (d.proper.inject h₁ h₂)
  have he := (sq_eq_sq_iff_eq_or_eq_neg.mp (hg.unique hv hw)).resolve_left hne
  have hn : value F (-1)≠0 := by
    intro hu
    exact hne (by rw [hu];linear_combination hu-he)
  have hm := shade_holds σ h₁
  rw [map_neg,map_one] at hm
  have ht := shift_root d.pos hs (d.cyc_value ((cyc m).neg_mem (cyc m).one_mem) h₁)
    hn (hg.unique hm hv)
  exact d.no_anti (x:=-1) (by rw [pow_mul,neg_sq,one_pow,one_pow]) ht h₁
    (by rw [neg_neg,he,neg_neg];exact h₂)

theorem typed : Typed m U (duo e f) := by
  obtain ⟨σ,hs⟩ := powers d.pos d.odd.coprime_two_left
  obtain ⟨A,b,c,C,q⟩ := d.expansion hs
  exact (d.sextet hs q).typed (d.no_zero hs q) (d.no_single hs q)

end Column
end Panel
end Fu

end Directions.BandGap.Lift
