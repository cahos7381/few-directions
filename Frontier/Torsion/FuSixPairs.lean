/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixSeptic

/-!
# Excluding the remaining shape at the ramified prime three
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
namespace Six
open _root_.Directions.Torsion IntermediateField
open scoped ComplexConjugate

variable {n : ℕ} {a b t z A B C : ℂ}

namespace Septic

theorem quad (he : t^2-t*z=2) : (t^2)^2-((z^2-2)+6)*t^2+4=0 := by
  linear_combination (t^2+t*z-2)*he

theorem next_link {σ : ℂ ≃+* ℂ} (hs : σ z=z^2-2) (he : t^2-t*z=2) :
    link (t^2) (σ t) := by
  have ht := congrArg σ he
  simp only [map_pow,map_mul,map_ofNat,map_sub,hs] at ht
  unfold link
  linear_combination t^2*ht-(σ t)*quad he

theorem shift_total {σ : ℂ ≃+* ℂ} (ha : σ a=a^2-2) (hb : σ b=b^2-2)
    (ht : t=a+b) : σ (σ t)=((σ t)^2+2*t^2*(σ t)-(t^2)^2+8*t^2-8)/2 := by
  subst t
  simp only [map_add,map_pow,map_sub,map_ofNat,ha,hb]
  ring

theorem trace_end {σ : ℂ ≃+* ℂ} (hs : σ z=z^2-2) (he : t^2-t*z=2)
    (hh : σ (σ t)=((σ t)^2+2*t^2*(σ t)-(t^2)^2+8*t^2-8)/2) : z^2-2=-1 := by
  have ht := next_link hs he
  have hu : link ((σ t)^2) (((σ t)^2+2*t^2*(σ t)-(t^2)^2+8*t^2-8)/2) := by
    rw [←hh]
    unfold link
    unfold link at ht
    simpa only [map_pow,map_mul,map_ofNat,map_sub,map_add,map_zero] using congrArg σ ht
  have hq := quad he
  rcases eliminate ht hu with h|h|h|h
  · rw [h] at hq
    norm_num at hq
  · rw [h] at hq
    linear_combination -hq
  · rw [h] at hq
    linear_combination -hq/4
  apply False.elim
  exact incompatible (σ:=σ) (H:=z^2-2) (by rw [map_sub,map_pow,hs,map_ofNat]) (project hq h)

end Septic

theorem no_two_pairs (hn : Odd n) (hc : Nat.Coprime 3 n) (ha : a^n=1) (hb : b^n=1)
    (hz : z^n=1) (he : (echo a+echo b-z)*conj (echo a+echo b-z)=3) : False := by
  have hp := positive hn
  obtain ⟨σ,hs⟩ := powers hp hn.coprime_two_left
  have h := Septic.trace_end (echo_map hp hz hs)
    (echo_gap (by rw [map_add,echo_conj,echo_conj]) (root_unit hp hz) he)
    (Septic.shift_total (echo_map hp ha hs) (echo_map hp hb hs) rfl)
  rw [←echo_map hp hz hs,←map_one σ,←map_neg] at h
  exact echo_minus hp hc hz (σ.injective h)

end Six
end Fu

end Directions.BandGap.Lift
