/-
Few Directions Project. Apache-2.0.
-/
module

public import CotTrio.Cayley

/-!
# A conjugate of a real square cannot be negative in the cyclotomic branch
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cotangent
open Chord Polar

variable {p x y z w t u v : ℂ} {V : Finset ℂ} {m h n j : ℕ}

namespace EvenStep
variable {a b c d e f A B C T Z : ℂ}

theorem twelfth (hw : IsPrimitiveRoot w 12) :
    w^6= -1 ∧ w^4-w^2+1=0 := by
  have h : w^6= -1 := (sq_eq_one_iff.mp (show (w^6)^2=1 by rw [←pow_mul,hw.pow_eq_one])).resolve_left
    (hw.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have hn : w^2+1≠0 := by
    intro he
    exact hw.pow_ne_one_of_pos_of_lt (show 4≠0 by decide) (by decide) (by
      linear_combination (w^2-1)*he)
  exact ⟨h,(mul_eq_zero.mp (show (w^2+1)*_=0 by linear_combination h)).resolve_left hn⟩

theorem switch : ∃ σ : ℂ ≃+* ℂ, ∀ T : ℂ, T^2+4*T-8=0 → σ T= -4-T := by
  let w := Apex.edge 12
  have hw : IsPrimitiveRoot w 12 := Apex.edge_root (by decide)
  have h0 := hw.ne_zero (by decide)
  obtain ⟨σ,hσ⟩ := power_galois (by decide : 0<12) (by decide : Nat.Coprime 5 12)
  have he := hσ w ((mem_roots (by decide)).mpr hw.pow_eq_one)
  obtain ⟨h₁,h₂⟩ := twelfth hw
  let z := w+w⁻¹
  have hz : z^2=3 := by
    unfold z
    field_simp
    linear_combination h₂
  have hi : σ z= -z := by
    unfold z
    rw [map_add,map_inv₀,he,show w^5= -w⁻¹ by apply mul_right_cancel₀ h0;rw [←pow_succ,h₁,
      neg_mul,inv_mul_cancel₀ h0],inv_neg,inv_inv]
    ring
  refine ⟨σ,fun T ht => ?_⟩
  have hT : T+2=2*z ∨ T+2= -(2*z) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    linear_combination ht-4*hz
  rcases hT with ht'|ht'
  · have ha := congrArg σ ht'
    rw [map_add,map_ofNat,map_mul,map_ofNat,hi] at ha
    linear_combination ha+ht'
  have ha := congrArg σ ht'
  rw [map_add,map_ofNat,map_neg,map_mul,map_ofNat,hi] at ha
  linear_combination ha+ht'

theorem no_real_square (ht : T^2+4*T-8=0) (hz : Z^2=8*(1-T))
    (ha : conj Z=Z) (hb : ∀ σ : ℂ ≃+* ℂ, conj (σ Z)=σ Z) : False := by
  obtain ⟨σ,hσ⟩ := switch
  have hi := congrArg σ hz
  rw [map_pow,map_mul,map_ofNat,map_sub,map_one,hσ T ht] at hi
  have hu := Complex.mul_conj (Z*σ Z)
  rw [map_mul,ha,hb] at hu
  have hv : (Complex.normSq (Z*σ Z):ℂ) = -192 := by
    rw [←hu,←pow_two,mul_pow,hz,hi]
    linear_combination -64*ht
  have hw : Complex.normSq (Z*σ Z) = -192 := by exact_mod_cast hv
  exact (Complex.normSq_nonneg _).not_gt (hw.symm ▸ (by norm_num : (-192:ℝ)<0))

theorem real_product (hh : 0<h) (hv : v∈roots h) (hw : w∈roots h)
    (hv' : -v∈roots h) (hw' : -w∈roots h) (h : B=value (-v)+value (-w))
    (ht : T^2+4*T-8=0) (hz : ((value v-value w)*B)^2=8*(1-T)) : False := by
  rw [h] at hz
  apply no_real_square ht hz
  · rw [map_mul,map_sub,map_add,anti hh hv,anti hh hw,anti hh hv',anti hh hw']
    ring
  intro σ
  rw [map_mul,map_sub,map_add,map_mul,map_sub,map_add,anti_map σ hh hv,anti_map σ hh hw,
    anti_map σ hh hv',anti_map σ hh hw']
  ring

end EvenStep

end Cotangent

