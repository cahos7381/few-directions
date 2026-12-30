module

public import Addenda.Limits.TraceFormula

/-!
# A four-term equation for the axis of a six-point conic
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

def chordValue (a b u : ℂ) := u+a*b*conj u-(a+b)

def vertexSum (a b c d t : ℂ) :=
  t*(a+b+c+d) + (a*b*c+a*b*d+a*c*d+b*c*d)

theorem det_formula (x y : ℂ) : (2*Complex.I)*(det x y:ℂ) = conj x*y-x*conj y := by
  apply Complex.ext <;> simp [det]
  ring

theorem chord_equation (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (u : ℂ) :
    a*b*(2*Complex.I)*(turn a b u:ℂ) = (a-b)*chordValue a b u := by
  have h : a*b*conj (b-a) = a-b := by
    rw [map_sub]
    linear_combination a*unit_conj hb - b*unit_conj ha
  rw [turn,mul_assoc,det_formula,mul_sub,←mul_assoc,h,map_sub]
  unfold chordValue
  linear_combination (b*(b-a))*unit_conj ha

theorem chord_difference (hu : u ≠ 0) (a b c d : ℂ) :
    chordValue a b u*chordValue c d u - chordValue a b (-u)*chordValue c d (-u) =
      -2 * conj u * vertexSum a b c d (code u) := by
  have h : code u * conj u = u := div_mul_cancel₀ _ (by simpa using hu)
  simp only [chordValue,vertexSum,map_neg]
  linear_combination 2*(a+b+c+d)*h

theorem vertex_iff (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (hab : a ≠ b) (hcd : c ≠ d) (hu : u ≠ 0) :
    vertexSum a b c d (code u) = 0 ↔ det (vector a b c d) u = 0 := by
  let K := a*b*(2*Complex.I) * (c*d*(2*Complex.I))
  have h (z) :
      K*((turn a b z * turn c d z : ℝ):ℂ) = (a-b)*(c-d)*(chordValue a b z*chordValue c d z) := by
    rw [ofReal_mul,mul_mul_mul_comm (a-b),←chord_equation ha hb,←chord_equation hc hd]
    unfold K;ring
  have e := congrArg (fun x : ℝ => K * (x:ℂ)) (difference a b c d u)
  rw [ofReal_sub,mul_sub,h,h,←mul_sub,chord_difference hu,ofReal_mul] at e
  have hv : K ≠ 0 := by
    have hi : 2*Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (unit_ne ha) (unit_ne hb)) hi)
      (mul_ne_zero (mul_ne_zero (unit_ne hc) (unit_ne hd)) hi)
  have hs := congrArg (· = 0) e
  simpa only [mul_eq_zero,hv,sub_ne_zero.mpr hab,sub_ne_zero.mpr hcd,
    ofReal_eq_zero,map_eq_zero,hu,or_self,false_or,neg_eq_zero,OfNat.ofNat_ne_zero] using (iff_of_eq hs)

theorem Pair.vertex_sum (p : Pair O A u (-u)) (ha : 5 ≤ A.card)
    (hs : X ⊆ A) (hx : X.card = 4) (hX : X = {a,b,c,d}) (hab : a ≠ b) (hcd : c ≠ d) :
    OnConic (insert (-u) (insert u X)) ↔ vertexSum a b c d (code u) = 0 := by
  have hu : u ≠ 0 := fun h => p.diff (by simp [h])
  have ha' := hs (show a ∈ X by rw [hX];simp)
  have hb' := hs (show b ∈ X by rw [hX];simp)
  have hc' := hs (show c ∈ X by rw [hX];simp)
  have hd' := hs (show d ∈ X by rw [hX];simp)
  have hf : (a,b) ∈ A.offDiag := mem_offDiag.mpr ⟨ha',hb',hab⟩
  have hg : (c,d) ∈ A.offDiag := mem_offDiag.mpr ⟨hc',hd',hcd⟩
  rw [vertex_iff (p.unit _ ha') (p.unit _ hb') (p.unit _ hc') (p.unit _ hd') hab hcd hu]
  have h := difference a b c d u
  rw [show OnConic (insert (-u) (insert u X)) ↔
    ratio u (-u) (a,b) * ratio u (-u) (c,d) = power u / power (-u) from
      ⟨p.condition hf hg hX hx,p.sufficient ha hf hg hX hx⟩]
  rw [show power (-u) = power u by rw [power,power,norm_neg],div_self (power_ne p.first),
    ratio,ratio,div_mul_div_comm,div_eq_iff (mul_ne_zero (p.good hf).2 (p.good hg).2),one_mul]
  constructor <;> intro h' <;> linarith only [h,h']

end Trace

end Directions
