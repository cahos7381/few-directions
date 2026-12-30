/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTenSectors

/-!
# Factoring the two diagonal moment equations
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

variable {p q k s A B C : ℂ} {σ : ℂ ≃+* ℂ}

def radial (k p q : ℂ) := (k^2+6*k+1)*p*q-2*k*(p*q)^2-2*k
def angular (k p q : ℂ) := p^4+k*q^4+(k+1)*(1-4*p*q)
def first (k p q : ℂ) := p^2*angular k p q+q^2*radial k p q
def other (k p q : ℂ) := p^2*radial k p q+k*q^2*angular k p q

def moveP (k p q : ℂ) := ((k+1)*p^2-2*k*q^2)/(k-1)
def moveQ (k p q : ℂ) := (2*p^2-(k+1)*q^2)/(k-1)
def momentExpr (s p q A B C : ℂ) :=
  traceHalf s A B C * (lead s q B)^2 -
    s * lead s B C * (2*(traceHalf s p q B)^2 - middleTerm s p q A B * lead s q B)

theorem moved_pair (h₁ : A-p^2=B-q^2) (h₂ : A+p^2=k*(B+q^2)) (hk : k≠1) :
    A=moveP k p q ∧ B=moveQ k p q := by
  unfold moveP moveQ
  constructor <;> apply (eq_div_iff (sub_ne_zero.mpr hk)).mpr
  · linear_combination k*h₁-h₂
  linear_combination h₁-h₂

set_option maxHeartbeats 1500000 in
theorem factor_pos (hk : k≠1) (hl : k≠ -1)
    (h₁ : A=moveP k p q) (h₂ : B=moveQ k p q) (h₃ : C=moveQ (k^2) A B) :
    (k-1)^2*(k+1)*momentExpr 1 p q A B C =
      4*lead 1 q B*B*(k*first k p q+other k p q) := by
  have h : k-1≠0 := sub_ne_zero.mpr hk
  have h' : k^2-1≠0 := sub_ne_zero.mpr fun he => (sq_eq_one_iff.mp he).elim hk hl
  rw [h₃,h₁,h₂]
  unfold momentExpr moveP moveQ lead middleTerm traceHalf first other radial angular
  field_simp
  ring

set_option maxHeartbeats 1500000 in
theorem factor_neg (hk : k≠1) (hl : k≠ -1)
    (h₁ : A=moveP k p q) (h₂ : B=moveQ k p q) (h₃ : C=moveQ (k^2) A B) :
    (k-1)^2*(k+1)*momentExpr (-1) p q A B C =
      4*lead (-1) q B*B*(first k p q+other k p q) := by
  have h : k-1≠0 := sub_ne_zero.mpr hk
  have h' : k^2-1≠0 := sub_ne_zero.mpr fun he => (sq_eq_one_iff.mp he).elim hk hl
  rw [h₃,h₁,h₂]
  unfold momentExpr moveP moveQ lead middleTerm traceHalf first other radial angular
  field_simp
  ring

theorem norm_factor (hk : k≠1) (h₁ : A=moveP k p q) (h₂ : B=moveQ k p q)
    (hr : radial k p q=0) (ha : angular k p q=0) :
    A*B=2-(p*q-2)^2 := by
  have h := sub_ne_zero.mpr hk
  rw [h₁,h₂]
  unfold moveP moveQ
  field_simp
  unfold radial at hr
  unfold angular at ha
  linear_combination 4*hr+2*(k+1)*ha

theorem Moment.zero (h : Moment σ s p q) (hs : Sign s) :
    momentExpr s p q (σ p) (σ q) (σ (σ q))=0 := by
  have hv : σ s=s := by rcases hs with rfl|rfl <;> simp
  have he := h.eq
  unfold momentExpr lead traceHalf
  unfold lead traceHalf at he
  rw [map_sub,map_mul,map_mul,hv,map_sub,map_mul,hv,map_pow] at he
  exact sub_eq_zero.mpr he

theorem factor_conclusion (hn : q≠0) (hk : k≠1) (hl : k≠ -1)
    (hσ : σ k=k^2) (hax : p^4≠k*q^4) (h₁ : σ p-p^2=σ q-q^2)
    (h₂ : σ p+p^2=k*(σ q+q^2)) (hu : Moment σ 1 p q) (hv : Moment σ (-1) p q) :
    radial k p q=0 ∧ angular k p q=0 ∧ σ (p*q)=2-(p*q-2)^2 := by
  obtain ⟨ha,hb⟩ := moved_pair h₁ h₂ hk
  have hc := congrArg σ hb
  simp only [moveQ,map_div₀,map_mul,map_sub,map_add,map_pow,map_one,map_ofNat,hσ] at hc
  have hd : σ q≠0 := (map_ne_zero_iff σ σ.injective).mpr hn
  have h₃ := factor_pos hk hl ha hb hc
  have h₄ := factor_neg hk hl ha hb hc
  rw [hu.zero (Or.inl rfl),mul_zero] at h₃
  rw [hv.zero (Or.inr rfl),mul_zero] at h₄
  have he := (mul_eq_zero.mp h₃.symm).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) hu.nz) hd)
  have hf := (mul_eq_zero.mp h₄.symm).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) hv.nz) hd)
  have hg : first k p q=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hk)
    linear_combination he-hf
  have hi : other k p q=0 := by linear_combination hf-hg
  unfold first at hg
  unfold other at hi
  have hr : radial k p q=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hax)
    linear_combination p^2*hi-k*q^2*hg
  have ht : angular k p q=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hax)
    linear_combination p^2*hg-q^2*hi
  exact ⟨hr,ht,by rw [map_mul,norm_factor hk ha hb hr ht]⟩

end Ten
end Panel
end Fu

end Directions.BandGap.Lift
