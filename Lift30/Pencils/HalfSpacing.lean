/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfSix

/-!
# A gap between adjacent nonarchimedean distances on a finite circle
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {h : ℕ} {x y z w : ℂ}

theorem circle_ball (v : Valuation ℂ Γ) (hh : 0<h) (r : Γ) :
    ∃ d : ℕ, 0<d ∧ ∀ z : ℂ, z∈roots d ↔ z∈roots h ∧ v (z-1)≤r := by
  let S := (roots h).filter fun z => v (z-1)≤r
  have hs (z : ℂ) : z∈S ↔ z∈roots h ∧ v (z-1)≤r := mem_filter
  have hn : 0<S.card := card_pos.mpr ⟨1,(hs _).mpr ⟨one_mem_roots hh,by simp⟩⟩
  have hv (z) (hz : z∈S) := valroot v hh ((hs _).mp hz).1
  have h₁ (z) (hz : z∈S) := unit_ne (roots_unit hh ((hs _).mp hz).1)
  have he : S=roots S.card := by
    apply eq_of_subset_of_card_le _ (card_roots hn).le
    intro a ha
    have hd (b) (hb : b∈S) : a*b∈S := by
      apply (hs _).mpr
      refine ⟨mul_mem_roots hh ((hs _).mp ha).1 ((hs _).mp hb).1,?_⟩
      rw [show a*b-1=(a-1)*b+(b-1) by ring]
      exact v.map_add_le (by rw [map_mul,hv _ hb,mul_one];exact ((hs _).mp ha).2) ((hs _).mp hb).2
    have hj := mul_right_injective₀ (h₁ _ ha)
    have hg : S.image (a*·)=S := eq_of_subset_of_card_le (image_subset_iff.mpr hd)
      (by rw [card_image_of_injective _ hj])
    have hw : (∏ b∈S,a*b)=∏ b∈S,b := by
      calc
        _ = ∏ b∈S.image (a*·),b := (prod_image (f:=fun b : ℂ => b) hj.injOn).symm
        _ = _ := by rw [hg]
    rw [prod_mul_distrib,prod_const] at hw
    rw [mem_roots hn]
    exact mul_right_cancel₀ (prod_ne_zero_iff.mpr h₁) (hw.trans (one_mul _).symm)
  exact ⟨S.card,hn,fun z => by rw [←he];exact hs z⟩

theorem ball_step (hv : v 2=1) (hh : 0<h) (hx : x∈roots h) (hy : y∈roots h)
    (hl : v (x-1)<v (y-1)) (hu : v (y-1)<1) : v (x-1)<v (y-1)^2 := by
  let a := v (x-1)
  let b := v (y-1)
  have hb : 0<b := zero_le.trans_lt hl
  obtain ⟨m,hm,h₁⟩ := circle_ball v hh a
  obtain ⟨n,hn,h₂⟩ := circle_ball v hh b
  have hd : m∣n := by
    have hz := Complex.isPrimitiveRoot_exp m hm.ne'
    have he := (h₁ _).mp ((mem_roots hm).mpr hz.pow_eq_one)
    exact (hz.pow_eq_one_iff_dvd _).mp
      ((mem_roots hn).mp ((h₂ _).mpr ⟨he.1,he.2.trans hl.le⟩))
  obtain ⟨k,hk⟩ := hd
  have hk' : 2<k := by
    by_contra! he
    have hp : 0<k := Nat.pos_of_ne_zero (by rintro h;rw [h,mul_zero] at hk;omega)
    rcases (show k=1 ∨ k=2 by omega) with h|h
    · rw [h,mul_one] at hk
      have hw := (h₂ y).mpr ⟨hy,le_rfl⟩
      rw [hk] at hw
      exact hl.not_ge ((h₁ y).mp hw).2
    have hr : (-1:ℂ)∈roots n := by rw [mem_roots hn,hk,h,mul_comm,pow_mul];simp
    have hs := ((h₂ _).mp hr).2
    rw [show (-1:ℂ)-1= -2 by norm_num,v.map_neg,hv] at hs
    exact hu.not_ge hs
  have hk₀ : 0<k := by omega
  have hw := Complex.isPrimitiveRoot_exp n hn.ne'
  have hz := hw.pow hn (hk.trans (mul_comm m k))
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨j,_,hj⟩ := hz.eq_pow_of_pow_eq_one
    ((mem_roots hm).mp ((h₁ x).mpr ⟨hx,le_rfl⟩))
  generalize hw' : Complex.exp _ = u at hw hj
  let t := u^j
  have ht : t^k=x := by unfold t;rw [←pow_mul,mul_comm,pow_mul];exact hj
  have hs : t∈roots n := by
    rw [mem_roots hn,hk,mul_comm,pow_mul,ht]
    exact (mem_roots hm).mp ((h₁ x).mpr ⟨hx,le_rfl⟩)
  have h₃ := ((h₂ _).mp hs).2
  have h₄ (z) (h : z∈roots k) : v (t-z)≤b := by
    have he : z∈roots n := by rw [mem_roots hn,hk,mul_comm,pow_mul,(mem_roots hk₀).mp h,one_pow]
    rw [show t-z=(t-1)-(z-1) by ring]
    exact v.map_sub_le h₃ ((h₂ _).mp he).2
  have hp := congrArg (Polynomial.eval t)
    (Polynomial.X_pow_sub_one_eq_prod hk₀ (Complex.isPrimitiveRoot_exp k hk₀.ne'))
  simp only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one,
    Polynomial.eval_prod,Polynomial.eval_C,ht] at hp
  rw [hp,map_prod]
  calc
    _ ≤ ∏ _z∈roots k,b := prod_le_prod h₄
    _ = b^k := by rw [prod_const,card_roots hk₀]
    _ < b^2 := pow_right_strictAnti₀ hb hu hk'

end Residue
end HalfFan

end Directions.BandGap.Lift

