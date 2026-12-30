/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTenEight
public import Lift30.Torsion.FuTag

/-!
# Infinitely many semilinearly inequivalent unpaired eight-point domains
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

variable {m n : ℕ} {ω t u : ℂ} {X : Finset ℂ} {F G : Form}

def Fits (F : Form) (X : Finset ℂ) : Prop :=
  ∃ (σ : ℂ ≃+* ℂ) (G : Form), G.Proper ∧ ∀ x ∈ torsion F, ∃ y ∈ X, G.Holds (σ x) y

abbrev Ticket (X : Finset ℂ) := X × X × X × X × ↥(roots 3)

def Mark (m : ℕ) (T : Ticket X) (t : ℂ) (F : Form) : Prop :=
  let w : ℂ := T.2.2.2.2
  Odd m ∧ IsPrimitiveRoot t m ∧ IsPrimitiveRoot w 3 ∧ F.Proper ∧
    F.Holds 1 T.1 ∧ F.Holds w T.2.1 ∧ F.Holds (w*t) T.2.2.1 ∧ F.Holds (-(w^2*t)) T.2.2.2.1

theorem mark_unique {T : Ticket X} (h : Mark m T t F) (h' : Mark n T u G) : m=n := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩,⟨w,hw⟩⟩ := T
  change Odd m ∧ IsPrimitiveRoot t m ∧ IsPrimitiveRoot w 3 ∧ F.Proper ∧
    F.Holds 1 a ∧ F.Holds w b ∧ F.Holds (w*t) c ∧ F.Holds (-(w^2*t)) d at h
  change Odd n ∧ IsPrimitiveRoot u n ∧ IsPrimitiveRoot w 3 ∧ G.Proper ∧
    G.Holds 1 a ∧ G.Holds w b ∧ G.Holds (w*u) c ∧ G.Holds (-(w^2*u)) d at h'
  obtain ⟨hm,ht,hω,hF,h₁,h₂,h₃,h₄⟩ := h
  obtain ⟨hn,hu,_,hG,g₁,g₂,g₃,g₄⟩ := h'
  have h₀ := hω.ne_zero (by decide)
  have h₅ := Packing.cross hF h₁ h₄ h₂ h₃
  have h₆ := Packing.cross hG g₁ g₄ g₂ g₃
  have h₇ : a-b≠0 := sub_ne_zero.mpr fun h => (hω.ne_one (by decide)).symm
    (hF.inject h₁ (by rw [h]; exact h₂))
  have h₈ : d-c≠0 := by
    intro h
    have hh := hF.inject h₃ (show F.Holds (-(w^2*t)) c by rw [←sub_eq_zero.mp h];exact h₄)
    rw [←neg_mul] at hh
    exact never_neg hω.pow_eq_one (by rw [←pow_mul,mul_comm,pow_mul,hω.pow_eq_one,one_pow])
      (by decide) (mul_right_cancel₀ (ht.ne_zero (positive hm).ne') hh)
  have h₉ : 1+w^2*t*u≠0 := by
    have he : (w^2*t*u)^(3*m*n)=1 := by
      rw [mul_pow,mul_pow,power_lift (dvd_mul_left _ _) hu.pow_eq_one,
        power_lift (dvd_mul_of_dvd_left (dvd_mul_left m 3) n) ht.pow_eq_one,
        power_lift (dvd_mul_of_dvd_left (dvd_mul_right 3 m) n)
          (show (w^2)^3=1 by rw [←pow_mul,mul_comm,pow_mul,hω.pow_eq_one,one_pow]),one_mul,one_mul]
    exact fun h => never_neg (one_pow _) he (((by decide : Odd 3).mul hm).mul hn)
      (eq_neg_of_add_eq_zero_left h)
  have htu : t=u := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero h₇ h₈) h₀) h₉)
    linear_combination t*h₆-u*h₅
  rw [htu] at ht
  exact (IsPrimitiveRoot.iff_orderOf.mp ht).symm.trans (IsPrimitiveRoot.iff_orderOf.mp hu)

theorem mark_exists (s : Shape m ω t) (ht : IsPrimitiveRoot t m) (h : Fits (pole ω t) X) :
    ∃ T : Ticket X, ∃ u F, Mark m T u F := by
  obtain ⟨σ,F,hf,h⟩ := h
  have hx : (-(ω^2*t))^m= -1 := by
    rw [s.odd.neg_pow,mul_pow,s.phase,←pow_mul,mul_comm (2:ℕ),pow_mul,s.power,one_pow,mul_one]
  have hy : (ω/t^2)^m=1 := by
    rw [div_pow,s.power,←pow_mul,mul_comm (2:ℕ),pow_mul,s.phase,one_pow,div_one]
  have hc : (-(ω/t))^m= -1 := by rw [s.odd.neg_pow,div_pow,s.power,s.phase,div_one]
  have hd : (ω*t)^m=1 := by rw [mul_pow,s.power,s.phase,mul_one]
  have dbl {z : ℂ} (he : z^m= -1) : z^(2*m)=1 := by rw [mul_comm,pow_mul,he];norm_num
  obtain ⟨a,ha,h₁⟩ := h 1 ⟨⟨_,s.pos,one_pow _⟩,ω,⟨_,s.pos,s.power⟩,s.point_one⟩
  obtain ⟨b,hb,h₂⟩ := h ω ⟨⟨_,s.pos,s.power⟩,1,⟨_,s.pos,one_pow _⟩,ray_symm s.point_one⟩
  obtain ⟨c,hc',h₃⟩ := h (ω*t) ⟨⟨_,s.pos,hd⟩,_,⟨_,s.twopos,dbl hc⟩,ray_symm s.point_four⟩
  obtain ⟨d,hd',h₄⟩ := h (-(ω^2*t)) ⟨⟨_,s.twopos,dbl hx⟩,_,⟨_,s.pos,hy⟩,s.point_three⟩
  have prim {r : ℕ} {x : ℂ} (he : IsPrimitiveRoot x r) : IsPrimitiveRoot (σ x) r :=
    ⟨by rw [←map_pow,he.pow_eq_one,map_one],
      fun j hj => he.dvd_of_pow_eq_one j (σ.injective (by rw [map_pow,hj,map_one]))⟩
  rw [map_one] at h₁
  rw [map_mul] at h₃
  rw [map_neg,map_mul,map_pow] at h₄
  exact ⟨(⟨a,ha⟩,⟨b,hb⟩,⟨c,hc'⟩,⟨d,hd'⟩,⟨_,(mem_roots (by decide)).mpr (prim s.cube).pow_eq_one⟩),
    _,_,s.odd,prim ht,prim s.cube,hf,h₁,h₂,h₃,h₄⟩

theorem generic (hm : Odd m) (hm' : 27<m) (hd : 3∣m)
    (hw : IsPrimitiveRoot ω 3) (ht : IsPrimitiveRoot t m) :
    Shape m ω t ∧ AxisFree (pole ω t) ∧ (torsion (pole ω t)).ncard=8 := by
  have s : Shape m ω t := ⟨hm,hw,power_lift hd hw.pow_eq_one,ht.pow_eq_one,
    ht.pow_ne_one_of_pos_of_lt (by decide) (by omega)⟩
  have he : t=ω*(t/ω) := (mul_div_cancel₀ _ s.nw).symm
  have h (j : ℕ) (hl : 1≤j) (hr : j≤9) : (t/ω)^j≠1 := by
    intro h
    apply ht.pow_ne_one_of_pos_of_lt (show j*3≠0 by omega) (by omega)
    rw [pow_mul,he,mul_pow,h,mul_one,←pow_mul,mul_comm,pow_mul,hw.pow_eq_one,one_pow]
  exact ⟨s,s.full_eight he (h 9 (by decide) (by decide)) (h 5 (by decide) (by decide))
    (h 7 (by decide) (by decide))⟩

/-- No finite target contains a semilinear projective copy of every unpaired
eight-point domain, even for the exterior chord involutions in this family. -/
theorem infinite_eight (X : Finset ℂ) :
    ∃ F : Form, F.Proper ∧ F.Mixed ∧ AxisFree F ∧ (torsion F).ncard=8 ∧ ¬ Fits F X := by
  by_contra! h
  have he (i : ℕ) : ∃ T : Ticket X, ∃ t F, Mark (6*i+33) T t F := by
    let m := 6*i+33
    obtain ⟨s,ha,hc⟩ := generic (m:=m) (by exact ⟨3*i+16,by unfold m;omega⟩)
      (by unfold m;omega) (by unfold m;omega)
      (Complex.isPrimitiveRoot_exp 3 (by decide)) (Complex.isPrimitiveRoot_exp m (by unfold m;omega))
    exact mark_exists s (Complex.isPrimitiveRoot_exp m (by unfold m;omega)) (h _ s.proper s.mixed ha hc)
  choose T t F hT using he
  obtain ⟨i,j,hij,ht⟩ := Finite.exists_ne_map_eq_of_infinite T
  have h₁ := hT i
  rw [ht] at h₁
  have := mark_unique h₁ (hT j)
  omega

end Ten
end Panel
end Fu

end Directions.BandGap.Lift
