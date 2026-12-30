/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalMatrix
/-!
# Sending three distinct rays to the horizontal, vertical and diagonal rays

The multiplier in a change of frame is shared by all vectors.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace Directions.BandGap.Lift.Projective

variable {K E : Type*} [Field K] [Field E]
    {x y z p q r : K × K} {a b c : K}

structure Triple (x y z : K × K) : Prop where
  xy : cross x y ≠ 0
  zx : cross z x ≠ 0
  zy : cross z y ≠ 0

theorem Triple.move (h : Triple x y z) (m : Matrix K) :
    Triple (act m x) (act m y) (act m z) := by
  constructor <;> rw [cross_act]
  · exact mul_ne_zero (determinant_ne m) h.xy
  · exact mul_ne_zero (determinant_ne m) h.zx
  exact mul_ne_zero (determinant_ne m) h.zy

theorem Triple.rays (h : Triple x y z) (hp : Ray p x) (hq : Ray q y) (hr : Ray r z) :
    Triple p q r :=
  ⟨hp.independent hq h.xy,hr.independent hp h.zx,hr.independent hq h.zy⟩

theorem triple_image (φ : K →+* E) :
    Triple (image φ x) (image φ y) (image φ z) ↔ Triple x y z := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    rw [image_cross,map_ne_zero_iff φ φ.injective] at h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  rintro ⟨h₁,h₂,h₃⟩
  constructor <;> rw [image_cross,map_ne_zero_iff φ φ.injective] <;> assumption

def raw (x y z : K × K) : (K × K) × (K × K) :=
  ((y.2*cross z x,-y.1*cross z x),(x.2*cross z y,-x.1*cross z y))

theorem raw_ne (h : Triple x y z) :
    (raw x y z).1.1*(raw x y z).2.2-(raw x y z).1.2*(raw x y z).2.1 ≠ 0 := by
  have he : (raw x y z).1.1*(raw x y z).2.2-(raw x y z).1.2*(raw x y z).2.1 =
      -(cross x y*cross z x*cross z y) := by
    simp only [raw,cross]
    ring
  rw [he]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h.xy h.zx) h.zy)

def canonical (x y z : K × K) : Matrix K :=
  if h : Triple x y z then ⟨raw x y z,raw_ne h⟩ else unitMatrix

theorem canonical_act (h : Triple x y z) (v : K × K) :
    act (canonical x y z) v =
      (cross v y*cross z x,cross v x*cross z y) := by
  rw [canonical,dite_eq_left h]
  ext <;> simp only [act,raw,cross] <;> ring

theorem canonical_extend (φ : K →+* E) (h : Triple x y z) :
    extend φ (canonical x y z) = canonical (image φ x) (image φ y) (image φ z) := by
  rw [canonical,dite_eq_left h,canonical,dite_eq_left ((triple_image φ).mpr h)]
  apply Subtype.ext
  simp [extend,raw,image,cross]

theorem canonical_move (h : Triple x y z) (m : Matrix K)
    (hp : Ray p (act m x)) (hq : Ray q (act m y)) (hr : Ray r (act m z)) :
    ∃ e : K, e ≠ 0 ∧ ∀ v, act (canonical p q r) (act m v) = e • act (canonical x y z) v := by
  have ht := (h.move m).rays hp hq hr
  obtain ⟨a,ha,rfl⟩ := hp
  obtain ⟨b,hb,rfl⟩ := hq
  obtain ⟨c,hc,rfl⟩ := hr
  refine ⟨a*b*c*determinant m^2,mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc)
    (pow_ne_zero _ (determinant_ne m)),?_⟩
  intro v
  rw [canonical_act ht,canonical_act h,cross_smul_right,cross_smul,cross_smul_right,cross_smul]
  ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,cross_act] <;> ring

theorem triple_slope (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Triple (slope a) (slope b) (slope c) := by
  constructor <;> rw [cross_slope,sub_ne_zero]
  exacts [hab.symm,hac,hbc]

def chart (a b c : K) : Matrix K := canonical (slope a) (slope b) (slope c)

theorem chart_act (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (t : K) :
    act (chart a b c) (slope t) = ((b-t)*(a-c),(a-t)*(b-c)) := by
  rw [chart,canonical_act (triple_slope hab hac hbc)]
  simp only [cross_slope]

theorem chart_shift (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (s : K) :
    ∃ e : K, e ≠ 0 ∧ ∀ v,
      act (chart (a-s) (b-s) (c-s)) (act (shear s) v) = e • act (chart a b c) v := by
  exact canonical_move (triple_slope hab hac hbc) (shear s)
    (by rw [shear_slope];exact .refl _) (by rw [shear_slope];exact .refl _)
    (by rw [shear_slope];exact .refl _)

end Directions.BandGap.Lift.Projective

