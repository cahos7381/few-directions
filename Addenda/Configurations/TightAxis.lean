module

public import Addenda.Configurations.TightRow

/-!
# A single direction perpendicular to the projection kernel
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Tight

open scoped Classical
open Gauge Parcel Atlas Spectrum
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}

variable {M : ℂ → ℕ} {F : ℂ → Finset ℂ} {o p q r₁ r₂ : ι}
variable {f : ℂ → ℂ}

def normal (f : ℂ → ℂ) (a b : ℂ) := conj (f a)*f b+1=0

theorem normal.ne (h : normal f a b) : a ≠ b := by
  intro he
  subst b
  unfold normal at h
  rw [mul_comm,mul_conj,←ofReal_one,←ofReal_add] at h
  exact ofReal_ne_zero.mpr (add_pos_of_nonneg_of_pos (normSq_nonneg _) zero_lt_one).ne' h

theorem normal.unique (hf : Function.Injective f) (ha : normal f a b)
    (hc : normal f a c) : b=c := by
  have hn : conj (f a) ≠ 0 := by
    intro he
    simp [normal,he] at ha
  exact hf (mul_left_cancel₀ hn (add_right_cancel
    (show conj (f a)*f b+1 = conj (f a)*f c+1 from ha.trans hc.symm)))

theorem normal.proj_eq (hn : normal f a d) (hf : parallelFrame x y u v f)
    (hd : along x y d i j) : proj u v (f a) i = proj u v (f a) j := by
  apply sub_eq_zero.mp
  rw [diff_proj hf hd,show conj (f a)*f d+1 = 0 from hn,zero_mul]

theorem normal_of_proj (hf : parallelFrame x y u v f)
    (hd : along x y d i j) (hn : x i≠x j) (he : proj u v (f a) i = proj u v (f a) j) :
    normal f a d := by
  have ht := diff_proj hf hd a
  rw [he,sub_self] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_right (sub_ne_zero.mpr (mt (hf.1 _ _).mp hn))

theorem normal.along_of_eq (ha : normal f a d) (hc : Chart S x y)
    (hf : parallelFrame x y u v f) (hi : i∈S) (hj : j∈S)
    (he : proj u v (f a) i = proj u v (f a) j) : along x y d i j := by
  by_cases he' : x i=x j
  · simp [along,he',hc.sep i hi j hj he']
  have hu : d=Gauge.slope x y i j := ha.unique hf.2.1 (normal_of_proj hf (along_slope he') he' he)
  rw [hu]
  exact along_slope he'

theorem joint_zero (hf : parallelFrame x y u v f) (hab : a ≠ b)
    (ha : proj u v (f a) i = 0) (hb : proj u v (f b) i = 0) :
    u i=0 ∧ v i=0 := by
  have hn : conj (f a)-conj (f b)≠0 :=
    sub_ne_zero.mpr fun he => hab (hf.2.1 ((show Function.Injective (conj : ℂ → ℂ) from fun _ _ h => by simpa using congrArg (conj : ℂ → ℂ) h) he))
  unfold proj at ha hb
  have hv : v i=0 := (mul_eq_zero.mp (show (conj (f a)-conj (f b))*v i=0 by
    linear_combination ha-hb)).resolve_left hn
  exact ⟨by simpa [hv] using ha,hv⟩

end Tight

end Directions
