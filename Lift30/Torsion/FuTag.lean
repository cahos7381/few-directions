/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuSpecialize

/-!
# Projectivities preserve the modular labels
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu.Packing

open Polynomial _root_.Directions.Torsion

variable {F : Form} {a b c t x y z v w : ℂ}

theorem distance (h : F.Holds a x) (k : F.Holds b y) :
    (x-y)*((F.a*a+F.b)*(F.a*b+F.b)) = (a-b)*(F.b*F.c-F.a*F.d) := by
  unfold Form.Holds at *
  linear_combination (F.a*b+F.b)*h - (F.a*a+F.b)*k

theorem cross (hf : F.Proper)
    (ha : F.Holds a x) (hb : F.Holds b y) (hc : F.Holds c z) (ht : F.Holds t v) :
    (a-c)*(b-t)*((x-v)*(y-z)) = (x-z)*(y-v)*((a-t)*(b-c)) := by
  let d (s : ℂ) := F.a*s+F.b
  let D := F.b*F.c-F.a*F.d
  have pair {α β γ δ i j k l : ℂ} (hi : F.Holds α i) (hj : F.Holds β j)
      (hk : F.Holds γ k) (hl : F.Holds δ l) :
      (i-j)*(k-l)*(d α*d β*(d γ*d δ)) = (α-β)*(γ-δ)*D^2 := by
    calc
      _ = (i-j)*(d α*d β)*((k-l)*(d γ*d δ)) := by ring
      _ = _ := by rw [distance hi hj,distance hk hl]; unfold D; ring
  have h := pair ha ht hb hc
  have g := pair ha hc hb ht
  rw [show d a*d t*(d b*d c) = d a*d c*(d b*d t) by ring] at h
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (hf.den ha) (hf.den hc))
    (mul_ne_zero (hf.den hb) (hf.den ht)))
  rw [mul_assoc ((a-c)*(b-t)),h,mul_right_comm ((x-z)*(y-v)),g]
  ring

variable {A B C T X₀ Y Z V : ℕ}

theorem tag_zero (a b c : ℕ) : tag a b c a = 0 := by
  apply tag_eq_zero_aux
  rw [castTag,sub_self,zero_mul,zero_pow (by decide),mul_zero]
where
  tag_eq_zero_aux (h : (tag a b c a : K) = 0) : tag a b c a = 0 := by
    have he := congrArg ZMod.val h
    rwa [ZMod.val_natCast,Nat.mod_eq_of_lt (show tag a b c a < 181 from
      Nat.mod_lt _ (by decide)),ZMod.val_zero] at he

theorem tag_preserved (hw : IsPrimitiveRoot w 60) (hf : F.Proper)
    (ha : F.Holds (w^A) (w^X₀)) (hb : F.Holds (w^B) (w^Y))
    (hc : F.Holds (w^C) (w^Z)) (ht : F.Holds (w^T) (w^V))
    (hbc : B ≠ C) (hyz : Y ≠ Z)
    (hA : A<60) (hB : B<60) (hC : C<60) (hT : T<60)
    (hX : X₀<60) (hY : Y<60) (hZ : Z<60) (hV : V<60) :
    tag A B C T = tag X₀ Y Z V := by
  by_cases e : A=T
  · subst T
    have ee := hw.pow_inj hX hV (hf.unique ha ht)
    subst V
    rw [tag_zero,tag_zero]
  have e' : X₀ ≠ V := by
    rintro rfl
    exact e (hw.pow_inj hA hT (hf.inject ha ht))
  apply tag_eq
  rw [castTag,castTag]
  apply power_cancel
  · exact mul_ne_zero (sub_ne_zero.mpr fun h => e (primitive_six.pow_inj hA hT h))
      (sub_ne_zero.mpr fun h => hbc (primitive_six.pow_inj hB hC h))
  · exact mul_ne_zero (sub_ne_zero.mpr fun h => e' (primitive_six.pow_inj hX hV h))
      (sub_ne_zero.mpr fun h => hyz (primitive_six.pow_inj hY hZ h))
  let P : ℤ[X] :=
    (X^A-X^C)*(X^B-X^T)*((X^X₀-X^V)*(X^Y-X^Z)) -
      (X^X₀-X^Z)*(X^Y-X^V)*((X^A-X^T)*(X^B-X^C))
  have h : aeval w P = 0 := by
    simp only [P,map_mul,map_pow,map_sub,aeval_X,sub_eq_zero]
    exact cross hf ha hb hc ht
  have hs := specialize hw h
  simpa only [P,map_mul,map_pow,map_sub,aeval_X,sub_eq_zero] using hs

end Directions.BandGap.Lift.Fu.Packing
