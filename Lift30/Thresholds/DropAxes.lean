/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.DropTorsion
/-!
# The real coordinate chart of the cyclotomic field
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Lift.Drop

open Arithmetic Phase Corona
variable {t q : ℕ} {P : Finset ℂ} {x y z w : ℂ} {K : IntermediateField ℚ ℝ} {F : PlaneMap}

theorem axes_cyclo (h : ‖w‖ = 1) (hw : w.re ∈ K) (hz : z ∈ cyclo w) :
    Axes K w.im z := by
  have hu : w.im^2 ∈ K := by
    have he := normSq_eq_norm_sq w
    rw [h,one_pow,normSq_apply] at he
    rw [show w.im^2=1-w.re*w.re by nlinarith]
    exact K.sub_mem K.one_mem (K.mul_mem hw hw)
  refine IntermediateField.adjoin_induction ℚ
    (motive:=fun a (_ : a ∈ cyclo w) => Axes K w.im a) ?_ ?_ ?_ ?_ ?_ hz
  · rintro x (rfl : x=w)
    exact ⟨hw,1,K.one_mem,by simp⟩
  · intro a
    exact ⟨by simp,0,K.zero_mem,by simp⟩
  · rintro a b _ _ ⟨ha,u,hu',hau⟩ ⟨hb,v,hv,hbv⟩
    exact ⟨K.add_mem ha hb,u+v,K.add_mem hu' hv,by rw [add_im,hau,hbv,add_mul]⟩
  · rintro a _ ⟨ha,u,hu',hau⟩
    have hn : normSq a ∈ K := by
      rw [normSq_apply,hau,show u*w.im*(u*w.im)=u^2*w.im^2 by ring]
      exact K.add_mem (K.mul_mem ha ha) (K.mul_mem (K.pow_mem hu' 2) hu)
    exact ⟨by rw [inv_re];exact K.div_mem ha hn,
      -u / normSq a,K.div_mem (K.neg_mem hu') hn,by rw [inv_im,hau];ring⟩
  · exact fun _ _ _ _ => Axes.mul hu

theorem primitive_im (ht : 2 < t) (hw : IsPrimitiveRoot w t) : w.im ≠ 0 := by
  have h₀ : 0 < t := by omega
  have hu := roots_unit h₀ ((mem_roots h₀).mpr hw.pow_eq_one)
  intro hi
  have hw' : conj w = w := Complex.ext (by simp) (by simp [hi])
  exact hw.pow_ne_one_of_pos_of_lt (by decide : (2:ℕ)≠0) (by omega)
    (by simpa only [sq,hw'] using unit_conj hu)

theorem cyclo_span (h : ‖w‖ = 1) (hw : w.re ∈ K) (hz : z ∈ cyclo w) :
    ∃ a∈K, ∃ b∈K, z = (a:ℂ)+(b:ℂ)*w := by
  obtain ⟨hr,b,hb,he⟩ := axes_cyclo h hw hz
  refine ⟨z.re-b*w.re,K.sub_mem hr (K.mul_mem hb hw),b,hb,?_⟩
  apply Complex.ext <;> simp [he]

theorem point_add (hx : PointOver K x) (hy : PointOver K y) :
    PointOver K (x+y) := ⟨K.add_mem hx.1 hy.1,K.add_mem hx.2 hy.2⟩

theorem point_sub (hx : PointOver K x) (hy : PointOver K y) :
    PointOver K (x-y) := ⟨K.sub_mem hx.1 hy.1,K.sub_mem hx.2 hy.2⟩

theorem point_smul {a : ℝ} (ha : a∈K) (hx : PointOver K x) :
    PointOver K (a • x) := by
  rw [real_smul]
  exact ⟨by simpa using K.mul_mem ha hx.1,by simpa using K.mul_mem ha hx.2⟩

theorem point_linear (h₀ : PointOver K (F 0)) (hx : PointOver K (F x)) :
    PointOver K (F.linear x) := by
  simpa only [affine_sub,sub_zero] using point_sub hx h₀

theorem map_linear_sum (F : PlaneMap) (x w : ℂ) (a b : ℝ) :
    F.linear (x*((a:ℂ)+(b:ℂ)*w)) = a • F.linear x + b • F.linear (x*w) := by
  rw [←map_smul,←map_smul,←map_add,real_smul,real_smul]
  congr 1
  ring

end Directions.BandGap.Lift.Drop
