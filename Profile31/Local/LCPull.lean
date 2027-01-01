/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCGrowth

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! An affine action changes differences by its linear part.
The cost of iterating it is linear. -/

variable {A : Finset ℂ} {q : ℂ} {e : ℕ}

theorem power_action (ha : Action A e q) (n : ℕ) :
    Action A (n*e) (q^n) := by
  obtain ⟨a,hq,ha⟩ := ha
  induction n with
  | zero =>
    refine ⟨0,by simp,?_⟩
    simpa [Function.id_def] using Near.refl A
  | succ n ih =>
    obtain ⟨b,_,hb⟩ := ih
    refine ⟨q^n*a+b,pow_ne_zero _ hq,?_⟩
    rw [Nat.succ_mul]
    convert hb.comp ha using 1
    funext x
    rw [Function.comp_apply,pow_succ]
    ring

theorem inv_action (ha : Action A e q) : Action A e q⁻¹ := by
  obtain ⟨b,hq,ha⟩ := ha
  refine ⟨-(q⁻¹*b),inv_ne_zero hq,ha.inv ?_ ?_⟩
  · intro x
    dsimp only
    rw [mul_add,inv_mul_cancel_left₀ hq,add_neg_cancel_right]
  · intro x
    dsimp only
    rw [mul_add,mul_neg,mul_inv_cancel_left₀ hq,mul_inv_cancel_left₀ hq,add_assoc,neg_add_cancel,add_zero]

namespace Frame

open Real

variable {q : ℂ} {n D P e E : ℕ} {A B : Finset ℂ} (F : Frame q n D P B)

theorem pull_eq {b : ℂ} (hq : q≠0) (A : Finset ℂ) :
    energy A F.pulled = energy (A.image (fun x => q^n*x+b)) F.small := by
  let f := fun x : ℂ => q^n*x+b
  have hi : Function.Injective f := fun _ _ h => mul_left_cancel₀ (pow_ne_zero _ hq) (add_right_cancel h)
  have he (x : ℂ) : (hood A F.pulled x).image f = hood (A.image f) F.small (f x) := by
    ext y
    constructor
    · intro hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      obtain ⟨hz,hm⟩ := member.mp hz
      exact member.mpr ⟨mem_image_of_mem _ hz,by
        simpa only [f,add_sub_add_right_eq_sub,←mul_sub] using (show F.small (q^n*(z-x)) from hm)⟩
    intro hy
    obtain ⟨hy,hm⟩ := member.mp hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨z,member.mpr ⟨hz,by
      simpa only [pulled,f,add_sub_add_right_eq_sub,←mul_sub] using hm⟩,rfl⟩
  unfold energy
  rw [sum_image hi.injOn]
  refine sum_congr rfl fun x _ => ?_
  change log (volume A F.pulled x) = log (volume (A.image f) F.small (f x))
  rw [volume,volume,←he,card_image_of_injective _ hi]

end Frame

end LocalSize

end ComplexGap

end Directions.Critical
