module

public import Addenda.Configurations.PeriodRangeExtra

/-!
# Each unconstrained marker raises the dimension by exactly one
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace PeriodRange

open scoped Classical
open AngleGrid AngleRay AngleSieve AngleFlat Matrix
variable {n m r q d h N J K L : ℕ} {S T : Finset ℕ} {ι κ : Type}
  {a i j k l : ι} {b : κ} {f g y : ι → ℝ} {w : κ → ℝ} {e : ι ≃ κ}
  {c : ℝ} {t : ℤ}

theorem flag_obeys (hh : good (f ∘ drop a) (flag ι) c) :
    obeys (some a) (extra a f c) (flag ι) 0 := by
  refine ⟨flag_some _,fun i j k l t ht he => ?_⟩
  rw [mul_zero,add_zero]
  exact (hh i j k l t ht he).2

theorem extra_dim [Fintype ι] (hh : good (f ∘ drop a) (flag ι) c) :
    dim (some a) (extra a f c)=dim a f+1 := by
  let L : space (some a) (extra a f c) →ₗ[ℝ] space a f × ℝ := {
    toFun := fun u => (⟨u.val ∘ some,restrict_extra u.property⟩,u.val none)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hb : Function.Bijective L := by
    constructor
    · intro u v he
      apply Subtype.ext
      funext i
      cases i with
      | none => exact congrArg Prod.snd he
      | some i => exact congrFun (congrArg (fun p => p.1.val) he) i
    rintro ⟨u,x⟩
    have hu : obeys a f u.val 0 := u.property
    have hv := (lift_extra hh hu).add ((flag_obeys hh).scale x)
    rw [mul_zero,add_zero] at hv
    refine ⟨⟨_,hv⟩,Prod.ext (Subtype.ext ?_) ?_⟩
    · change ((u.val ∘ drop a)+x • flag ι) ∘ some=u.val
      ext i
      simp [drop,flag_some]
    change ((u.val ∘ drop a)+x • flag ι) none=x
    simp [drop,flag_none,hu.1]
  have he := (LinearEquiv.ofBijective L hb).finrank_eq
  simpa only [Module.finrank_prod,Module.finrank_self,dim] using he

theorem attained.free (h : attained n q d) : attained (n+1) (q+1) d := by
  obtain ⟨f,hf,hi,hq,hd⟩ := h
  obtain ⟨c,hc,hh⟩ := choose_mix (f ∘ drop 0) (flag _) (show (0:ℝ)<1 by norm_num)
  refine attain (by simp) (extra_normal hf hc) (extra_inj hi hh) ?_ ((extra_period hh).trans hd)
  rw [extra_dim hh,dim_eq,hq]

theorem attained.more (h : attained n q d) (b : ℕ) : attained (n+b) (q+b) d := by
  induction b with
  | zero => exact h
  | succ b ih => exact ih.free

end PeriodRange

end Directions
