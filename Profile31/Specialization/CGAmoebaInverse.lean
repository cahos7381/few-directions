/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Specialization.CGAmoebaAxis

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A local holomorphic graph from a single transverse derivative. -/

namespace ComplexGap

namespace Amoeba

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [CompleteSpace E]

theorem graph {F : E × ℂ → ℂ} {w : ℂ}
    (hF : ContDiffAt ℂ 1 F 0) (hz : F 0=0) (hw : w≠0)
    (hd : HasDerivAt (fun t => F (0,t)) w 0) :
    ∃ f : E → ℂ, f 0=0 ∧
      ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ f x ∧ F (x,f x)=0 := by
  let L := fderiv ℂ F 0
  have hL : HasFDerivAt F L 0 := (hF.differentiableAt one_ne_zero).hasFDerivAt
  have he : L (0,1)=w := by
    have h : HasFDerivAt F L ((fun t : ℂ => ((0:E),t)) 0) := hL
    exact (h.comp_hasDerivAt 0 (hasFDerivAt_prodMk_right (0:E) (0:ℂ)).hasDerivAt).unique hd
  let T := (ContinuousLinearMap.fst ℂ E ℂ).prod L
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,z⟩ h
    have hx : x=0 := congrArg Prod.fst h
    have ht : L (x,z)=0 := congrArg Prod.snd h
    subst x
    have hu : (0,z) = z • ((0:E),(1:ℂ)) := by simp
    rw [hu,map_smul,he,smul_eq_mul] at ht
    have hz := (mul_eq_zero.mp ht).resolve_right hw
    subst z
    rfl
  have hu : Function.Surjective T :=
    (LinearMap.injective_iff_surjective (f:=T.toLinearMap)).mp hi
  let A : (E × ℂ) ≃L[ℂ] (E × ℂ) := ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hu)
  let G : E × ℂ → E × ℂ := fun x => (x.1,F x)
  have hG : ContDiffAt ℂ 1 G 0 := contDiffAt_fst.prodMk hF
  have hg : HasFDerivAt G (A : (E × ℂ) →L[ℂ] (E × ℂ)) 0 := hasFDerivAt_fst.prodMk hL
  have hg' : G 0=0 := Prod.ext rfl hz
  let J := hG.localInverse hg one_ne_zero
  have hJ : ContDiffAt ℂ 1 J 0 := hg' ▸ hG.to_localInverse hg one_ne_zero
  have hJ' : J 0=0 := by
    have := hG.localInverse_apply_image hg one_ne_zero
    rwa [hg'] at this
  have hj : ∀ᶠ y in 𝓝 0, G (J y)=y := by
    have := (hG.hasStrictFDerivAt hg one_ne_zero).eventually_right_inverse
    rwa [hg'] at this
  let f := fun x : E => (J (x,0)).2
  have hf : ContDiffAt ℂ 1 f 0 :=
    (hJ.comp (f:=fun x:E => (x,(0:ℂ))) (0:E) (contDiffAt_id.prodMk contDiffAt_const)).snd
  refine ⟨f,congrArg Prod.snd hJ',?_⟩
  have ht : Tendsto (fun x : E => (x,(0:ℂ))) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto
  filter_upwards [ht.eventually hj,hf.eventually (by simp)] with x hx hfx
  have h₁ : (J (x,0)).1=x := congrArg Prod.fst hx
  have h₂ : F (J (x,0))=0 := congrArg Prod.snd hx
  refine ⟨hfx.differentiableAt one_ne_zero,?_⟩
  have hm : (x,f x)=J (x,0) := Prod.ext h₁.symm rfl
  rwa [hm]

end Amoeba

end ComplexGap

end Directions.Critical
