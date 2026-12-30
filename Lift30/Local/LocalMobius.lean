/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalChartData
public import Lift30.Local.LocalInversion
public import Lift30.Local.LocalMatrix

/-!
# Matrix actions on the compactified line

Use slope for finite rays, and the point at infinity for a vertical ray.
-/

@[expose] public section
noncomputable section
open Function
open scoped Classical

namespace Directions.BandGap.Lift.Pole

open Projective
attribute [local instance] pointMetric pointMeasurable pointBorel

variable {K E : Type} [Field K] [NormedField E]

def vector (z : OnePoint E) : E × E :=
  if z = OnePoint.infty then (0,1) else (1,unpoint z)

def project (x : E × E) : OnePoint E :=
  if x.1 = 0 then OnePoint.infty else OnePoint.some (x.2 / x.1)

theorem vector_infty : vector (OnePoint.infty : OnePoint E) = (0,1) := by simp [vector]

theorem vector_some (x : E) : vector (OnePoint.some x) = (1,x) := by
  simp [vector,unpoint_some]

theorem vector_ne (z : OnePoint E) : vector z ≠ 0 := by
  unfold vector
  split <;> simp

theorem project_vector (z : OnePoint E) : project (vector z) = z := by
  induction z using OnePoint.rec with
  | infty => rw [vector_infty];simp [project]
  | coe x => rw [vector_some];simp [project]

theorem vector_project {x : E × E} (hx : x ≠ 0) : Ray x (vector (project x)) := by
  unfold project
  split
  · next he =>
    rw [vector_infty]
    exact ⟨x.2,fun hh => hx (Prod.ext he hh),by ext <;> simp [he]⟩
  next he =>
    rw [vector_some]
    exact ⟨x.1,he,by ext <;> simp [mul_div_cancel₀ _ he]⟩

theorem project_ray {x y : E × E} (h : Ray x y) : project x = project y := by
  obtain ⟨a,ha,rfl⟩ := h
  simp [project,ha,mul_div_mul_left _ _ ha]

theorem project_iff {x y : E × E} (hx : x ≠ 0) (hy : y ≠ 0) :
    project x = project y ↔ Ray x y := by
  refine ⟨fun he => ?_,project_ray⟩
  have hh := vector_project hx
  rw [he] at hh
  exact hh.trans (vector_project hy).symm

theorem project_affine (a b : E) (x : E × E) :
    project (x.1,a*x.2+b*x.1) = pointAffine a b (project x) := by
  by_cases hx : x.1 = 0
  · simp only [project,hx,ite_true]
    rfl
  simp only [project,ite_eq_right hx,pointAffine,OnePoint.map_some,OnePoint.some_eq_iff]
  field_simp

theorem project_swap {x : E × E} (hx : x ≠ 0) :
    project (x.2,x.1) = pointInv (project x) := by
  by_cases hi : x.1 = 0
  · have hj : x.2 ≠ 0 := fun h => hx (Prod.ext hi h)
    simp [project,hi,hj,pointInv_infty]
  by_cases hj : x.2 = 0
  · simp [project,hi,hj,pointInv_zero]
  simp [project,hi,hj,pointInv_some (div_ne_zero hj hi),inv_div]

def mobius (m : Projective.Matrix E) (z : OnePoint E) : OnePoint E :=
  project (act m (vector z))

theorem mobius_project (m : Projective.Matrix E) {x : E × E} (hx : x ≠ 0) :
    project (act m x) = mobius m (project x) :=
  project_ray ((vector_project hx).transform m)

theorem bijective_affine {a : E} (ha : a ≠ 0) (b : E) : Bijective (pointAffine a b) := by
  have hf (x : OnePoint E) :
      pointAffine a⁻¹ (-b/a) (pointAffine a b x) = x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe x =>
      simp only [pointAffine,OnePoint.map_some,OnePoint.some_eq_iff]
      field_simp
      ring
  have hg (x : OnePoint E) :
      pointAffine a b (pointAffine a⁻¹ (-b/a) x) = x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe x =>
      simp only [pointAffine,OnePoint.map_some,OnePoint.some_eq_iff]
      field_simp
      ring
  exact ⟨LeftInverse.injective hf,RightInverse.surjective hg⟩

theorem mobius_affine {m : Projective.Matrix E} (hb : m.val.1.2 = 0)
    (ha : m.val.1.1 ≠ 0) :
    mobius m = pointAffine (m.val.2.2 / m.val.1.1) (m.val.2.1 / m.val.1.1) := by
  ext z
  rw [mobius,← project_vector z ,←project_affine,project_vector]
  apply project_ray
  exact ⟨m.val.1.1,ha,by ext <;> simp only [act,hb,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul] <;> field_simp <;> ring⟩

theorem mobius_inversion {m : Projective.Matrix E} (hb : m.val.1.2 ≠ 0) :
    mobius m = pointAffine (m.val.2.1 - m.val.2.2 / m.val.1.2 * m.val.1.1)
      (m.val.2.2 / m.val.1.2) ∘ pointInv ∘ pointAffine m.val.1.2 m.val.1.1 := by
  funext z
  let x := vector z
  let y := (x.1,m.val.1.2*x.2+m.val.1.1*x.1)
  have hy : y ≠ 0 := by
    intro he
    have h₁ : x.1 = 0 := congrArg Prod.fst he
    have h₂ : m.val.1.2*x.2 + m.val.1.1*x.1 = 0 := congrArg Prod.snd he
    rw [h₁,mul_zero,add_zero] at h₂
    exact vector_ne z (Prod.ext h₁ ((mul_eq_zero.mp h₂).resolve_left hb))
  have hh : pointAffine m.val.1.2 m.val.1.1 z = project y :=
    by simpa only [x,project_vector] using (project_affine m.val.1.2 m.val.1.1 x).symm
  simp only [comp_apply,hh,← project_swap hy,← project_affine]
  apply congrArg project
  ext <;> simp only [act,x,y] <;> field_simp <;> ring

variable [ProperSpace E]

theorem continuous_affine {a : E} (ha : a ≠ 0) (b : E) : Continuous (pointAffine a b) :=
  continuous_pointAffine continuous_const continuous_const continuous_id (fun _ => ha)

theorem mobius_ok (m : Projective.Matrix E) :
    Continuous (mobius m) ∧ Bijective (mobius m) := by
  by_cases hb : m.val.1.2 = 0
  · have hh := m.property
    rw [hb,zero_mul,sub_zero,mul_ne_zero_iff] at hh
    have ha := div_ne_zero hh.2 hh.1
    rw [mobius_affine hb hh.1]
    exact ⟨continuous_affine ha _,bijective_affine ha _⟩
  have ht : m.val.2.1 - m.val.2.2 / m.val.1.2 * m.val.1.1 ≠ 0 := by
    intro he
    field_simp at he
    apply m.property
    linear_combination -he
  rw [mobius_inversion hb]
  exact ⟨(continuous_affine ht _).comp (continuous_pointInv.comp (continuous_affine hb _)),
    (bijective_affine ht _).comp (pointInv_involutive.bijective.comp (bijective_affine hb _))⟩

def ray (φ : K →+* E) (x : K × K) : OnePoint E := project (image φ x)

def action (φ : K →+* E) (m : Projective.Matrix K) := mobius (extend φ m)

theorem local_action (φ : K →+* E) : LocalAction φ (ray φ) (action φ) := by
  refine ⟨fun m => (mobius_ok _).1,fun m => (mobius_ok _).2,?_,?_⟩
  · intro x y hx hy
    rw [ray,ray,project_iff ((image_ne φ).mpr hx) ((image_ne φ).mpr hy)]
    exact ⟨ray_of_image φ,fun h => h.map φ⟩
  intro m x hx
  rw [ray,← act_extend,mobius_project _ ((image_ne φ).mpr hx)]
  rfl

end Directions.BandGap.Lift.Pole
