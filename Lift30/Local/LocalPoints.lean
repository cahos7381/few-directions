/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalBridge
/-!
# Recovering points by intersecting two labelled lines

The first two points become the origin and the chosen representative of
their joining ray. All remaining points are recovered by field operations.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Function
open scoped Classical

namespace Directions.BandGap.Lift.Projective

open Rank

section Field
variable {L E : Type*} [Field L] [Field E] {x y z b : L × L}

def meet (x y z : L × L) := (cross x z/cross y z) • y

theorem meet_image (φ : L →+* E) (x y z : L × L) :
    image φ (meet x y z) = meet (image φ x) (image φ y) (image φ z) := by
  rw [meet,meet,image_smul,image_cross,image_cross,map_div₀]

theorem meet_eq (he : cross y z ≠ 0) (hy : Ray b y) (hz : Ray (b-x) z) :
    meet x y z = b := by
  obtain ⟨a,_,rfl⟩ := hy
  have h := hz.parallel
  rw [cross_sub,cross_smul_left] at h
  rw [meet,← sub_eq_zero.mp h,mul_div_cancel_right₀ _ he]

end Field

variable {K : IntermediateField ℚ ℝ} {p p' : Profile} {i j s : ℤ}

def xy (p : Profile) (i : ℤ) := (p.V i,p.U i)

def line (K : IntermediateField ℚ ℝ) (p : Profile) (i j : ℤ) :=
  dir K p (p.grid.hit i j)

def point (K : IntermediateField ℚ ℝ) (p : Profile) (i : ℤ) : K × K :=
  if i = 0 then 0 else if i = 1 then line K p 0 1 else
    let m := bridge p i
    let q := meet (line K p 0 1) (line K p 0 m) (line K p 1 m)
    meet q (line K p 0 i) (line K p m i)

theorem point_zero (K : IntermediateField ℚ ℝ) (p : Profile) : point K p 0 = 0 :=
  ite_eq_left rfl

theorem point_one (K : IntermediateField ℚ ℝ) (p : Profile) :
    point K p 1 = line K p 0 1 := by simp [point]

theorem one_ne (K : IntermediateField ℚ ℝ) (p : Profile) : point K p 1 ≠ 0 := by
  rw [point_one]
  exact dir_ne K p _

theorem Known.line_ray (h : Known K p) (hne : i ≠ j) :
    Ray (image K.val.toRingHom (line K p i j))
      (act (frame p 0) (xy p j-xy p i)) := by
  apply (h.ray_of_active (active_hit p hne)).trans
  apply Ray.transform
  apply Ray.symm
  refine ⟨p.V j - p.V i,sub_ne_zero.mpr (h.input.injective.ne hne.symm),?_⟩
  ext
  · simp [xy,slope]
  simp only [xy,slope,Prod.snd_sub,Prod.smul_snd,smul_eq_mul]
  exact (h.input.crossing _ _ hne).trans (mul_comm ..)

theorem Known.recover (h : Known K p) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ i, image K.val.toRingHom (point K p i) =
      a • act (frame p 0) (xy p i - xy p 0) := by
  have h₀ : (0:ℤ) ≠ 1 := by decide
  obtain ⟨a,ha,he⟩ := h.line_ray h₀
  refine ⟨a,ha,?_⟩
  intro i
  by_cases hi : 0 = i
  · subst i
    rw [point_zero,image_zero,sub_self,act_zero,smul_zero]
  by_cases hj : 1 = i
  · subst i
    rwa [point_one]
  let m := bridge p i
  obtain ⟨h₁,h₂,h₃⟩ := bridge_ne p i
  obtain ⟨h₄,h₅⟩ := h.usable_bridge hi
  have hq : image K.val.toRingHom (meet (line K p 0 1) (line K p 0 m) (line K p 1 m)) =
      a • act (frame p 0) (xy p m - xy p 0) := by
    rw [meet_image]
    apply meet_eq
    · rw [image_cross,map_ne_zero_iff _ K.val.toRingHom.injective]
      exact h.independent (active_hit p h₁) (active_hit p h₂) h₄
    · exact Ray.trans ⟨a,ha,rfl⟩ (h.line_ray h₁).symm
    rw [he,← smul_sub,← act_sub,sub_sub_sub_cancel_right]
    exact Ray.trans ⟨a,ha,rfl⟩ (h.line_ray h₂).symm
  rw [point,ite_eq_right (Ne.symm hi),ite_eq_right (Ne.symm hj),meet_image]
  apply meet_eq
  · rw [image_cross,map_ne_zero_iff _ K.val.toRingHom.injective]
    exact h.independent (active_hit p hi) (active_hit p h₃) h₅
  · exact Ray.trans ⟨a,ha,rfl⟩ (h.line_ray hi).symm
  rw [hq,← smul_sub,← act_sub,sub_sub_sub_cancel_right]
  exact Ray.trans ⟨a,ha,rfl⟩ (h.line_ray h₃).symm

theorem Known.read (h : Known K p) (hne : i ≠ j) :
    Ray (point K p i - point K p j) (line K p i j) := by
  obtain ⟨a,ha,he⟩ := h.recover
  apply ray_of_image K.val.toRingHom
  rw [image_sub,he,he,← smul_sub,← act_sub,sub_sub_sub_cancel_right]
  apply Ray.trans _ (h.line_ray hne).symm
  exact ⟨-a,neg_ne_zero.mpr ha,by rw [neg_smul,← smul_neg,act_sub,act_sub,neg_sub]⟩

section Measurable

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → Profile}

theorem measurable_line (h : Source μ P) (K : IntermediateField ℚ ℝ) [NumberField K]
    {i j : ℤ} (he : i ≠ j) : Measurable (fun ω => line K (P ω) i j) :=
  measurable_watch (Y:=fun ω => dir K (P ω)) (h.measurable_hit he) (measurable_dir h K)

theorem measurable_meet {L : Type*} [Field L] [MeasurableSpace L] [MeasurableSingletonClass L]
    [Countable L] {x y z : Ω → L × L} (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) :
    Measurable (fun ω => meet (x ω) (y ω) (z ω)) :=
  (measurable_of_countable (fun p : (L × L) × (L × L) × (L × L) =>
    meet p.1 p.2.1 p.2.2)).comp (hx.prodMk (hy.prodMk hz))

theorem measurable_point (h : Source μ P) (K : IntermediateField ℚ ℝ) [NumberField K] (i : ℤ) :
    Measurable (fun ω => point K (P ω) i) := by
  have := countable_field K
  by_cases hi : i = 0
  · subst i
    simp only [point_zero]
    exact measurable_const
  by_cases hj : i = 1
  · subst i
    simp only [point_one]
    exact measurable_line h K zero_ne_one
  simp only [point,ite_eq_right hi,ite_eq_right hj]
  let Y := fun ω n =>
    let m := distant i n
    let q := meet (line K (P ω) 0 1) (line K (P ω) 0 m) (line K (P ω) 1 m)
    meet q (line K (P ω) 0 i) (line K (P ω) m i)
  apply measurable_watch (Y:=Y) (measurable_ticket h (Ne.symm hi))
  intro n
  obtain ⟨ha,hb,hc⟩ := distant_ne i n
  exact measurable_meet (measurable_meet (measurable_line h K zero_ne_one)
    (measurable_line h K ha) (measurable_line h K hb)) (measurable_line h K (Ne.symm hi))
      (measurable_line h K hc)

end Measurable
end Directions.BandGap.Lift.Projective

