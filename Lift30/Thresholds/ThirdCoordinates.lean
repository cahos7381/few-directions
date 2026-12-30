/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.ThirdLeast
/-!
# Recovering actual coordinates and lattice representatives
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


theorem det_cancel (hv : PointOver K x) (hu : PointOver K y) (hw : PointOver K w)
    (hn : det y w≠0) (he : z=α • y) (he' : z-x=β • w) : PointOver K z := by
  have hd : α=det x w/det y w := by
    rw [eq_div_iff hn]
    rw [he] at he'
    have h₁ := congrArg Complex.re he'
    have h₂ := congrArg Complex.im he'
    simp only [Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul] at h₁ h₂
    unfold det
    linear_combination w.im*h₁-w.re*h₂
  exact he.symm ▸ point_smul (hd.symm ▸ K.div_mem (hv.det_mem hw) (hu.det_mem hw)) hu

theorem at_two_points (hg : General P) (hp : ∀ s : ℝ, some s∈slopes P → s∈K)
    (ha : a∈P) (hb : b∈P) (hne : a≠b) :
    ∃ F : PlaneMap, ∀ z∈P, PointOver K (F z) := by
  obtain ⟨x,hx,hx',he⟩ := representative hp hb ha hne.symm
  obtain ⟨r,hr⟩ := (code_eq_iff hx' (sub_ne_zero.mpr hne.symm)).mp he
  have hr' : r≠0 := by rintro rfl;rw [zero_smul] at hr;exact hx' hr.symm
  let F := changeAxes r 0 0 r (-(r*a.re)) (-(r*a.im)) (by simp [hr'])
  have hf : ∀ z, F z=r • (z-a) := by
    intro z
    apply Complex.ext <;> simp [F] <;> ring
  refine ⟨F,?_⟩
  intro z hz
  rw [hf]
  by_cases h₁ : z=a
  · simp [h₁,PointOver]
  by_cases h₂ : z=b
  · rwa [h₂,hr]
  obtain ⟨u,hu,hu',eu⟩ := representative hp hz ha h₁
  obtain ⟨v,hv,hv',ev⟩ := representative hp hz hb h₂
  obtain ⟨s,hs⟩ := (code_eq_iff (sub_ne_zero.mpr h₁) hu').mp eu.symm
  obtain ⟨t,ht⟩ := (code_eq_iff (sub_ne_zero.mpr h₂) hv').mp ev.symm
  have hd : det u v≠0 := by
    intro he
    have hc := eu.symm.trans (((code_eq_iff_det hu' hv').mpr he).trans ev)
    rw [←code_neg (z-a),←code_neg (z-b),neg_sub,neg_sub] at hc
    exact hg _ hz _ ha _ hb h₁ h₂ hne ((collinear_iff_code h₁ h₂).mpr hc)
  exact det_cancel (α:=r*s) (β:=r*t) hx hu hv hd (by rw [mul_smul,hs])
    (by rw [←hr,←smul_sub,sub_sub_sub_cancel_right,mul_smul,ht])

/-- For a set in general position, direction fields and affine coordinate fields coincide. -/
theorem coordinates (hg : General P) (hn : 2≤P.card) :
    Over K P ↔ ∃ T : PlaneMap, ∀ z∈P.image T, PointOver K z := by
  constructor
  · rintro ⟨F,hF⟩
    obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp hn
    obtain ⟨T,hT⟩ := at_two_points (hg.image_affine F) hF (mem_image_of_mem _ ha)
      (mem_image_of_mem _ hb) (F.injective.ne hne)
    refine ⟨F.trans T,?_⟩
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact hT _ (mem_image_of_mem F hx)
  rintro ⟨T,hT⟩
  have := over_image (of_coordinates hT) T.symm
  rwa [image_affine_symm] at this

theorem integer_frame (hg : General P) (hn : 2≤P.card) :
    Over ⊥ P ↔ ∃ T : PlaneMap, IntegerPoints (P.image T) := by
  constructor
  · intro hp
    obtain ⟨F,hF⟩ := (coordinates hg hn).mp hp
    obtain ⟨T,hT⟩ := clear_points hF
    rw [image_image] at hT
    exact ⟨F.trans T,hT⟩
  rintro ⟨T,hT⟩
  have := over_image hT.over T.symm
  rwa [image_affine_symm] at this

/-- Each classified extremizer has a lattice representative and each lattice
extremizer belongs to one of the listed families. -/
theorem lattice_classes (h : Five) :
    ∃ N, ∀ P : Finset ℂ, N≤P.card →
      ((∃ F : PlaneMap, General (P.image F) ∧ IntegerPoints (P.image F) ∧
        (lines (P.image F)).card=Arithmetic.minimum P.card) ↔ Winner ⊥ P) := by
  obtain ⟨N,hN⟩ := winners h
  refine ⟨max N 2,?_⟩
  intro P hn
  rw [←hN ⊥ P rat_bound (by omega)]
  constructor
  · rintro ⟨F,hg,hp,he⟩
    have hc := hg.image_affine F.symm
    rw [image_affine_symm] at hc
    exact ⟨hc,(integer_frame hc (by omega)).mpr ⟨F,hp⟩,by rwa [card_lines_affine] at he⟩
  rintro ⟨hg,hp,he⟩
  obtain ⟨F,hF⟩ := (integer_frame hg (by omega)).mp hp
  exact ⟨F,hg.image_affine F,hF,by rwa [card_lines_affine]⟩

end Directions.BandGap.Lift.Drop.Gram.Three
