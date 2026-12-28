module

public import Directions.NearMinimum.LinearUnion
public import Directions.NearMinimum.ViewTwo
public import Directions.Occupancy.LookFraction

/-!
# Extracting a conic with at most 2(D−1) exceptions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace LinearBound

variable {P A V : Finset ℂ} {D : ℕ}

def Standard (f : ℂ → Prop) : Prop :=
  f = (fun z => ‖z‖ = 1) ∨ f = Par ∨ f = Hyp

theorem Standard.conic {f : ℂ → Prop} (hf : Standard f) (ha : ∀ x ∈ A, f x) :
    OnConic A := by
  rcases hf with rfl | rfl | rfl
  · exact OnEllipse.onConic ⟨AffineEquiv.refl ℝ ℂ,ha⟩
  · refine ⟨1,0,0,0,-1,0,Or.inl one_ne_zero,?_⟩
    intro x hx
    have he : x.im = x.re^2 := ha _ hx
    linear_combination -he
  refine ⟨0,1,0,0,0,-1,Or.inr (Or.inl one_ne_zero),?_⟩
  intro x hx
  have he : x.re*x.im = 1 := ha _ hx
  linear_combination he

theorem Standard.general {f : ℂ → Prop} (hf : Standard f) (ha : ∀ x ∈ A, f x) :
    General A := by
  rcases hf with rfl | rfl | rfl
  · exact Phase.UnitSet.general ha
  · intro x hx y hy z hz hxy hxz hyz h
    have he := congrArg chart ((collinear_iff_code hxy hxz).mp h)
    rw [(ha _ hy).slope (ha _ hx) hxy.symm,(ha _ hz).slope (ha _ hx) hxz.symm] at he
    exact hyz ((ha _ hy).eq (ha _ hz) (add_right_cancel he))
  intro x hx y hy z hz hxy hxz hyz h
  have he := congrArg (fun d => chart (-d)) ((collinear_iff_code hxy hxz).mp h)
  rw [(ha _ hy).slope (ha _ hx) hxy.symm,(ha _ hz).slope (ha _ hx) hxz.symm] at he
  exact hyz ((ha _ hy).eq (ha _ hz) (mul_right_cancel₀ (ha _ hx).re_ne_zero he))

theorem Standard.intersections {f : ℂ → Prop} (hf : Standard f)
    (h : Size D A.card (codes A).card)
    (ha : ∀ x ∈ A, f x) (ho : ∀ p ∈ P \ A, ¬f p) :
    Intersections A ((P \ A).erase 0) D := by
  constructor
  · intro p hp
    obtain ⟨hp',hp⟩ := mem_erase.mp hp
    have he := ho p hp
    rcases hf with rfl | rfl | rfl
    · exact old_circle h ha hp' he
    · exact old_parabola h ha he
    exact old_hyperbola h ha he hp'
  intro p hp q hq hne
  obtain ⟨hp',hp⟩ := mem_erase.mp hp
  obtain ⟨hq',hq⟩ := mem_erase.mp hq
  have he := ho p hp
  have he' := ho q hq
  have h₁ : p ≠ q := fun h => hne (by rw [h])
  have h₂ : p ≠ -q := fun h => hne (by rw [h,neg_sq])
  rcases hf with rfl | rfl | rfl
  · exact shared_circle h ha hp' hq' he he' h₁ h₂
  · exact shared_parabola h ha he he' h₁
  exact shared_hyperbola h ha he he' hp' hq' h₁ h₂

theorem standard_form (hg : General A) (ha : 5 ≤ A.card) (he : OnConic A) :
    ∃ (F : PlaneMap) (f : ℂ → Prop), Standard f ∧ ∀ x ∈ A, f (F x) := by
  rcases NormalConic.of_onConic hg ha he with ⟨F,hf⟩|⟨F,hf|hf⟩
  · exact ⟨F,_,Or.inl rfl,hf⟩
  · exact ⟨F,Par,Or.inr (Or.inl rfl),hf⟩
  exact ⟨F,Hyp,Or.inr (Or.inr rfl),hf⟩

theorem standard_core (hg : General A) (hs : A ⊆ P) (he : OnConic A)
    (ha : 5 ≤ A.card) :
    ∃ (F : PlaneMap) (f : ℂ → Prop) (B : Finset ℂ), Standard f ∧
    B ⊆ P.image F ∧ A.image F ⊆ B ∧ (∀ x ∈ B, f x) ∧ ∀ x ∈ P.image F \ B, ¬f x := by
  classical
  obtain ⟨F,f,hf,h⟩ := standard_form hg ha he
  refine ⟨F,f,(P.image F).filter f,hf,filter_subset ..,?_,fun _ hx => (mem_filter.mp hx).2,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_image_of_mem _ (hs hy),h _ hy⟩
  intro x hx he
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  exact hx' (mem_filter.mpr ⟨hx,he⟩)

/-- Once some conic contains two thirds of the points, no convexity input
is needed to bring the number of exceptions down to 2(D−1). -/
theorem improve (hg : General P) (hs : A ⊆ P) (he : OnConic A) (hd : 2 ≤ D)
    (hl : 2*P.card ≤ 3*A.card) (hn : 9000000*D^7 ≤ P.card) (hm : (lines P).card ≤ D*P.card) :
    ∃ B ⊆ P, A ⊆ B ∧ OnConic B ∧ P.card ≤ B.card+2*(D-1) := by
  have h₁ := Nat.one_le_pow 7 D (by omega)
  obtain ⟨F,f,B,hf,hb,ha,hu,ho⟩ := standard_core (hg.mono hs) hs he (by omega)
  have h₂ := card_le_card ha
  rw [card_image_of_injective _ F.injective] at h₂
  have h₃ : 6000000*D^7 ≤ B.card := by omega
  have h₄ : 2*(P.image F).card ≤ 3*B.card := by rw [card_image_of_injective _ F.injective];omega
  have h₅ : (codes (P.image F)).card ≤ D*(P.image F).card := by
    rwa [card_codes_affine,←card_lines,card_image_of_injective _ F.injective]
  have hg' := hg.image_affine F
  have h := size_of_core (hf.general hu) hb hd h₃ h₄ h₅
  have hx := (hf.intersections h hu ho).exceptions hd hg' hb h₃ h₄ h₅
  refine ⟨B.image F.symm,?_,?_,(hf.conic hu).image_affine F.symm,?_⟩
  · have := image_mono F.symm hb
    rwa [image_affine_symm] at this
  · have := image_mono F.symm ha
    rwa [image_affine_symm] at this
  rw [card_image_of_injective _ F.symm.injective,←card_image_of_injective P F.injective]
  exact hx.1

theorem conic (hd : 2 ≤ D) (hg : General P) (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x)
    (hn : 9000000*D^7 ≤ P.card) (hm : (lines P).card ≤ D*P.card)
    (ht : 7*10^29*((D+1)/2)^9*P.card^5 ≤ V.card^7) :
    ∃ A ⊆ P, OnConic A ∧ P.card ≤ A.card+2*(D-1) := by
  have h₀ := Nat.one_le_pow 7 D (by omega)
  have h₁ := hm.trans (Nat.mul_le_mul_right P.card (show D ≤ 2*((D+1)/2) by omega))
  obtain ⟨A,hA,he,hl⟩ := Views.two_thirds_linear (by omega) (by omega) h₁ hs hv ht
  obtain ⟨B,hb,_,hB,h⟩ := improve hg hA he hd hl hn hm
  exact ⟨B,hb,hB,h⟩

end LinearBound

end Directions
