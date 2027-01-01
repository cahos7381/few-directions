/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGLocal

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

/-! Directions in the affine plane over the complex numbers.
A point is a pair (horizontal coordinate, height). The horizontal
direction is none, and the other directions use minus run over rise. -/

abbrev Point := ℂ × ℂ

def slope (p z : Point) : Option ℂ :=
  if p.2=z.2 then none else some ((z.1-p.1)/(p.2-z.2))

def directions (P : Finset Point) := P.offDiag.image fun p => slope p.1 p.2
def baseline (A : Finset ℂ) := A.image (fun x => (x,(0:ℂ)))
def scene (A : Finset ℂ) (T : Finset Point) := baseline A ∪ T
def excess (A : Finset ℂ) (T : Finset Point) := (directions (scene A T)).card-A.card-1

def chart (p z : Point) : Chart := (p.2/z.2,p.1-z.1*(p.2/z.2))

def determinant (p z w : Point) : ℂ :=
  (z.1-p.1)*(w.2-p.2) - (z.2-p.2)*(w.1-p.1)

structure Admissible (T : Finset Point) : Prop where
  external : ∀ z∈T, z.2≠0
  ratio : ∃ p∈T, ∃ z∈T, Infinite (p.2/z.2)
  triangle : ∃ p∈T, ∃ z∈T, ∃ w∈T, determinant p z w ≠ 0

variable {A : Finset ℂ} {T : Finset Point} {p z w : Point}

theorem scene_card (A : Finset ℂ) (he : ∀ z∈T, z.2≠0) :
    (scene A T).card = A.card+T.card := by
  have hd : Disjoint (baseline A) T := by
    apply disjoint_left.mpr
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact fun hx => he _ hx rfl
  rw [scene,card_union_of_disjoint hd,baseline,card_image_of_injective]
  exact fun _ _ h => (Prod.mk.inj h).1

theorem chart_injective (hp : p.2≠0) (he : ∀ z∈T, z.2≠0) :
    Set.InjOn (chart p) (↑T) := by
  intro z hz w hw h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  have hv : z.2=w.2 := by
    rw [div_eq_div_iff (he z hz) (he w hw)] at h₁
    exact (mul_left_cancel₀ hp h₁).symm
  rw [hv,sub_right_inj] at h₂
  exact Prod.ext (mul_right_cancel₀ (div_ne_zero hp (he w hw)) h₂) hv

theorem bracket_formula (p z w : Point) (hz : z.2≠0) (hw : w.2≠0) :
    bracket (chart p z) (chart p w) = -p.2 * determinant p z w / (z.2*w.2) := by
  unfold bracket chart determinant
  dsimp only
  field_simp
  ring

theorem triangle_at (h : Admissible T) (p : Point) :
    ∃ z∈T, ∃ w∈T, determinant p z w ≠ 0 := by
  by_contra! he
  obtain ⟨u,hu,v,hv,w,hw,hn⟩ := h.triangle
  apply hn
  have h₁ := he u hu v hv
  have h₂ := he v hv w hw
  have h₃ := he w hw u hu
  unfold determinant at *
  linear_combination h₁ + h₂ + h₃

theorem chart_active (h : Admissible T) :
    ∃ p∈T, Active (T.image (chart p)) := by
  obtain ⟨p,hp,z,hz,hi⟩ := h.ratio
  have hn := h.external p hp
  obtain ⟨u,hu,v,hv,hd⟩ := triangle_at h p
  refine ⟨p,hp,⟨?_,?_,⟨_,mem_image_of_mem _ hz,hi⟩,
    ⟨_,mem_image_of_mem _ hu,_,mem_image_of_mem _ hv,?_⟩⟩⟩
  · intro t ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    exact div_ne_zero hn (h.external w hw)
  · exact mem_image.mpr ⟨p,hp,by simp [chart,hn]⟩
  · rw [bracket_formula _ _ _ (h.external u hu) (h.external v hv)]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hn) hd)
      (mul_ne_zero (h.external u hu) (h.external v hv))

end ComplexGap

end Directions.Critical
