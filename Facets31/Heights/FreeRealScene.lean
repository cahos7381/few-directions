/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Heights.FreeRealParameters

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Levels.Free

open Label

namespace Parameters

variable {d r : ℕ} (P : Parameters d r)

/-! Viewed through one linear functional, the horizontal coordinates
will interpolate a quadratic at the prescribed distinct heights. -/

def quad (t : ℂ) := (t-1)*(t-P.height P.base)

def point (i : Fin d) : Point := (P.quad (P.height i)*P.v (P.pick i),P.height i)

def origin : Point := (0,1)

def scene := insert origin (univ.image P.point)

theorem quad_mem (i : Fin d) : P.quad (P.height i)∈field P.q :=
  mul_mem (sub_mem (P.height_mem i) (one_mem _)) (sub_mem (P.height_mem i) (P.height_mem _))

theorem quad_ne {i : Fin d} (hi : i≠P.base) : P.quad (P.height i)≠0 :=
  mul_ne_zero (sub_ne_zero.mpr (P.height_ne _)) (sub_ne_zero.mpr (P.height_inj.ne hi))

theorem point_base : (P.point P.base).1=0 := by simp [point,quad]

theorem point_height (i : Fin d) : (P.point i).2=P.height i := rfl

theorem point_inj : Function.Injective P.point :=
  fun _ _ h => P.height_inj (congrArg Prod.snd h)

theorem point_ne (i : Fin d) : P.point i≠origin :=
  fun h => P.height_ne i (congrArg Prod.snd h)

theorem origin_mem : origin∈P.scene := mem_insert_self ..

theorem point_mem (i : Fin d) : P.point i∈P.scene :=
  mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))

theorem mem_scene {x : Point} : x∈P.scene ↔ x=origin ∨ ∃ i, P.point i=x := by
  simp [scene]

theorem card : P.scene.card=d+1 := by
  have hn : origin∉univ.image P.point := by
    intro h
    obtain ⟨i,_,he⟩ := mem_image.mp h
    exact P.point_ne i he
  rw [scene,card_insert_of_notMem hn,card_image_of_injective _ P.point_inj,card_univ,
    Fintype.card_fin]

theorem real : RealModel.RealTemplate P.scene := by
  intro x hx
  rcases P.mem_scene.mp hx with rfl|⟨i,rfl⟩
  · simp [origin]
  simp [point,quad,Complex.mul_im,P.height_real,P.real_v]

theorem pos : ∀ x∈P.scene, 0<x.2.re := by
  intro x hx
  rcases P.mem_scene.mp hx with rfl|⟨i,rfl⟩
  · simp [origin]
  exact P.height_pos i

theorem height_distinct {x y : Point} (hx : x∈P.scene) (hy : y∈P.scene)
    (hne : x≠y) : x.2≠y.2 := by
  rcases P.mem_scene.mp hx with rfl|⟨i,rfl⟩ <;>
    rcases P.mem_scene.mp hy with rfl|⟨j,rfl⟩
  · exact (hne rfl).elim
  · exact (P.height_ne j).symm
  · exact P.height_ne i
  exact P.height_inj.ne (fun h => hne (congrArg _ h))

theorem ratio (i : Fin d) : origin.2/(P.point i).2=P.q i := by
  simp [origin,point,height]

theorem full : Full P.scene origin (P.point P.base) P.q := by
  refine ⟨⟨⟨?_,P.origin_mem,P.point_mem _,(P.height_ne _).symm⟩,P.positive,P.independent,
    fun i => ⟨_,P.point_mem i,P.ratio i⟩⟩,?_⟩
  · intro x hx
    rcases P.mem_scene.mp hx with rfl|⟨i,rfl⟩
    · exact one_ne_zero
    exact P.height_nz i
  intro x hx
  rcases P.mem_scene.mp hx with rfl|⟨i,rfl⟩
  · exact Or.inl (div_self one_ne_zero)
  exact Or.inr ⟨i,P.ratio _⟩

end Parameters

end Directions.Critical.ComplexGap.Levels.Free
