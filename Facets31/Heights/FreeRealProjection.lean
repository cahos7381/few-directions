/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Heights.FreeRealRank

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Levels.Free

open Label

namespace Parameters

variable {d r : ℕ} (P : Parameters d r)

/-! A common linear projection takes the row coordinates to a
parabola while leaving the heights fixed. No triple is collinear. -/

theorem collapse : ∃ f : ℂ →+ ℂ,
    (∀ {a : ℂ}, a∈field P.q → ∀ x, f (a*x)=a*f x) ∧
    (∀ j, f (P.v j)=1) := by
  obtain ⟨g,hg⟩ := LinearMap.exists_extend P.linear.repr
  let f : ℂ →+ ℂ := {
    toFun := fun x => ∑ j, (g x j:ℂ)
    map_zero' := by simp
    map_add' := by intros;simp [sum_add_distrib]
  }
  refine ⟨f,?_,?_⟩
  · intro a ha x
    let z : field P.q := ⟨a,ha⟩
    have h : g (a*x)=z • g x := g.map_smul z x
    change (∑ j, (g (a*x) j:ℂ))=a*∑ j, (g x j:ℂ)
    rw [h,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [smul_apply,smul_eq_mul,IntermediateField.coe_mul]
  intro j
  let y : Submodule.span (field P.q) (Set.range P.v) :=
    ⟨P.v j,Submodule.subset_span (Set.mem_range_self j)⟩
  have h : g (P.v j)=Finsupp.single j 1 :=
    (LinearMap.congr_fun hg y).trans (P.linear.repr_eq_single j y rfl)
  change (∑ i, (g (P.v j) i:ℂ))=1
  simp [h,Finsupp.single_apply,apply_ite]

theorem projection : ∃ f : ℂ →+ ℂ,
    (∀ {a : ℂ}, a∈field P.q → ∀ x, f (a*x)=a*f x) ∧
    (∀ p∈P.scene, p.2∈field P.q ∧ f p.1=P.quad p.2) := by
  obtain ⟨f,hm,hv⟩ := P.collapse
  refine ⟨f,hm,?_⟩
  intro p hp
  rcases P.mem_scene.mp hp with rfl|⟨i,rfl⟩
  · exact ⟨one_mem _,by simp [origin,quad]⟩
  exact ⟨P.height_mem i,by rw [point];dsimp only;rw [hm (P.quad_mem i),hv,mul_one]⟩

theorem general_position {x y z : Point} (hx : x∈P.scene) (hy : y∈P.scene) (hz : z∈P.scene)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) : determinant x y z≠0 := by
  obtain ⟨f,hm,h⟩ := P.projection
  obtain ⟨hx₀,hx₁⟩ := h x hx
  obtain ⟨hy₀,hy₁⟩ := h y hy
  obtain ⟨hz₀,hz₁⟩ := h z hz
  have he : f (determinant x y z)=(y.2-x.2)*(z.2-x.2)*(y.2-z.2) := by
    rw [determinant,mul_comm (y.1-x.1),map_sub,hm (sub_mem hz₀ hx₀),hm (sub_mem hy₀ hx₀),
      map_sub,map_sub,hx₁,hy₁,hz₁,quad,quad,quad]
    ring
  have hu := mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr (P.height_distinct hx hy hxy).symm)
      (sub_ne_zero.mpr (P.height_distinct hx hz hxz).symm))
    (sub_ne_zero.mpr (P.height_distinct hy hz hyz))
  intro hd
  exact hu (he.symm.trans (by rw [hd,map_zero]))

theorem nonflat (hr : 0<r) : ¬Fibres.Flat P.scene := by
  obtain ⟨i,hi,_⟩ := P.covers ⟨0,hr⟩
  exact fun h => P.general_position P.origin_mem (P.point_mem P.base) (P.point_mem i)
    (P.point_ne _).symm (P.point_ne _).symm (P.point_inj.ne hi.symm)
    (h _ P.origin_mem _ (P.point_mem _) _ (P.point_mem _))

end Parameters

end Directions.Critical.ComplexGap.Levels.Free
