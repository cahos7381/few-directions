module

public import Directions.NearMinimum.LowRowsArc

/-!
# A unit-valued chord parametrization for every real conic in the problem
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews.Floor

open scoped Classical Pointwise ComplexConjugate
open Views Views.Spread Observers LinearBound Corners Board
variable {P : Finset ℂ} {J : Finset ℕ} {T : ℕ → Tri} {n m k t d j l r s : ℕ}
    {X Y A V W R U B Q : Finset ℂˣ} {x y z a b c u v w : ℂˣ}

variable {G : Type*} [CommGroup G]

def Wrap (G : Type*) [CommGroup G] :=
  ∀ S : Finset G, ∃ f : G → ℂ, (∀ x, ‖f x‖=1) ∧
    (∀ x y, f (x*y)=f x * f y) ∧ Set.InjOn f S

theorem wrap_add : Wrap (Multiplicative ℝ) := by
  intro S
  obtain ⟨b,hb⟩ := narrow_turn S (fun x => x.toAdd)
  refine ⟨fun x => Approximation.turn (x.toAdd/b),fun _ => unit_turn _,?_,?_⟩
  · intro x y
    change Approximation.turn ((x.toAdd+y.toAdd)/b) = _
    rw [add_div,Approximation.turn_add]
  exact fun _ h _ h' he => Multiplicative.toAdd.injective (hb _ h _ h' he)

theorem wrap_real : Wrap ℝˣ := by
  intro S
  obtain ⟨b,hb⟩ := narrow_turn S (fun x => 2*Real.log (x:ℝ))
  refine ⟨twist b,twist_unit _,twist_mul _,?_⟩
  intro x hx y hy he
  have ht := hb x hx y hy (by rw [←twist_sq,←twist_sq,he])
  have hl : Real.log (x:ℝ)=Real.log (y:ℝ) := by linarith
  have ha : |(x:ℝ)|=|(y:ℝ)| := by
    apply Real.log_injOn_pos (abs_pos.mpr x.ne_zero) (abs_pos.mpr y.ne_zero)
    rwa [Real.log_abs,Real.log_abs]
  unfold twist at he
  rw [hl] at he
  have hs := mul_right_cancel₀ (unit_ne (unit_turn _)) he
  unfold signed at hs
  rw [ha,ofReal_inj,div_left_inj₀ (abs_ne_zero.mpr y.ne_zero)] at hs
  exact Units.ext hs

theorem transfer (c : Duo.Parameters P G) (h : Wrap G) :
    ∃ C : Duo.Parameters P ℂˣ, ∀ x∈P, ‖(C.point x:ℂ)‖=1 := by
  let S := points c ∪ (points c * points c)
  obtain ⟨f,hu,hm,hi⟩ := h S
  let F (x : G) := Units.mk0 (f x) (unit_ne (hu x))
  have hi' : Set.InjOn F S := fun _ ha _ hb he => hi ha hb (congrArg Units.val he)
  have hp (x y : G) : F (x*y)=F x * F y := Units.ext (hm x y)
  have hx (x) (h : x∈P) := (point_mem c (c.point x)).mpr ⟨x,h,rfl⟩
  let C : Duo.Parameters P ℂˣ := {
    point := F ∘ c.point
    inj := fun x ha y hb he => c.inj ha hb (hi' (mem_union_left _ (hx _ ha))
      (mem_union_left _ (hx _ hb)) he)
    dir := F ∘ c.dir
    rev := c.rev ∘ (Function.invFunOn F ↑S)
    prod := by
      intro x ha y hb he
      simp only [Function.comp_apply,c.prod x ha y hb he,hp]
    back := by
      intro x ha y hb he
      simp only [Function.comp_apply,←hp]
      rw [hi'.leftInvOn_invFunOn (show c.point x*c.point y ∈ S from
        mem_union_right _ (mul_mem_mul (hx _ ha) (hx _ hb))),c.back x ha y hb he] }
  exact ⟨C,fun _ _ => hu _⟩

theorem unit_frame {f : ℂ → Prop} (hf : Standard f) (hp : ∀ x∈P, f x) :
    ∃ C : Duo.Parameters P ℂˣ, ∀ x∈P, ‖(C.point x:ℂ)‖=1 := by
  rcases hf with rfl|rfl|rfl
  · refine ⟨Duo.circle hp,?_⟩
    intro x hx
    change ‖(Duo.lift x:ℂˣ).val‖=1
    rw [Duo.lift_val (unit_ne (hp _ hx))]
    exact hp _ hx
  · exact transfer (Duo.para hp) wrap_add
  exact transfer (Duo.hyper hp) wrap_real

end CompleteViews.Floor

end Directions
