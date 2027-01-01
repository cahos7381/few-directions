/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Labels.LabelSum
public import Facets31.Simplex.SimplexWeight

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label

open Fibres Real
variable {A B : Finset ℂ} {H J : AddSubgroup ℂ} {x y t a b : ℂ} {e m n d r : ℕ}
variable {q : Fin d → ℂ} {v : Fin r → ℂ}
variable {C M k : ℕ}
variable (h : Frame q v A C e)
variable {U : Finset (Grid d)} {α β ρ level : ℝ}
variable {Y c : ℝ}

theorem unit_independent (d : ℕ) : LinearIndependent ℤ (unit (d:=d)) := by
  simpa only [show unit (d:=d) = ⇑(Pi.basisFun ℤ (Fin d)) from by
    funext i;rw [Pi.basisFun_apply];rfl] using (Pi.basisFun ℤ (Fin d)).linearIndependent

theorem Frame.transfer (U : Finset (Grid d)) (m : ℕ) (level : ℝ)
    (S : Finset (Grid d)) (n : Grid d) (i : Option (Fin d)) :
    weight (h.inputs U m level) (tag q v A U m level) S n ≤
    weight (fun _ => h.target) (tag q v h.target U m level) S (n+shift i) := by
  apply weight_translate (h.move_inj i)
  intro x hx
  obtain ⟨hx,hg⟩ := mem_filter.mp hx
  exact ⟨h.move_into i (mem_image_of_mem _ hx),hg i⟩

theorem Frame.boundary (hd : 0<d) (N m : ℕ) (level : ℝ)
    (hy : 0<Y) (hc : 0≤c) (hcd : c^d * (d.factorial:ℝ) ≤ (d:ℝ)^d) :
    let U := box d N
    let D := h.inputs U m level
    let F := tag q v A U m level
    c*(((d:ℝ)+1)*(∑ n∈U, (((D n).filter fun x => n∈F n x).card:ℝ)) -
      (∑ n∈U, ∑ x∈D n, ((F n x).card:ℝ))/Y^d) ≤
    Y*d*(((box d (N+1)).card:ℝ)*h.target.card - ∑ n∈U, ((D n).card:ℝ)) := by
  intro U D F
  rw [←nsmul_eq_mul,←sum_const]
  refine collect (G:=tag q v h.target U m level) (E:=fun _ => h.target)
    (fun _ _ _ _ => tag_sub ..) (fun _ _ _ _ => tag_sub ..) ?_
  intro S
  apply Simplex.weighted_int hd (unit_independent d) _ _ _ _ hy hc hcd
  · intro n _
    unfold weight
    positivity
  · intro n _
    unfold weight
    positivity
  · intro n hn
    have hh := shifted hn none
    have he := h.transfer U m level S n none
    simpa only [shift,add_zero] using And.intro hh he
  intro n hn i
  exact ⟨shifted hn (some i),h.transfer U m level S n (some i)⟩


end Label

end ComplexGap

end Directions.Critical
