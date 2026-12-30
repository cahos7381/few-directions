module

public import Lift30.Background.Orders.SightRare

/-!
# Rationally spaced neighbors on the circle through a target
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sight

open scoped Classical Pointwise
open Jet
variable {P A B S T U V W : Finset ℂ} {x y z a b c d e p q u v w : ℂ}
  {h m n k j l r s t L K : ℕ} {F : PlaneMap}

/-- A cap on subsets of a translated, rotated and dilated regular polygon. -/
def thin (P : Finset ℂ) (h k : ℕ) :=
  ∀ (T : Finset ℂ), T⊆P → ∀ (u v : ℂ), u≠0 → (∀ x∈T, v+u*x∈roots h) → T.card ≤ k

theorem circle (hg : General P) (hh : 0<h) (hz : z∈P)
    (ha : a∈neighbors P h z) (hb : b∈neighbors P h z) (hd : a≠b)
    (hr : rat a b z = u) :
    magnify a b u ≠ 0 ∧ ‖locate a b u z‖=1 := by
  rw [←hr]
  exact ⟨magnify_ne hd (rat_ne hg hh ha hb hz hd),by
    rw [locate_eq hd (unit_ne (roots_unit hh (member.mp (back hz hb)).2)) rfl]
    exact roots_unit hh (member.mp (back hz ha)).2⟩

theorem locate_inj (hm : magnify a b u ≠ 0) :
    Function.Injective (locate a b u) :=
  fun _ _ h => mul_left_cancel₀ hm (add_left_cancel h)

theorem normalized (hm : magnify a b u ≠ 0) (hz : ‖locate a b u z‖=1)
    (hc : ‖locate a b u c‖=1) (hcz : c≠z) :
    (-locate a b u z / Directions.code (magnify a b u)) * locate a b u c = fan z c := by
  have he := locate_fan a b u z c
  rw [fan,code_chord hc hz ((locate_inj hm).ne hcz)] at he
  have hd := unit_ne (unit_code hm)
  field_simp
  linear_combination he

theorem circle_size (hh : 0<h) (ht : thin P h k)
    (hm : magnify a b u ≠ 0) (hz : ‖locate a b u z‖=1) :
    ((neighbors P h z).filter (fun c => ‖locate a b u c‖=1)).card ≤ k := by
  let w := -locate a b u z / Directions.code (magnify a b u)
  have hw : w≠0 := div_ne_zero (neg_ne_zero.mpr (unit_ne hz)) (unit_ne (unit_code hm))
  refine ht _ (fun _ hc => (member.mp (mem_filter.mp hc).1).1)
    (w*magnify a b u) (w*((u*b-a)/(conj b-conj a))) (mul_ne_zero hw hm) ?_
  intro c hc
  obtain ⟨hc,h⟩ := mem_filter.mp hc
  rw [mul_assoc,←mul_add,show w*((u*b-a)/(conj b-conj a) + magnify a b u*c) = fan z c from
    normalized hm hz h (other hh hc)]
  exact (member.mp hc).2

end Sight

end Directions
