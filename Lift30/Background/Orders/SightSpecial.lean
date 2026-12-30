module

public import Lift30.Background.Orders.SightCircle

/-!
# At most one center and a bounded number of on-circle neighbors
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

theorem special_size (hg : General P) (hh : 0<h) (hz : z∈P)
    (ha : a∈neighbors P h z) (hb : b∈neighbors P h z) (hd : a≠b) (ht : thin P h k) :
    ((neighbors P h z).filter (fun c => special a b c z)).card ≤ 1+k := by
  obtain ⟨hm,hu⟩ := circle hg hh hz ha hb hd rfl
  have hs := circle_size hh ht hm hu
  have hc : ((neighbors P h z).filter
      (fun c => locate a b (rat a b z) c=0)).card ≤ 1 := by
    exact card_le_one.mpr (fun _ hx _ hy => locate_inj hm
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
  rw [show ((neighbors P h z).filter (fun c => special a b c z)) =
    ((neighbors P h z).filter (fun c => locate a b (rat a b z) c=0)) ∪
    ((neighbors P h z).filter (fun c => ‖locate a b (rat a b z) c‖=1)) by
      ext c
      rw [mem_filter,mem_union,mem_filter,mem_filter,special,and_or_left]]
  exact (card_union_le ..).trans (Nat.add_le_add hc hs)

theorem affine_thin (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card) (hf : ¬fits P)
    (hh : 0<h) : thin P h (Nat.sqrt (54*(lines P).card)) := by
  intro A ha a b h₁ h₂
  let F := (multiplyBy a h₁).trans (AffineEquiv.constVAdd ℝ ℂ b)
  have he : A.image F ⊆ roots h := image_subset_iff.mpr h₂
  have hc := (Ray.affine_bounds hg hn hm hf ha hh he).1
  exact Nat.le_sqrt.mpr (by rw [←sq]; omega)

end Sight

end Directions
