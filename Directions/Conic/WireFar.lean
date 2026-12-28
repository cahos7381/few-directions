module

public import Directions.Conic.WireRegions

/-!
# Adjoining antipodal pairs with slopes beyond a prescribed cutoff
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

variable {R T L H W D B₁ : ℕ} {I : Finset ℕ} {a₀ a₁ : ℕ × ℂ}
namespace Local

open LinearBound
variable {h : ℕ} {F : PlaneMap}

def Beyond (Z : Finset ℂ) (a : ℝ) (z : ℂ) :=
  1<z.im ∧ ∀ x∈Z, x.re<z.re ∧ a*(z.re-x.re)<z.im-x.im

theorem beyond_open (Z : Finset ℂ) (a : ℝ) : IsOpen {z | Beyond Z a z} := by
  rw [show {z | Beyond Z a z} = {z : ℂ | 1<z.im} ∩
    ⋂ x∈Z, {z : ℂ | x.re<z.re} ∩ {z | a*(z.re-x.re)<z.im-x.im} by
      ext z; simp [Beyond]]
  refine (isOpen_lt continuous_const continuous_im).inter (isOpen_biInter_finset fun x _ => ?_)
  exact (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt (continuous_const.mul (continuous_re.sub continuous_const))
      (continuous_im.sub continuous_const))

theorem beyond_fresh (P : Finset ℂ) (a : ℝ) :
    ∃ z : ℂ, Beyond (insert 0 P) a z ∧ Fresh (insert 0 P) z := by
  let Z := insert 0 P
  obtain ⟨u,hu⟩ := (Z.image Complex.re).exists_le
  let f (x : ℂ) := x.im + a*(u+1-x.re)
  obtain ⟨v,hv⟩ := (Z.image f).exists_le
  apply fresh_open _ (beyond_open Z a)
  refine ⟨⟨u+1,max v 1+1⟩,?_,fun x hx => ?_⟩
  · exact lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have h₁ := hu _ (mem_image_of_mem Complex.re hx)
  have h₂ := (hv _ (mem_image_of_mem f hx)).trans (le_max_left v 1)
  unfold f at h₂
  change x.re<u+1 ∧ a*(u+1-x.re)<max v 1+1-x.im
  constructor <;> linarith

theorem Beyond.slope {a : ℝ} (hp : Beyond (insert 0 P) a p) (hx : x∈insert 0 P) :
    a<chart (fan p x) := by
  obtain ⟨hl,hh⟩ := hp.2 _ hx
  rw [fan,code_sub_swap,chart_slope (show (p-x).re≠0 from sub_ne_zero.mpr hl.ne'),
    sub_im,sub_re,lt_div_iff₀ (sub_pos.mpr hl)]
  exact hh

end Local

end Wiring

end Directions
