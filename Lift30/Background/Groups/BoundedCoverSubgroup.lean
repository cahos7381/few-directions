module

public import Lift30.Background.Groups.BoundedCoverThird

/-!
# Counting directions outside a proper subgroup
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure.Cover

open scoped Classical Pointwise
open Energy Incidence CompleteViews.Rates
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}
variable {c d p q : G} {l i j : ℕ}
variable {H X Y U V : Finset G}
theorem loss_mono (ha : B⊆A) : lost B≤lost A := by
  have h : B*B⊆A*A := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
    exact mul_mem_mul (ha hx) (ha hy)
  have hh (z : G) : excess B z≤excess A z := by
    apply Nat.sub_le_sub_right
    apply card_le_card
    intro x hx
    obtain ⟨hb,he⟩ := mate_mem.mp hx
    obtain ⟨hc,ht⟩ := paired_mem.mp hb
    exact mate_mem.mpr ⟨paired_mem.mpr ⟨ha hc,ha ht⟩,he⟩
  have hb := sum_le_sum (s:=B*B) (fun z _ => hh z)
  have hv := hb.trans (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _))
  rw [excess_sum,excess_sum] at hv
  omega

theorem outside (hh : IsFiniteSubgroup H) (ha : B⊆A) (hb : B⊆H) :
    (restricted A).card+B.card.choose 2≤H.card+A.card.choose 2 := by
  have hB : restricted B⊆H := by
    intro z hz
    obtain ⟨x,hx,y,hy,-,rfl⟩ := mem_restricted.mp hz
    exact hh.mul_mem (hb hx) (hb hy)
  have := loss_spec A
  have := loss_spec B
  have := card_le_card hB
  have := loss_mono ha
  omega

theorem Centered.cubic_bound (bnd : Centered A k) (hh : IsFiniteSubgroup H)
    (hh' : cubes A⊆H) (hc : (cubics A).card≤3) :
    (restricted A).card+6≤H.card+3*A.card := by
  have ha : cubes A⊆A := image_subset_iff.mpr fun _ hx => bnd.cube hx
  have ht := outside hh ha hh'
  have hd := bnd.contraction
  have hn := bnd.large
  have he := Nat.choose_le_choose 2 (show A.card-3≤(cubes A).card by omega)
  have h₁ := twice_pairs (A.card-3)
  have h₂ := twice_pairs A.card
  have h₃ : A.card-3+3=A.card := by omega
  have hw := congrArg (·^2) h₃
  nlinarith

end Pressure.Cover

end Directions
