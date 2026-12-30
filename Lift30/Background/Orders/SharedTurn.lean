module

public import Lift30.Background.Orders.SharedPhase
public import Lift30.Background.Structure.StableUpper

/-!
# Normalization of the two dense subsets of polygons
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open LinearBound Third Trim

variable {P Q A B I U : Finset ℂ} {p q x u v : ℂ} {n D h : ℕ}

local notation "C₀" => (fun z : ℂ => ‖z‖ = 1)

theorem Near.turn (a : Near P Q A B n D C₀) (hu : ‖u‖ = 1) :
    let F := multiplyBy u (unit_ne hu)
    Near (P.image F) (Q.image F) (A.image F) (B.image F) n D C₀ := by
  intro F
  refine ⟨a.two,a.big,by rw [card_image_of_injective _ F.injective,a.size],
    by rw [card_image_of_injective _ F.injective,a.size'],by rw [affine_cross];exact a.limit,
    ?_,?_,?_,?_⟩
  · rw [←image_union,←image_union]
    exact a.main.turn hu
  · rw [←image_union,←image_union,card_image_of_injective _ F.injective,
      card_image_of_injective _ F.injective]
    exact a.near
  · rw [←image_union,←image_inter _ _ F.injective,←a.trace]
  rw [←image_union,←image_inter _ _ F.injective,←a.trace']

theorem Near.rotate (a : Near P Q A B n D C₀) :
    ∃ (F : PlaneMap) (A' B' : Finset ℂ) (h : ℕ) (v : ℂ),
      Near (P.image F) (Q.image F) A' B' n D C₀ ∧ Layers A' B' h 1 v := by
  obtain ⟨h,u,v,l⟩ := a.fan_shape
  have hu : ‖u⁻¹‖ = 1 := by rw [norm_inv,l.unit,inv_one]
  let F := multiplyBy u⁻¹ (unit_ne hu)
  have hv : ‖u⁻¹*v‖ = 1 := by rw [norm_mul,hu,l.unit',one_mul]
  refine ⟨F,_,_,h,u⁻¹*v,a.turn hu,l.pos,norm_one,hv,?_,?_,?_,?_⟩
  · apply image_subset_iff.mpr
    intro x hx
    rw [mem_layer l.pos one_ne_zero,multiplyBy_apply,mul_pow,l.pow hx,←mul_pow,
      inv_mul_cancel₀ (unit_ne l.unit)]
  · apply image_subset_iff.mpr
    intro x hx
    rw [mem_layer l.pos (unit_ne hv),multiplyBy_apply,mul_pow,l.swap.pow hx,mul_pow]
  · rw [card_image_of_injective _ F.injective];exact l.dense
  rw [card_image_of_injective _ F.injective]
  exact l.dense'

theorem normalize {V : Finset ℂ} (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n)
    (hp : P.card = n) (hq : Q.card = n) (hm : (crossCodes P Q).card ≤ D*n)
    (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x)
    (hl : 7*10^29*((D+1)/2)^9*n^5 ≤ V.card^7)
    (he : ∀ T ⊆ P ∪ Q, OnConic T → T.card+2*(D-1) ≤ (P ∪ Q).card) :
    ∃ (F : PlaneMap) (A B : Finset ℂ) (h : ℕ) (v : ℂ),
      Near (P.image F) (Q.image F) A B n D C₀ ∧ Layers A B h 1 v := by
  obtain ⟨F,A,B,a⟩ := find_near hd hn hp hq hm hs hv hl he
  obtain ⟨G,A',B',h,v,a',l⟩ := a.rotate
  rw [image_image,image_image] at a'
  exact ⟨F.trans G,A',B',h,v,a',l⟩

theorem Layers.roots (l : Layers A B h 1 v) : A ⊆ Directions.roots h := by
  intro x hx
  rw [mem_roots l.pos,l.pow hx,one_pow]

theorem Layers.align (l : Layers A B h 1 v) (he : (1:ℂ)^h = (-v)^h) :
    Layers A B h 1 (-1) := by
  refine ⟨l.pos,l.unit,by simp,l.left,?_,l.dense,l.dense'⟩
  intro x hx
  rw [mem_layer l.pos (by norm_num),l.swap.pow hx,opposite_flip he]

theorem Layers.negative (l : Layers A B h 1 (-1)) : negs B ⊆ Directions.roots h := by
  intro x hx
  have := neg_eq (l.swap.pow (mem_negs.mp hx))
  rwa [neg_neg,neg_neg,one_pow,←mem_roots l.pos] at this

theorem Layers.palette (l : Layers A B h 1 (-1)) : crossCodes A B = Directions.roots h := by
  rw [l.angles,one_mul,neg_neg]
  ext x
  rw [mem_layer l.pos one_ne_zero,one_pow,mem_roots l.pos]

end Duo

end Directions
