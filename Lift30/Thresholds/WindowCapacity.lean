/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.WindowStride

/-!
# The cardinality of the lifted stack and its geometry
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


open Turn.Petals

namespace Stride
variable (o : Stride P g w)
include o

theorem on_layer (hk : φ g=k*φ w) (hx : x∈stack 1 w (kernel P g).card k) :
    ‖x‖=1 ∧ 0≤φ x ∧ φ x<φ g ∧ proj g x∈band P g := by
  obtain ⟨i,hi,hl⟩ := mem_stack.mp hx
  have he := (o.frame hk).coord_phase hl
  rw [phase_one,zero_add] at he
  have hu : ‖w^i‖=1 := by rw [norm_pow,o.unit_w,one_pow]
  rw [one_mul] at hl
  refine ⟨layer_unit o.kernel_pos hu hl,?_,?_,?_⟩
  · rw [he];exact mul_nonneg (by positivity) o.positive.le
  · rw [he,hk];exact mul_lt_mul_of_pos_right (by exact_mod_cast hi) o.positive
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hl
  rw [proj_mul (unit_ne hu) (unit_ne (roots_unit o.kernel_pos hz))]
  exact o.short.mul (o.pow i) (o.root hz).2.2

theorem capacity (hk : φ g=k*φ w) :
    k*(kernel P g).card + P.card ≤ (products P).card+2 := by
  let X := stack 1 w (kernel P g).card k
  have ht : X.card=k*(kernel P g).card := by
    unfold X
    rw [stack,card_image_of_injective _ (mul_right_injective₀ one_ne_zero),
      layers_size o.kernel_pos (unit_ne o.unit_w)
        ((o.frame hk).infinite.distinct o.kernel_pos k) le_rfl]
  have hi : X.card ≤ (band P g).card := by
    apply card_le_card_of_injOn (proj g) (fun _ hx => (o.on_layer hk hx).2.2.2)
    intro x hx y hy he
    obtain ⟨hu,h₁,h₂,_⟩ := o.on_layer hk hx
    obtain ⟨hv,h₃,h₄,_⟩ := o.on_layer hk hy
    exact narrow o.step hu hv (by linarith) (by linarith) he
  rw [←ht]
  exact (Nat.add_le_add_right hi _).trans (o.band_le o.short)

end Stride

/-- A stack containing P, meeting both end layers. Every step and every
root of the layer order is a ratio of products of original points. -/
structure Packed (P : Finset ℂ) (a w : ℂ) (h k : ℕ) : Prop where
  frame : Corona.Frame a w h (k+1)
  sub : P ⊆ stack a w h (k+1)
  first : a ∈ P
  last : ∃ x∈P, x∈Directions.layer h (a*w^k)
  stride : w ∈ pool P
  roots : Directions.roots h ⊆ pool P
  size : k*h+P.card ≤ (products P).card+2

theorem Short.packed (o : Short P g) : ∃ w h k, Packed P 1 w h k := by
  obtain ⟨w,hw⟩ := o.stride
  obtain ⟨k,hk,ht⟩ := hw.locate o.last
  exact ⟨w,_,k,hw.frame hk,hw.layers hk,o.first,⟨_,o.last,by rwa [one_mul]⟩,
    hw.member,fun _ hx => (o.root hx).1,hw.capacity hk⟩

namespace Packed
variable (o : Packed P a w h k)
include o

theorem unit : UnitSet P := fun _ hx => o.frame.unit _ (o.sub hx)

theorem compatible (hp : Over K P) (hn : 5≤P.card) : Compatible K h w := by
  obtain ⟨u,hs⟩ := (real_parts o.unit hp hn).system o.unit (by omega)
  exact ⟨u,hs.nonzero,hs.square,pool_axes hs o.stride,fun _ hx => pool_axes hs (o.roots hx)⟩

theorem omissions :
    (stack a w h (k+1) \ P).card + 2*P.card ≤ (codes P).card + h + 2 := by
  have := o.size
  rw [prod_card] at this
  have hi := card_sdiff_add_card_eq_card o.sub
  rw [o.frame.stack_card,add_mul,one_mul] at hi
  omega

end Packed

end Directions.BandGap.Lift.Drop.Gram.Window
