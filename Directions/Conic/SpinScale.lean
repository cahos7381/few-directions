module

public import Directions.Conic.SpinOrder

/-!
# A coordinate system for all subsets of a doubled polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring Wiring.Local Grid Phase
variable {P Q V X S : Finset ℂ} {A : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z g p q w : ℂ} {a b c : ℝ} {i j k n m h r l : ℕ} {F G L : PlaneMap}

theorem enlarged (hh : 0<h) : roots h⊆roots (2*h) := by
  intro z hz
  rw [mem_roots (by omega),mul_comm 2,pow_mul,(mem_roots hh).mp hz,one_pow]

structure Scale (h : ℕ) (Q : Finset ℂ) (F : PlaneMap) (a b : ℝ) : Prop where
  big : 5≤h
  reg : Regular Q
  eq : Q.image F=roots h
  sep : Set.InjOn Complex.re (↑((roots (2*h)).image F.symm) : Set ℂ)
  fst : At Q 0 a
  snd : At Q 1 b

theorem obtain_scale (hh : 5≤h) : ∃ Q F a b, Scale h Q F a b := by
  obtain ⟨L,-,-,-,hi⟩ := shear_zero (roots (2*h))
  let Q := (roots h).image L
  have hp : 0<h := by omega
  have hu : UnitSet (roots h) := fun _ hx => roots_unit hp hx
  have hr : Regular Q :=
    ⟨hu.general.image_affine L,hi.mono (coe_subset.mpr (image_mono _ (enlarged hp)))⟩
  have hc : Q.card=h := by rw [card_image_of_injective _ L.injective,card_roots hp]
  have hl := n_lower hr (by omega)
  obtain ⟨a,ha⟩ := at_exists hr (i:=0) (by omega)
  obtain ⟨b,hb⟩ := at_exists hr (i:=1) (by omega)
  exact ⟨Q,L.symm,a,b,hh,hr,by simp [Q,image_image,Function.comp_def],hi,ha,hb⟩

namespace Scale

variable (f : Scale h Q F a b)
include f

theorem pos : 0<h := by have := f.big;omega

theorem unit (hx : x∈Q) : ‖F x‖=1 :=
  roots_unit f.pos (f.eq.subset (mem_image_of_mem _ hx))

theorem label_root (hc : c∈slopeSet Q) : (label F c : ℂ)∈roots h := by
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := from_slope hc
  rw [product_label f.reg hx hy hne (f.unit hx) (f.unit hy)]
  exact mul_mem_roots f.pos (f.eq.subset (mem_image_of_mem _ hx))
    (f.eq.subset (mem_image_of_mem _ hy))

theorem realize (hx : x∈roots h) : ∃ c∈slopeSet Q, (label F c : ℂ)=x := by
  have hL := OneLayer.of_dense f.pos (Subset.refl (roots h)) (by
    rw [card_roots f.pos];have := f.big;omega)
  have hc : -x∈codes (Q.image F) := by
    rw [f.eq,hL.dirs]
    exact mem_image.mpr ⟨_,hx,neg_one_mul _⟩
  obtain ⟨i,c,ha,he⟩ := represented f.reg hc
  exact ⟨c,(at_iff.mp ha).1,by rw [label_val,he,neg_neg]⟩

end Scale

end Turn

end Directions
