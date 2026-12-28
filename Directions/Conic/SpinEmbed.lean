module

public import Directions.Conic.SpinOrient

/-!
# Restricting to a rotated subset preserves the first slopes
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

theorem change_affine (P : Finset ℂ) (L : PlaneMap) : (P.image L.symm).image L=P := by
  simp [image_image,Function.comp_def]

def loose (S : Finset ℂ) (z : ℂ) := S.filter fun x => ¬∃ y∈S, x≠y ∧ x*y=z

namespace Align
variable (f : Align h Q F a b r w L) (he : P.image L⊆roots h)
include f he

theorem regular : Regular P := by
  have hs : OnEllipse P := ⟨L,fun _ hx => roots_unit f.pos (he (mem_image_of_mem _ hx))⟩
  apply Regular.mk hs.general
  apply f.sep.mono
  apply coe_subset.mpr
  intro x hx
  exact mem_image.mpr ⟨_,f.root (he (mem_image_of_mem _ hx)),F.symm_apply_apply x⟩

theorem label_eq (hx : x∈P) (hy : y∈P) (hn : x≠y) :
    w^2*(label F (slope x y) : ℂ)=L x*L y := by
  have hh : 0<2*h := by have := f.pos;omega
  rw [product_label (f.regular he) hx hy hn
    (roots_unit hh (f.root (he (mem_image_of_mem _ hx))))
    (roots_unit hh (f.root (he (mem_image_of_mem _ hy)))),f.map,f.map,pow_two,mul_mul_mul_comm]

theorem slopes : slopeSet P⊆slopeSet Q := by
  intro c hc
  obtain ⟨x,hx,y,hy,hn,rfl⟩ := from_slope hc
  have hl := mul_mem_roots f.pos (he (mem_image_of_mem _ hx)) (he (mem_image_of_mem _ hy))
  rw [←f.label_eq he hx hy hn] at hl
  have hv := mul_mem_roots f.pos (inv_mem_roots f.pos f.power) hl
  rw [inv_mul_cancel_left₀ (unit_ne (roots_unit f.pos f.power))] at hv
  obtain ⟨c,hc,heq⟩ := f.realize hv
  exact (label_inj F (Units.ext heq)) ▸ hc

theorem row : (Wiring.holes P (rank (slopeSet P) c)).card ≤
    (loose (P.image L) (w^2*(label F c : ℂ))).card := by
  apply card_le_card_of_injOn L _ L.injective.injOn
  intro x hx
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem_image_of_mem _ hx,?_⟩
  rintro ⟨v,hv,hne,hv'⟩
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  have hxy := ne_of_apply_ne L hne
  have hc := (f.label_eq he hx hy hxy).trans hv'
  have hs := label_inj F (Units.ext (mul_left_cancel₀ (unit_ne (roots_unit f.pos f.power)) hc))
  exact hn ⟨y,hx,hy,hxy,by rw [tick,hs]⟩

end Align

end Turn

end Directions
