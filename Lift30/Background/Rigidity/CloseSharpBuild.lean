module

public import Lift30.Background.Rigidity.CloseSharpSharp

/-!
# Realizations at the prescribed depth and exact order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v α β δ : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J d : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

variable {U B C : Finset ℂ}
open Turn.Margin

open Turn.Neck Turn.Run


theorem Border.exact_order (e : Border S N) (hs : 5≤S.card) : ExactOrder S N := by
  apply jamison_dense_order hs e.pos (by have := e.size;omega)
  refine ⟨AffineEquiv.refl _ _,?_⟩
  rw [show S.image (AffineEquiv.refl ℝ ℂ)=S from image_id]
  exact e.sub

theorem Pair.realizes (f : Pair S r d δ) (hr : 1<r)
    (hc : choices S d=front r d) :
    Realized (r*d+1) (2*r*d-2) (d+1) (2*r*d) := by
  obtain ⟨F,hx,hv⟩ := (f.sharp hr hc).realize f.border.unit
  have ho := exact_image (f.border.exact_order (by have := f.slack hr;have := f.depth;omega)) F
  exact ⟨_,by rw [card_image_of_injective _ F.injective,f.size_exact],
    ho.fits.ellipse ho.1,hx,by rw [card_lines_affine];have := f.border.count;omega,hv,ho⟩

theorem front_make (hr : 1<r) (hd : 1<d) (ho : Odd d) (hz : IsPrimitiveRoot δ d) :
    Pair (make r d δ (front r d)) r d δ ∧
      choices (make r d δ (front r d)) d=front r d := by
  have hs := front_slice (show 0<r by omega) (show 0<d by omega)
  exact ⟨make_pair hs hd ho hz,make_choices hs hd ho hz⟩

theorem min_exists (hr : 1<r) (hd : 1<d) (ho : Odd d) :
    Realized (r*d+1) (2*r*d-2) (d+1) (2*r*d) := by
  obtain ⟨f,hc⟩ := front_make hr hd ho (base_prim (by omega))
  exact f.realizes hr hc

theorem four_close (hn : 5≤n) (hm : n%3=1) :
    Realized n (2*n-4) 4 (2*n-2) := by
  have h := min_exists (r:=n/3) (d:=3) (by omega) (by decide) (by decide)
  rw [show n/3*3+1=n by omega,show 2*(n/3)*3-2=2*n-4 by omega,
    show 2*(n/3)*3=2*n-2 by omega] at h
  exact h

end Turn.Rim

end Directions
