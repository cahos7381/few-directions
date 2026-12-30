module

public import Lift30.Background.Rigidity.CloseSharpBound

/-!
# Sharpness of the strict vacancy bound at every odd depth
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


def front (r d : ℕ) := forward (Margin.base (2*r*d)^d) r

theorem front_slice (hr : 0<r) (hd : 0<d) : Slice (front r d) r :=
  open_choice (primitive_step (base_prim (by positivity)) hr hd) hr

theorem cert_even (hu : UnitSet S) (h : Certificate S j) : Even j := by
  obtain ⟨F,hx,hj⟩ := h.realize hu
  have he : OnEllipse (S.image F) := by
    refine ⟨F.symm,?_⟩
    intro x ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    rw [AffineEquiv.symm_apply_apply]
    exact hu _ hy
  rw [←hj]
  exact Petals.even_vacancies ⟨he.general,hx⟩ _

theorem Pair.slack (f : Pair S r d δ) (hr : 1<r) : d+2<S.card := by
  rw [f.size_exact]
  have := Nat.mul_le_mul_right d (show 2≤r by omega)
  have := f.depth
  omega

theorem Pair.sharp (f : Pair S r d δ) (hr : 1<r)
    (hc : choices S d=front r d) : Certificate S (d+1) := by
  let g := Margin.base (2*r*d)
  obtain ⟨s,hs⟩ := f.pay (base_prim f.hp) hc
  have h₁ := tally_bound S s
  have h₂ := tally_bound S (s*g)
  have h₃ := f.slack hr
  let j := 2*S.card-(tally S s+tally S (s*g))
  have h₄ : j≤d+2 := by unfold j g;omega
  have hj : Certificate S j := by
    have ha := positive_tally (s:=s) f.border.unit (by unfold g at *;omega)
    have hb := positive_tally (s:=s*g) f.border.unit (by unfold g at *;omega)
    have hn := base_close f.large (product_in f.hp f.sub) ha hb
    exact ⟨s,ha,_,hb,hn.1,hn.2,by unfold j;omega⟩
  have hl := f.charge hr hj
  obtain ⟨a,ha⟩ := f.odd
  obtain ⟨b,hb⟩ := cert_even f.border.unit hj
  rwa [show d+1=j by omega]

theorem Pair.attains (f : Pair S r d δ) (hr : 1<r)
    (hc : choices S d=front r d) : Attained S (d+1) :=
  (attainable_iff f.border.unit (by have := f.slack hr;omega)).mpr (f.sharp hr hc)

end Turn.Rim

end Directions
