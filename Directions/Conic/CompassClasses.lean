module

public import Directions.Conic.CompassFold

/-!
# The intrinsic class of all strict exceptions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


def Exceptional (P : Finset ℂ) :=
  OnEllipse P ∧ ¬FitsOrder P (lines P).card ∧
  ∃ (F : PlaneMap) (i : ℕ), Set.InjOn Complex.re ↑(P.image F) ∧
    (lines P).card+vacancies (P.image F) i<2*P.card

def Allowed (P : Finset ℂ) :=
  (∃ (F : PlaneMap) (g : ℂ), ‖g‖=1 ∧ Distinct g (2*P.card-2) ∧
    SingleWindow P.card g ∧ P.image F=arc g P.card) ∨
  (∃ (F : PlaneMap) (g : ℂ), ‖g‖=1 ∧ Distinct (g^2) (P.card-1) ∧
    DoubleWindow P.card g ∧ P.image F=doubleArc g P.card)

theorem of_strict (hn : 5≤P.card) (he : OnEllipse P) (hs : Set.InjOn Complex.re ↑P)
    (hh : (lines P).card+vacancies P i<2*P.card) (hf : ¬FitsOrder P (lines P).card) :
    Allowed P := by
  have hv := (jamison_neighbors_cases he hs hh hf).1
  rcases (jamison_neighbors_shapes hn he hs hh).mp hf with
    ⟨F,g,hg,hd,ha⟩|⟨F,g,hg,hd,ha⟩
  · exact .inl ⟨_,_,hg,hd,(run_window hn hg hd).mp ⟨P,F,i,ha,hs,hv⟩,ha⟩
  exact .inr ⟨_,_,hg,hd,(double_window hn hg hd).mp ⟨P,F,i,ha,hs,hv⟩,ha⟩

theorem Exceptional.allowed (hn : 5≤P.card) (h : Exceptional P) : Allowed P := by
  obtain ⟨⟨L,hL⟩,hno,F,i,hs,hh⟩ := h
  have he : OnEllipse (P.image F) := by
    refine ⟨F.symm.trans L,fun x hx => ?_⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    simpa using hL _ hz
  have hf : ¬FitsOrder (P.image F) (lines (P.image F)).card := by
    rw [card_lines_affine]
    rintro ⟨G,hG⟩
    exact hno ⟨F.trans G,by rw [image_image] at hG;exact hG⟩
  have hc := card_image_of_injective P F.injective
  have ha := of_strict (by rw [hc];exact hn) he hs (i:=i) (by rw [hc,card_lines_affine];exact hh) hf
  rw [Allowed,hc] at ha
  rcases ha with ⟨G,g,hg,hd,hw,ha⟩|⟨G,g,hg,hd,hw,ha⟩
  · exact .inl ⟨F.trans G,g,hg,hd,hw,by rw [image_image] at ha;exact ha⟩
  exact .inr ⟨F.trans G,g,hg,hd,hw,by rw [image_image] at ha;exact ha⟩

end Turn.Shapes

end Directions
