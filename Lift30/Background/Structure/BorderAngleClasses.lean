module

public import Lift30.Background.Structure.BorderAngleWitness

/-!
# Intrinsic formulation of the equality case with two vacancies
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Margin

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)


def Boundary (P : Finset ℂ) : Prop :=
  OnEllipse P ∧ (lines P).card+2=2*P.card ∧ ¬FitsOrder P (lines P).card ∧
    ∃ (F : PlaneMap) (i : ℕ), Set.InjOn Complex.re ↑(P.image F) ∧ vacancies (P.image F) i=2

def Windows (P : Finset ℂ) : Prop :=
  (∃ (F : PlaneMap) (g : ℂ) (q : ℕ), P.card=2*q ∧ ‖g‖=1 ∧
    Distinct (g^2) (2*q) ∧ (q:ℝ)*angle g<pi ∧ P.image F=staggered g q) ∨
  (∃ (F : PlaneMap) (w : ℂ) (q : ℕ), P.card=2*q+1 ∧ ‖w‖=1 ∧
    Distinct w (4*q+1) ∧ ((2*q+1:ℕ):ℝ)*(pi-angle w)<pi ∧ P.image F=punctured w q)

theorem windows_of_pair (hP : Regular P) (he : OnEllipse P) (hn : 6≤P.card)
    (hm : (lines P).card+2=2*P.card) (hv : vacancies P i=2)
    (hno : ¬FitsOrder P (lines P).card) : Windows P := by
  obtain ⟨F,g,c,o⟩ := extract_ribbon hP he (by omega) hm hv hno
  by_cases h : P.card%2=0
  · rw [show (P.card+1)/2=P.card/2 by omega] at o
    obtain ⟨L,ha,hp⟩ := o.even_pair (by omega)
    have hd : Distinct (g^2) (2*(P.card/2)) := by
      intro j hj hh h'
      exact no_small hm hno (by omega : 0<2*j) (by omega)
        ((staggered_order (by omega) (by omega) o.gen ha (by omega)).mpr ⟨j,rfl,h'⟩)
    exact .inl ⟨L,g,_,by omega,o.gen,hd,even_bound o.gen (by omega) hd hp,ha⟩
  rw [show (P.card+1)/2=P.card/2+1 by omega] at o
  obtain ⟨L,w,hw,ha,hp⟩ := o.odd_pair (by omega)
  have hd : Distinct w (4*(P.card/2)+1) := by
    intro j hj hh h'
    exact no_small hm hno hj (by omega)
      ((punctured_order (by omega) (by omega) hw ha hj).mpr h')
  exact .inr ⟨L,w,_,by omega,hw,hd,(odd_window hw (by omega) hd).mp hp,ha⟩

theorem Boundary.windows (h : Boundary P) (hn : 6≤P.card) : Windows P := by
  obtain ⟨⟨L,hL⟩,hm,hno,F,i,hs,hv⟩ := h
  have he : OnEllipse (P.image F) := by
    refine ⟨F.symm.trans L,fun x hx => ?_⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    simpa using hL _ hz
  have hf : ¬FitsOrder (P.image F) (lines (P.image F)).card := by
    rw [card_lines_affine]
    rintro ⟨G,hG⟩
    exact hno ⟨F.trans G,by rw [image_image] at hG;exact hG⟩
  have hc := card_image_of_injective P F.injective
  have ha := windows_of_pair ⟨he.general,hs⟩ he (by omega)
    (by rw [hc,card_lines_affine];exact hm) hv hf
  rw [Windows,hc] at ha
  rcases ha with ⟨G,g,q,he',hg,hd,hw,ha⟩|⟨G,w,q,he',hg,hd,hw,ha⟩
  · exact .inl ⟨F.trans G,g,q,he',hg,hd,hw,by rw [image_image] at ha;exact ha⟩
  exact .inr ⟨F.trans G,w,q,he',hg,hd,hw,by rw [image_image] at ha;exact ha⟩

theorem Windows.first (h : Windows P) (hn : 6≤P.card) :
    OnEllipse P ∧ (lines P).card+2=2*P.card ∧ ¬FitsOrder P (lines P).card ∧
      ∃ F : PlaneMap, Set.InjOn Complex.re ↑(P.image F) ∧ vacancies (P.image F) 0=2 := by
  have h' (F : PlaneMap) (hu : UnitSet (P.image F)) (ha : Certificate (P.image F) 2) :
      OnEllipse P ∧ ∃ L : PlaneMap, Set.InjOn Complex.re ↑(P.image L) ∧
      vacancies (P.image L) 0=2 := by
    obtain ⟨G,hs,hv⟩ := ha.realize hu
    rw [image_image] at hs hv
    exact ⟨⟨F,fun _ hx => hu _ (mem_image_of_mem _ hx)⟩,F.trans G,hs,hv⟩
  rcases h with ⟨F,g,q,hq,hg,hd,hw,ha⟩|⟨F,w,q,hq,hg,hd,hw,ha⟩
  · obtain ⟨he,hf⟩ := h' F (by rw [ha];exact staggered_unit hg)
      (by rw [ha];exact even_witness hg (by omega) hd hw)
    have hs : Shifted P := ⟨F,g,q,hq,hg,hd,ha⟩
    exact ⟨he,(hs.total hn).1,(hs.total hn).2,hf⟩
  obtain ⟨he,hf⟩ := h' F (by rw [ha];exact punctured_unit hg)
    (by rw [ha];exact odd_witness hg (by omega) hd hw)
  have hs : Missing P := ⟨F,w,q,hq,hg,hd,ha⟩
  exact ⟨he,(hs.total hn).1,(hs.total hn).2,hf⟩

theorem Windows.boundary (h : Windows P) (hn : 6≤P.card) : Boundary P := by
  obtain ⟨he,hm,hf,F,hs,hv⟩ := h.first hn
  exact ⟨he,hm,hf,F,0,hs,hv⟩

end Turn.Margin

end Directions
