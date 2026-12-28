module

public import Directions.Conic.CompassClasses

/-!
# A first-pair coordinate system for every allowed class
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


theorem Allowed.output (hn : 5≤P.card) (h : Allowed P) :
    OnEllipse P ∧ ¬FitsOrder P (lines P).card ∧ (lines P).card+3≤2*P.card ∧
    ∃ F : PlaneMap, Set.InjOn Complex.re ↑(P.image F) ∧ vacancies (P.image F) 0=2 := by
  have h' (F : PlaneMap) (hu : UnitSet (P.image F)) (ha : Attained (P.image F) 2) :
      OnEllipse P ∧ ∃ L : PlaneMap, Set.InjOn Complex.re ↑(P.image L) ∧
      vacancies (P.image L) 0=2 := by
    have hk : 2<(P.image F).card := by rw [card_image_of_injective _ F.injective];omega
    obtain ⟨G,hs,hv⟩ := (jamison_pair_first hu hk).mp ha
    rw [image_image] at hs hv
    exact ⟨⟨F,fun _ hx => hu _ (mem_image_of_mem _ hx)⟩,F.trans G,hs,hv⟩
  rcases h with ⟨F,g,hg,hd,hw,ha⟩|⟨F,g,hg,hd,hw,ha⟩
  · obtain ⟨he,hf⟩ := h' F (by rw [ha];exact single_unit hg)
      (by rw [ha];exact (run_window hn hg hd).mpr hw)
    have hs : Single P := ⟨F,g,hg,hd,ha⟩
    exact ⟨he,jamison_shape_obstruction hn (.inl hs),(hs.data hn).1.le,hf⟩
  obtain ⟨he,hf⟩ := h' F (by rw [ha];exact paired_unit hg)
    (by rw [ha];exact (double_window hn hg hd).mpr hw)
  have hs : Paired P := ⟨F,g,hg,hd,ha⟩
  exact ⟨he,jamison_shape_obstruction hn (.inr hs),by have := (hs.data hn).1;omega,hf⟩

theorem Allowed.exceptional (hn : 5≤P.card) (h : Allowed P) : Exceptional P := by
  obtain ⟨he,hf,hh,F,hs,hv⟩ := h.output hn
  exact ⟨he,hf,F,0,hs,by omega⟩

end Turn.Shapes

end Directions
