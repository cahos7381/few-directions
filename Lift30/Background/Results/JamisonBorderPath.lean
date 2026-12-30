module

public import Lift30.Background.Structure.BorderPathConclusion

/-!
# Two vacancies at the equality threshold
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}

open Turn.Margin

/-- The two possible normal forms at equality with a spanning alternating path.
The index and the coordinate hypothesis in this statement supply adjacency. -/
theorem jamison_border_path (he : OnEllipse P) (hx : Set.InjOn Complex.re ↑P)
    (hn : 6≤P.card) (hv : vacancies P i=2) :
    ((lines P).card+2=2*P.card ∧ ¬FitsOrder P (lines P).card) ↔
      Shifted P ∨ Missing P := by
  exact ⟨fun ⟨hm,hno⟩ => deduce_form ⟨he.general,hx⟩ he hn hm hv hno,
    fun h => h.elim (fun o => o.total hn) (fun o => o.total hn)⟩

/-- No adjacency hypothesis is required for the count and the strict obstruction. -/
theorem jamison_border_obstruction (hn : 6≤P.card) (ho : Shifted P ∨ Missing P) :
    (lines P).card+2=2*P.card ∧ ∀ k, 0<k → k+2≤2*P.card → ¬FitsOrder P k := by
  obtain ⟨hm,hf⟩ := ho.elim (fun o => o.total hn) (fun o => o.total hn)
  exact ⟨hm,fun _ => no_small hm hf⟩

/-- The full set of positive polygon orders that work, including the possibility
of an infinite-order parameter. -/
theorem jamison_border_orders (hn : 6≤P.card) (ho : Shifted P ∨ Missing P) :
    (∃ (F : PlaneMap) (g : ℂ) (q : ℕ), P.card=2*q ∧ ‖g‖=1 ∧
      Distinct (g^2) (2*q) ∧ P.image F=staggered g q ∧
      ∀ m, 0<m → (FitsOrder P m ↔ ∃ j, m=2*j ∧ (g^2)^j=1)) ∨
    (∃ (F : PlaneMap) (w : ℂ) (q : ℕ), P.card=2*q+1 ∧ ‖w‖=1 ∧
      Distinct w (4*q+1) ∧ P.image F=punctured w q ∧
      ∀ m, 0<m → (FitsOrder P m ↔ w^m=1)) := by
  rcases ho with ⟨F,g,q,he,hg,hd,ha⟩|⟨F,w,q,he,hw,hd,ha⟩
  · exact .inl ⟨F,g,q,he,hg,hd,ha,fun _ => staggered_order (by omega) (by omega) hg ha⟩
  exact .inr ⟨F,w,q,he,hw,hd,ha,fun _ => punctured_order (by omega) (by omega) hw ha⟩

end Directions
