module

public import Directions.Conic.TypeCount

/-!
# Complete affine invariants and automorphisms of the exceptional runs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical
open Wiring Turn Turn.Shapes Phase
variable {P : Finset ℂ} {n i : ℕ} {w g : ℂ}

theorem jamison_single_classes (hn : 5≤n) (hw : ‖w‖=1) (hg : ‖g‖=1)
    (hv : Distinct w (2*n-2)) (hd : Distinct g (2*n-2)) :
    (∃ F : PlaneMap, (arc w n).image F=arc g n) ↔ w.re=g.re :=
  affineClass_eq_iff.symm.trans ((single_class hn hw hg hv hd).trans (cos_iff hw hg).symm)

theorem jamison_paired_classes (hn : 5≤n) (hw : ‖w‖=1) (hg : ‖g‖=1)
    (hv : Distinct (w^2) (n-1)) (hd : Distinct (g^2) (n-1)) :
    (∃ F : PlaneMap, (doubleArc w n).image F=doubleArc g n) ↔ |w.re|=|g.re| := by
  rw [←affineClass_eq_iff,paired_class hn hw hg hv hd,←double_cos hw hg,
    cos_iff (by rw [norm_pow,hw,one_pow]) (by rw [norm_pow,hg,one_pow])]

/-- Complete symmetry counts, including the identity. -/
theorem jamison_shape_symmetries (hn : 5≤P.card) :
    (Single P → (automorphisms P).ncard=2) ∧
    (Paired P → (automorphisms P).ncard=if Even P.card then 4 else 1) := by
  refine ⟨fun h => h.aut hn,fun h => ?_⟩
  split
  · exact h.even_aut hn (by assumption)
  exact h.odd_aut hn (Nat.not_even_iff_odd.mp (by assumption))

/-- A symmetry test resolves even the tie of the two direction
counts on odd sets. -/
theorem jamison_neighbors_symmetry (hn : 5≤P.card)
    (he : OnEllipse P) (hs : Set.InjOn Complex.re ↑P)
    (hm : (lines P).card+vacancies P i<2*P.card)
    (hf : ¬FitsOrder P (lines P).card) :
    (Single P ↔ (automorphisms P).ncard=2) ∧
    (Paired P ↔ (automorphisms P).ncard=if Even P.card then 4 else 1) := by
  obtain ⟨h₁,h₂⟩ := jamison_shape_symmetries hn
  have ha := (jamison_neighbors_shapes hn he hs hm).mp hf
  refine ⟨⟨h₁,fun hh => ha.resolve_right (fun h => ?_)⟩,⟨h₂,fun hh => ha.resolve_left (fun h => ?_)⟩⟩
  · have := h₂ h
    split at this <;> omega
  have := h₁ h
  split at hh <;> omega

end Directions
