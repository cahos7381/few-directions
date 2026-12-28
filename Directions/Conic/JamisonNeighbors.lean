module

public import Directions.Conic.SpinRegion

/-!
# Recognizing affine regular polygons from adjacent direction counts
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical
open Wiring Wiring.Local Turn
variable {P : Finset ℂ} {i m W : ℕ} {I : Finset ℕ}

theorem OnEllipse.general (he : OnEllipse P) : General P := by
  obtain ⟨F,hF⟩ := he
  have hu : Phase.UnitSet (P.image F) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact hF _ hx
  have h := hu.general.image_affine F.symm
  simpa [image_image,Function.comp_def] using h

/-- On an ellipse, two consecutive slopes whose numbers of paired
endpoints sum to more than m+2 force the whole polygon. -/
theorem jamison_neighbors (he : OnEllipse P) (hs : Set.InjOn Complex.re ↑P)
    (hm : (lines P).card+vacancies P i+2<2*P.card) :
    ∃ F : PlaneMap, P.image F⊆roots (lines P).card :=
  pure ⟨he.general,hs⟩ he hm

theorem jamison_neighbors_iff (hs : Set.InjOn Complex.re ↑P) (hp : 0<m)
    (hm : m+vacancies P i+2<2*P.card) :
    OnEllipse P ∧ (lines P).card=m ↔ ∃ F : PlaneMap, P.image F⊆roots m := by
  constructor
  · rintro ⟨he,rfl⟩
    exact jamison_neighbors he hs hm
  rintro ⟨F,hF⟩
  exact ⟨⟨F,fun _ hx => roots_unit hp (hF (mem_image_of_mem _ hx))⟩,
    (dense_polygon hp (by omega) hF).2.1⟩

theorem jamison_neighbors_center (hg : General P) (hs : Set.InjOn Complex.re ↑P)
    (he : EllipseOrCentre P) (hm : (lines P).card+vacancies P i+6<2*P.card) :
    ∃ F : PlaneMap, P.image F⊆roots (lines P).card :=
  Turn.ellipse ⟨hg,hs⟩ he hm

/-- No assumption of a conic. The adjacent slopes here may be
anywhere in the sweep, independently of the prescribed regions. -/
theorem jamison_neighbors_blocks (hg : General P) (hs : Set.InjOn Complex.re ↑P)
    (hw : 0<W) (hn : 10^10*W^8*2^7≤P.card)
    (hi : 99*P.card≤100*W*I.card) (hq : Blocks P I W)
    (hm : (lines P).card+vacancies P i+6<2*P.card) :
    ∃ F : PlaneMap, P.image F⊆roots (lines P).card :=
  jamison_neighbors_center hg hs (near_ellipse ⟨hg,hs⟩ hw hn (by omega) hi hq) hm

theorem jamison_blocks_near_two (hg : General P) (hs : Set.InjOn Complex.re ↑P)
    (hw : 0<W) (hn : 10^10*W^8*2^7≤P.card)
    (hi : 99*P.card≤100*W*I.card) (hq : Blocks P I W)
    (hm : 10^14*W*((lines P).card+6) + P.card < 10^14*W*(2*P.card)) :
    ∃ F : PlaneMap, P.image F⊆roots (lines P).card := by
  have hI : 0<I.card := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,mul_zero] at hi
    have hp := Nat.one_le_pow 8 W hw
    omega
  obtain ⟨i,-,hl⟩ := blocks_pair hq hI
  apply jamison_neighbors_blocks hg hs hw hn hi hq (i:=i)
  apply Nat.lt_of_mul_lt_mul_left (a:=10^14*W)
  rw [show (lines P).card+vacancies P i+6=(lines P).card+6+vacancies P i by omega,
    mul_add]
  exact lt_of_le_of_lt (Nat.add_le_add_left hl _) hm

end Directions
