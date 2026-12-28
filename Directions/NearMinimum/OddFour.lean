module

public import Directions.NearMinimum.ActualFold
public import Directions.Occupancy.FourGeometry

/-!
# Classification at 2n−4 when n is odd

After an affine transformation the only configurations are the signed
punctured polygons with the pentagon colouring rules. The geometric
reduction to a circle is the only step using a large threshold.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Pentagon

variable {P : Finset ℂ} {p : ℂ}

/-- One normalized representative with its central point marked. -/
def InPentagons (P : Finset ℂ) (p : ℂ) : Prop :=
  5 ∣ P.card ∧ ∃ (F : PlaneMap) (f : ℂ → Bool), F p = 0 ∧
    Paint P.card f ∧ P.image F = shape P.card f

theorem centred_four_odd (hg : General P) (hp : p ∈ P) (he : CentredEllipse P p)
    (hn : 275 ≤ P.card) (hm : (lines P).card + 4 = 2*P.card) (ho : Odd P.card) :
    InPentagons P p := by
  obtain ⟨F,B,hF,heq,hc,h1,hu⟩ := he.normal hp (by omega)
  have hg' := hg.image_affine F
  rw [heq] at hg'
  have hl := card_codes_affine F P
  rw [heq, ← card_lines P] at hl
  obtain ⟨A,rfl⟩ := exists_lift hu
  rw [card_coords] at hc
  have hev : Even A.card := by rw [Nat.even_iff]; rw [Nat.odd_iff] at ho; omega
  obtain ⟨V,X,Y,hpair,hfold⟩ := Phase.actual_odd (hg'.antipodeFree hu) (mem_coords.mp h1) hu
    (by omega) (by unfold Phase.width; omega) hev
  obtain ⟨hv,hd,w,_,hw,hs⟩ := hfold.hole hev (by omega) hpair
  rw [hv,hc] at hd hw
  have hp' := (Phase.puncture_blocks hw hs).paint ho hd
  refine ⟨hd,F.trans (Phase.normalize w),_,?_,hp',?_⟩
  · simp [hF,Phase.normalize]
  rw [show P.image (F.trans (Phase.normalize w)) = (P.image F).image (Phase.normalize w)
    by rw [image_image]; rfl,heq,image_insert,hfold.shell ho hw]
  simp [shape,Phase.normalize]

theorem InPentagons.valid (h : InPentagons P p) (ho : Odd P.card) (hn : 5 < P.card) :
    General P ∧ SingleInterior P p ∧ (lines P).card + 4 = 2*P.card := by
  obtain ⟨hd,F,f,hF,hp,hs⟩ := h
  obtain ⟨hg,hi,hm⟩ := hp.valid ho hd hn
  rw [← hs] at hg hi hm
  rw [card_lines_affine] at hm
  exact ⟨by simpa using hg.image_affine F.symm,SingleInterior.of_affine F (by rwa [hF]),by omega⟩

theorem InPentagons.ellipse (h : InPentagons P p) (ho : Odd P.card) :
    CentredEllipse P p := by
  obtain ⟨_,F,f,hF,_,hs⟩ := h
  refine ⟨F,hF,?_⟩
  intro x hx hn
  have ht := mem_image_of_mem F hx
  rw [hs] at ht
  exact shell_unit ho f _ ((mem_insert.mp ht).resolve_left (by rw [← hF]; exact F.injective.ne hn))

theorem centred_four_odd_iff (hn : 275 ≤ P.card) (ho : Odd P.card) :
    (General P ∧ p ∈ P ∧ CentredEllipse P p ∧ (lines P).card + 4 = 2*P.card) ↔
      InPentagons P p := by
  constructor
  · rintro ⟨hg,hp,he,hm⟩
    exact centred_four_odd hg hp he hn hm ho
  intro h
  obtain ⟨hg,hi,hm⟩ := h.valid ho (by omega)
  exact ⟨hg,hi.1,h.ellipse ho,hm⟩

theorem odd_four_classification (hn : 60000 ≤ P.card) (ho : Odd P.card) :
    (General P ∧ SingleInterior P p ∧ (lines P).card + 4 = 2*P.card) ↔
      InPentagons P p := by
  constructor
  · rintro ⟨hg,hi,hm⟩
    exact centred_four_odd hg hi.1 (odd_centred_four hn hg hi ho hm.le) (by omega) hm ho
  exact fun h => h.valid ho (by omega)

end Directions
