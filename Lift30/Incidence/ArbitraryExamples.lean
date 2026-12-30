/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitrarySeven
public import Lift30.Incidence.ArbitrarySix

/-!
# Sharpness examples of both parities with at most five, four or three collinear points
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open LinearBound

namespace Wheel

variable {k h : ℕ} {p : ℂ}

theorem Valid.without_centre (v : Valid h p) :
    (Trim.figure (roots h) p).card = h+2 ∧
    LineBound (Trim.figure (roots h) p) 4 ∧
    (lines (Trim.figure (roots h) p)).card + (ends h p).card = 2*h ∧
    ¬ EllipseOrCentre (Trim.figure (roots h) p) := by
  have hc : (Trim.figure (roots h) p).card = h+2 := by
    rw [Trim.size v.unit v.nz v.off,card_roots v.pos]
  have hh := v.count
  rw [points,card_lines,CapSharp.center_codes v.symmetric v.nonzero,←card_lines] at hh
  refine ⟨hc,((LineBound.of_general v.unit.general).insert_point p).insert_point (-p),hh,?_⟩
  rintro ⟨F,hF⟩
  let B := (Trim.figure (roots h) p).erase (F.symm 0)
  have hu : ∀ z ∈ B.image F, ‖z‖ = 1 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hn,hx⟩ := mem_erase.mp hx
    exact (hF x hx).resolve_left (fun e => hn (F.injective (e.trans (F.apply_symm_apply _).symm)))
  have he := (CapSharp.circle hu).image_affine F.symm
  rw [image_affine_symm] at he
  have hb := v.largest ((erase_subset ..).trans (subset_insert ..)) he
  rw [card_erase_eq_ite,hc] at hb
  split at hb <;> omega

theorem seven_even (hk : 0 < k) :
    ∃ P : Finset ℂ, P.card = 30*k+2 ∧ LineBound P 4 ∧
      (lines P).card+18 ≤ 2*P.card ∧
      (∀ Y ⊆ P, OnConic Y → Y.card+2 ≤ P.card) ∧ ¬ EllipseOrCentre P := by
  have hz : IsPrimitiveRoot (Apex.edge 30) 30 := Apex.edge_root (by decide)
  have v := Seven.valid hz hk
  obtain ⟨hc,hl,hd,he⟩ := v.without_centre
  refine ⟨_,hc,hl,?_,?_,he⟩
  · have := Seven.count_ends hz hk
    omega
  intro Y hs hY
  rw [hc]
  exact Nat.add_le_add_right (v.largest (hs.trans (subset_insert ..)) hY) _

theorem six_even (hk : 0 < k) (ho : Odd k) :
    ∃ P : Finset ℂ, P.card = 30*k+2 ∧ LineBound P 3 ∧
      (lines P).card+16 ≤ 2*P.card ∧
      (∀ Y ⊆ P, OnConic Y → Y.card+2 ≤ P.card) ∧ ¬ EllipseOrCentre P := by
  have hz : IsPrimitiveRoot (Apex.edge 30) 30 := Apex.edge_root (by decide)
  have v := Six.valid hz hk
  obtain ⟨hc,_,hd,he⟩ := v.without_centre
  refine ⟨_,hc,(Six.three hz ho).mono (subset_insert ..),?_,?_,he⟩
  · have := Six.count_ends hz hk
    omega
  intro Y hs hY
  rw [hc]
  exact Nat.add_le_add_right (v.largest (hs.trans (subset_insert ..)) hY) _

/-- The excess over the largest possible saving for a counterexample. -/
def threshold (B n : ℕ) : ℕ := if 5 ≤ B then 19+2*(n%2) else if B=4 then 19 else 17+2*(n%2)

theorem sharp {B r : ℕ} (hb : 3 ≤ B) (hr : r < 2) (N : ℕ) :
    ∃ P : Finset ℂ, N ≤ P.card ∧ P.card % 2 = r ∧ LineBound P B ∧
      (lines P).card + threshold B P.card ≤ 2*P.card + 1 ∧ ¬ EllipseOrCentre P := by
  let k := 2*N+1
  have hk : 0 < k := by unfold k;omega
  have ho : Odd k := ⟨N,rfl⟩
  rcases Nat.eq_zero_or_pos r with rfl|hr'
  · by_cases h₀ : B = 3
    · obtain ⟨P,hc,hl,hm,_,he⟩ := six_even hk ho
      unfold k at hc
      exact ⟨P,by omega,by omega,hl.weaken hb,by simp [threshold,h₀];omega,he⟩
    obtain ⟨P,hc,hl,hm,_,he⟩ := seven_even hk
    unfold k at hc
    refine ⟨P,by omega,by omega,hl.weaken (by omega),?_,he⟩
    unfold threshold
    split_ifs <;> omega
  by_cases h₀ : 5 ≤ B
  · obtain ⟨P,hc,hl,hm,_,he⟩ := seven hk
    unfold k at hc
    exact ⟨P,by omega,by omega,hl.weaken h₀,by simp [threshold,h₀];omega,he⟩
  obtain ⟨P,hc,hl,hm,_,he⟩ := six hk ho
  unfold k at hc
  refine ⟨P,by omega,by omega,hl.weaken hb,?_,he⟩
  unfold threshold
  split_ifs <;> omega

end Wheel

end Directions.BandGap.Lift

