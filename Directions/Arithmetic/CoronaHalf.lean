module

public import Directions.Arithmetic.CoronaNumbers

/-!
# Half of the remaining cosets, selected by the sign of the imaginary part
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Critical

open scoped Classical Pointwise
open Wiring Turn Phase Signed Turn.Petals Turn.Shapes
variable {P Q S V R : Finset ℂ} {F L : PlaneMap}
    {A B C X Y H U W T : Finset ℂˣ} {x y z p q a b c d w v t u : ℂˣ}
    {g α β : ℂ} {i j k l h n m N r : ℕ}


def upperPart (h r : ℕ) := (roots h).filter (fun u => 0<(u^r).im)

theorem sub_roots (hr : 0<r) (hh : 0<h) (hd : r∣h) : roots r⊆roots h := by
  intro u hu
  rw [mem_roots hh]
  obtain ⟨j,rfl⟩ := hd
  rw [pow_mul,(mem_roots hr).mp hu,one_pow]

theorem real_power (hr : 0<r) (hu : ‖α‖=1) :
    α∈roots (2*r) ↔ (α^r).im=0 := by
  have he : ‖α^r‖=1 := by rw [norm_pow,hu,one_pow]
  rw [mem_roots (by omega),pow_mul',sq,←conj_eq_iff_im]
  exact ⟨fun h => mul_left_cancel₀ (unit_ne he) ((unit_conj he).trans h.symm),
    fun h => by simpa only [h] using unit_conj he⟩

theorem upper_avoids (hr : 0<r) (hh : 0<h) : Disjoint (upperPart h r) (roots (2*r)) := by
  refine disjoint_left.mpr fun u hu he => ?_
  obtain ⟨hu,hs⟩ := mem_filter.mp hu
  exact hs.ne' ((real_power hr (roots_unit hh hu)).mp he)

theorem upper_count (hr : 0<r) (hh : 0<h) (hd : 2*r∣h) :
    2*(upperPart h r).card+2*r=h := by
  let U := upperPart h r
  let V := U.image (conj : ℂ → ℂ)
  have hv : ∀ z : ℂ, z∈V ↔ z∈roots h ∧ (z^r).im<0 := by
    intro z
    constructor
    · intro hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      obtain ⟨hu,ht⟩ := mem_filter.mp hu
      rw [mem_roots hh,←map_pow,←map_pow,(mem_roots hh).mp hu,map_one,conj_im]
      exact ⟨rfl,neg_neg_of_pos ht⟩
    rintro ⟨hz,ht⟩
    refine mem_image.mpr ⟨conj z,mem_filter.mpr ⟨?_,?_⟩,starRingEnd_self_apply _⟩
    · rw [mem_roots hh,←map_pow,(mem_roots hh).mp hz,map_one]
    rwa [←map_pow,conj_im,neg_pos]
  have he : U∪V=roots h \ roots (2*r) := by
    ext z
    rw [mem_union,hv,mem_sdiff]
    change (z∈(roots h).filter _ ∨ _) ↔ _
    rw [mem_filter]
    by_cases hz : z∈roots h
    · rw [real_power hr (roots_unit hh hz)]
      simp only [hz,true_and,ne_iff_lt_or_gt]
      exact or_comm
    simp [hz]
  have hj : Disjoint U V :=
    disjoint_left.mpr fun z hz ht => ((mem_filter.mp hz).2).not_ge ((hv z).mp ht).2.le
  have hc := card_sdiff_add_card_eq_card (sub_roots (by omega) hh hd)
  have hl : V.card=U.card := card_image_of_injective _ (starRingEnd ℂ).injective
  rw [←he,card_union_of_disjoint hj,hl,card_roots (by omega),card_roots hh] at hc
  rwa [two_mul]

end Turn.Critical

end Directions
