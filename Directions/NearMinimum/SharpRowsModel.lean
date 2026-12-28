module

public import Directions.NearMinimum.SharpRowsCircle

/-!
# A single affine type at each of the last three budgets
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}

open Board

def modelAt (n t : ℕ) :=
  if t=0 then Directions.roots n else (Directions.roots (n+1)).erase 1

theorem normalize_omission (hn : 0<n) (ht : t≤1) (hp : P.card=n)
    (hs : P ⊆ Directions.roots (n+t)) :
    ∃ F : PlaneMap, P.image F=modelAt n t := by
  obtain rfl|rfl : t=0 ∨ t=1 := by omega
  · have he := eq_of_subset_of_card_le hs (by rw [add_zero,card_roots hn,hp])
    exact ⟨AffineEquiv.refl ℝ ℂ,by simp [modelAt,he]⟩
  have h₁ := Nat.succ_pos n
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card
    (show P.card<(Directions.roots (n+1)).card by rw [hp,card_roots h₁];omega)
  have he : P=(Directions.roots (n+1)).erase z := by
    apply eq_of_subset_of_card_le
    · exact fun _ h => mem_erase.mpr ⟨ne_of_mem_of_not_mem h hz',hs h⟩
    have hc := card_erase_add_one hz
    rw [card_roots h₁] at hc
    omega
  have h₀ := unit_ne (roots_unit h₁ hz)
  let F := multiplyBy z⁻¹ (inv_ne_zero h₀)
  have hF : (Directions.roots (n+1)).image F=Directions.roots (n+1) := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun _ h =>
      mul_mem_roots h₁ (inv_mem_roots h₁ hz) h)
    exact (card_image_of_injective _ F.injective).ge
  refine ⟨F,?_⟩
  rw [he,image_erase F.injective,hF,show F z=1 by exact inv_mul_cancel₀ h₀]
  rfl

theorem canonical (cfg : Config P I T) (hD : 2≤D) (hk : 1≤k) (hl : k≤3)
    (hn : gapThreshold D < P.card) (hc : (data P I T).card ≤ D*P.card-k)
    (hr : I.card=topRows P.card D k) :
    ∃ F : PlaneMap, P.image F=modelAt P.card (puncture P.card D k) := by
  have hp := (max_lt_iff.mp hn).2
  have hh := Nat.le_mul_of_pos_left P.card (by omega : 0<D)
  obtain ⟨F,hF⟩ := inside_polygon cfg hD hk hl hn (by omega) hr.ge
  obtain ⟨R,hR⟩ := normalize_omission (by omega : 0<P.card)
    (by unfold puncture;split <;> decide) (card_image_of_injective _ F.injective) hF
  rw [image_image] at hR
  exact ⟨F.trans R,hR⟩

def realizes (P : Finset ℂ) (r B : ℕ) : Prop :=
  ∃ I T, Config P I T ∧ I.card=r ∧ (data P I T).card≤B

theorem realizes.move {B : ℕ} (h : realizes P r B) (F : PlaneMap) : realizes (P.image F) r B := by
  obtain ⟨I,T,cfg,hr,hc⟩ := h
  refine ⟨I,transform F T,cfg.move F,hr,?_⟩
  rwa [size,color_move,←size]

theorem realizes.of_common {B : ℕ} {F' : PlaneMap} (h : realizes P r B)
    (he : P.image F=X.image F') : realizes X r B := by
  have hh := h.move F
  rw [he] at hh
  simpa only [image_affine_symm] using hh.move F'.symm

theorem realizes_top_iff (hD : 2≤D) (hk : 1≤k) (hl : k≤3) (hn : gapThreshold D < P.card) :
    realizes P (topRows P.card D k) (D*P.card-k) ↔
      ∃ F : PlaneMap, P.image F=modelAt P.card (puncture P.card D k) := by
  constructor
  · rintro ⟨I,T,cfg,hr,hc⟩
    exact canonical cfg hD hk hl hn hc hr
  rintro ⟨F,hF⟩
  obtain ⟨X,I,T,hx,cfg,hr,hc⟩ := (complete_triangle_final_three hD hk hl hn).1
  have ht : realizes X (topRows P.card D k) (D*P.card-k) := ⟨I,T,cfg,hr,hc⟩
  rw [←hx] at hr hc
  obtain ⟨R,hR⟩ := canonical cfg hD hk hl (by rwa [hx]) hc hr
  rw [hx] at hR
  exact ht.of_common (hR.trans hF.symm)

end CompleteViews

end Directions
