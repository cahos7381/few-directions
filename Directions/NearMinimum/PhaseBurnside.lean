module

public import Directions.NearMinimum.PhaseCycles

/-!
# Deletion orbits of an arbitrary template

Double count the pairs consisting of a t-subset and a motion fixing
it. In each affine class the stabilizer sizes add to 2h.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Phase

variable {N h t : ℕ} {S D E : Finset ℂ} {F : PlaneMap}

def transport (N h : ℕ) (D E : Finset ℂ) : Finset PlaneMap :=
  (actions N h).filter fun F => D.image F = E

theorem Template.transport_card (hS : Template S N h) (hh : 3 ≤ h)
    (hf : F ∈ actions N h) (he : D.image F = E) :
    (transport N h E E).card = (transport N h D E).card := by
  subst E
  have hfs := hS.inverse_action hh hf
  refine card_bij' (fun G _ => F.trans G) (fun G _ => F.symm.trans G) ?_ ?_ ?_ ?_
  · intro G hg
    obtain ⟨hg,he⟩ := mem_filter.mp hg
    refine mem_filter.mpr ⟨hS.trans hh hf hg,?_⟩
    rw [image_image] at he
    exact he
  · intro G hg
    obtain ⟨hg,he⟩ := mem_filter.mp hg
    refine mem_filter.mpr ⟨hS.trans hh hfs hg,?_⟩
    change (D.image F).image (G ∘ F.symm) = _
    rw [← image_image,image_affine_symm,he]
  · intro G _
    ext x
    simp
  · intro G _
    ext x
    simp

open scoped Classical in
def fiber (S : Finset ℂ) (t : ℕ) (D : Finset ℂ) : Finset (Finset ℂ) :=
  (powersetCard t S).filter fun E => classOf S E = classOf S D

theorem Template.fiber_total (hS : Template S N h) (ht : 2*t+3 ≤ h)
    (hd : D ∈ powersetCard t S) :
    ∑ E ∈ fiber S t D, (transport N h E E).card = 2 * h := by
  classical
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hd
  have ha (F : PlaneMap) (hf : F ∈ actions N h) : D.image F ∈ fiber S t D := by
    have he : D.image F ⊆ S := (image_mono _ hs).trans (hS.action hf).2.subset
    have hcard := (card_image_of_injective D F.injective).trans hc
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨he,hcard⟩,
      ((hS.class_iff hs he (by omega) (by omega)).mpr ⟨F,hf,rfl⟩).symm⟩
  calc
    _ = ∑ E ∈ fiber S t D, (transport N h D E).card := by
      refine sum_congr rfl fun E he => ?_
      obtain ⟨he,heq⟩ := mem_filter.mp he
      obtain ⟨hs',hc'⟩ := mem_powersetCard.mp he
      obtain ⟨F,hf,hf'⟩ := (hS.class_iff hs hs' (by omega) (by omega)).mp heq.symm
      exact hS.transport_card (by omega) hf hf'
    _ = 2*h := by
      have hi := sum_fiberwise_of_maps_to (g := fun F : PlaneMap => D.image F) ha
        (fun _ => (1 : ℕ))
      simpa [transport,hS.action_card] using hi

open scoped Classical in
def classes (S : Finset ℂ) (t : ℕ) : Finset (Set (Finset ℂ)) :=
  (powersetCard t S).image (classOf S)

theorem mem_classes {C : Set (Finset ℂ)} :
    C ∈ classes S t ↔ ∃ D, D ⊆ S ∧ D.card = t ∧ classOf S D = C := by
  classical
  simp only [classes,mem_image,mem_powersetCard,and_assoc]

theorem Template.burnside (hS : Template S N h) (ht : 2*t+3 ≤ h) :
    (classes S t).card * (2*h) = fixedSum N h t := by
  classical
  let B := powersetCard t S
  have ha : ∀ D ∈ B, classOf S D ∈ classes S t := fun _ hd => mem_image_of_mem _ hd
  have he := sum_fiberwise_of_maps_to (g := classOf S) ha
    (fun D => (transport N h D D).card)
  have hs : ∑ D ∈ B, (transport N h D D).card = (classes S t).card * (2*h) := by
    rw [← he]
    apply sum_const_nat
    intro C hc
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hc
    exact hS.fiber_total ht hd
  rw [← hs,← hS.fixed_total]
  simp only [B,transport,fixedSets,card_filter]
  apply sum_comm

theorem Template.count_classes (hS : Template S N h) (ht : 2*t+3 ≤ h) :
    (classes S t).card = deletionCount N h t := by
  rw [deletionCount,← hS.burnside ht,Nat.mul_div_cancel _ (by omega)]

end Phase

end Directions
