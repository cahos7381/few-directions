module

public import Directions.NearMinimum.SecantIndex

/-!
# The punctured two-pole list at arbitrary interior count

The parent angular step is still determined by k. We retain the
sharp right-angle restriction on it.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Twin

variable {n k h : ℕ} {p x : ℂ}

def Can (n k : ℕ) : Prop :=
  2*step k < n-1 ∧ Even (n-1) ∧ Odd (step k) ∧
  (n-1 = 4*step k → ¬3 ∣ (n-1))

instance (n k : ℕ) : Decidable (Can n k) := by unfold Can;infer_instance

theorem Can.admissible (a : Can n k) : Admissible (n-1) (step k) :=
  ⟨⟨by unfold step;omega,a.1⟩,a.2.1,a.2.2.1,a.2.2.2⟩

theorem Valid.can (v : Valid h p) (hn : 8 ≤ n) (hx : x ∈ roots h)
    (hc : ((config h p).erase x).card = n)
    (hk : (innerPoints ((config h p).erase x)).card = k) : Can n k := by
  rw [card_erase_of_mem (sub hx),v.card] at hc
  obtain ⟨r,a,y,hy,_,hk'⟩ := v.erase_normal (by omega) hx
  obtain ⟨hr,_⟩ := a.slot_of_size hy (hk'.symm.trans hk)
  rw [Can,show n-1 = h by omega,←hr]
  exact ⟨a.stop,a.even,a.odd,a.avoid⟩

theorem can_sub (hn : 9 ≤ n) (ha : Can n k) :
    (↑(punctured n k) : Set (Set (Finset ℂ))) ⊆ multiClasses n k (2*n-4) := by
  classical
  intro A hA
  unfold punctured at hA
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
  have a := ha.admissible
  have v := a.valid
  have hu := (v.slot hx).2
  have hc := card_erase_of_mem (sub (p := pole (n-1) (step k)) hu)
  rw [v.card] at hc
  have hm := v.after_delete (by omega) hu
  exact ⟨_,v.general.mono (erase_subset x _),by omega,a.slot_size hx,by omega,rfl⟩

theorem can_card (hn : 9 ≤ n) (ha : Can n k) :
    (punctured n k).card = puncturedCount n k := by
  classical
  by_cases h₀ : k%4 = 0
  · have a := ha.admissible
    have hc := a.outside_count (by omega)
    rw [show 2*(step k-1) = k by unfold step;omega] at hc
    simp only [puncturedCount,punctured,slots,ite_eq_left h₀]
    rw [←hc,Nat.mul_div_cancel_left _ (by decide)]
  by_cases h₃ : k%4 = 3
  · have a := ha.admissible
    have hc := a.inside_count (by omega)
    rw [show 2*(step k-1) = k+1 by unfold step;omega] at hc
    simp only [puncturedCount,punctured,slots,ite_eq_right h₀,ite_eq_left h₃]
    rw [←hc,Nat.mul_div_cancel_left _ (by decide)]
  simp [puncturedCount,punctured,slots,h₀,h₃]

def available (n k : ℕ) := if Can n k then punctured n k else ∅
def twinCount (n k : ℕ) := if Can n k then puncturedCount n k else 0

theorem available_sub (hn : 9 ≤ n) :
    (↑(available n k) : Set (Set (Finset ℂ))) ⊆ multiClasses n k (2*n-4) := by
  unfold available
  split
  next ha => exact can_sub hn ha
  simp

theorem available_card (hn : 9 ≤ n) : (available n k).card = twinCount n k := by
  unfold available twinCount
  split
  next ha => exact can_card hn ha
  rfl

theorem Valid.in_available (v : Valid h p) (hn : 8 ≤ n) (hx : x ∈ roots h)
    (hc : ((config h p).erase x).card = n)
    (hk : (innerPoints ((config h p).erase x)).card = k) :
    deletion h p x ∈ available n k := by
  rw [available,ite_eq_left (v.can hn hx hc hk)]
  exact v.in_punctured hn hx hc hk

theorem Valid.ne_form (v : Valid h p) (hh : 8 ≤ h) (hx : x ∈ roots h)
    {j r : ℕ} {D : Finset ℂ} (f : Solo.Form j r D) :
    deletion h p x ≠ affineClass (Solo.figure j r D) := by
  intro he
  obtain ⟨F,hF⟩ := affineClass_eq_iff.mp he
  have hs : Solo.figure j r D ⊆ Solo.config j (pole j r) := insert_subset_insert _ f.balanced.sub
  have a := v.isometry hh (q := pole j r) (fun y hy => solo_shape f.pos _ y (hs hy)) hF
  have hf (z) (hz : z ∈ (config h p).erase x) (hn : ‖z‖ ≠ 1) : F z = pole j r := by
    have ht := mem_image_of_mem F hz
    rw [hF] at ht
    exact (mem_insert.mp (hs ht)).resolve_right fun h =>
      hn ((a.norm z).symm.trans (roots_unit f.pos h))
  have h1 := hf p (v.kept hx).1 v.off
  have h2 := hf (-p) (v.kept hx).2 (by rw [norm_neg];exact v.off)
  exact v.nz (neg_eq_self.mp (F.injective (h2.trans h1.symm)))

theorem disjoint_models (hn : 9 ≤ n) : Disjoint (Solo.classList n k) (available n k) := by
  classical
  rw [disjoint_left]
  intro A hA hB
  obtain ⟨j,r,D,f,_,_,rfl⟩ := show A ∈ Solo.models n k by rw [Solo.models_eq];exact hA
  unfold available at hB
  split at hB
  next ha =>
    unfold punctured at hB
    obtain ⟨x,hx,he⟩ := mem_image.mp hB
    have v := ha.admissible.valid
    exact v.ne_form (by omega) (v.slot hx).2 f he
  simp at hB

end Twin

end Directions
