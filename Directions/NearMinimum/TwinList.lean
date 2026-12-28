module

public import Directions.NearMinimum.TwinPerp

/-!
# A finite list of classes of punctured two-pole models

For an odd total size n the parent polygon has order n−1.
Deleting an interior vertex decreases the prescribed count by
one, whereas a boundary deletion leaves it unchanged.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Twin

variable {h r n k : ℕ} {p x : ℂ}

def step (k : ℕ) := (k+1)/2+1

def slots (h k : ℕ) (p : ℂ) :=
  if k%4 = 0 then outer h p else if k%4 = 3 then innerPoints (config h p) else ∅

open scoped Classical in
def punctured (n k : ℕ) :=
  let p := pole (n-1) (step k)
  (slots (n-1) k p).image (deletion (n-1) p)

theorem step_admissible (hn : 4*k+7 < n) (ho : Odd n) (hk : k%4 = 0 ∨ k%4 = 3) :
    Admissible (n-1) (step k) := by
  rw [Nat.odd_iff] at ho
  unfold step
  exact ⟨⟨by omega,by omega⟩,Nat.even_iff.mpr (by omega),Nat.odd_iff.mpr (by omega),
    fun h => by omega⟩

theorem Valid.slot (v : Valid h p) (hx : x ∈ slots h k p) :
    (k%4 = 0 ∨ k%4 = 3) ∧ x ∈ roots h := by
  unfold slots at hx
  split at hx
  next e => exact ⟨Or.inl e,(mem_sdiff.mp hx).1⟩
  split at hx
  next e => exact ⟨Or.inr e,v.inner_sub hx⟩
  simp at hx

theorem Valid.erase_normal (v : Valid h p) (hh : 7 ≤ h) (hx : x ∈ roots h) :
    ∃ r, Admissible h r ∧ ∃ y ∈ roots h,
      deletion h p x = deletion h (pole h r) y ∧
      (innerPoints ((config h p).erase x)).card =
        ((innerPoints (config h (pole h r))).erase y).card := by
  obtain ⟨r,a,F,hF⟩ := v.canonical
  have hf := pole_iso (sub (p := p) (h := h)) (by rwa [card_roots v.pos])
    (fun _ ht => roots_unit v.pos ht) a.valid.shape hF
  have hu : ‖F x‖ = 1 := (hf.norm x).trans (roots_unit v.pos hx)
  have hy := mem_image_of_mem F (sub (p := p) hx)
  rw [hF,mem] at hy
  have hr : F x ∈ roots h := by
    rcases hy with e|e|e
    · rw [e,norm_neg] at hu;exact (a.valid.off hu).elim
    · rw [e] at hu;exact (a.valid.off hu).elim
    exact e
  have he : ((config h p).erase x).image F = (config h (pole h r)).erase (F x) := by
    rw [image_erase F.injective,hF]
  exact ⟨r,a,F x,hr,affineClass_eq_iff.mpr ⟨F,he⟩,by rw [←card_inner_image F,he,a.valid.erase_eq hr]⟩

theorem Admissible.slot_of_size (a : Admissible h r) (hx : x ∈ roots h)
    (hk : ((innerPoints (config h (pole h r))).erase x).card = k) :
    r = step k ∧ x ∈ slots h k (pole h r) := by
  have ho := Nat.odd_iff.mp a.odd
  have ht := a.start
  unfold slots step
  by_cases hi : x ∈ innerPoints (config h (pole h r))
  · have hc := card_pos.mpr ⟨x,hi⟩
    rw [card_erase_of_mem hi,a.inner a.valid] at hk
    rw [a.inner a.valid] at hc
    exact ⟨by omega,by rw [ite_eq_right (by omega),ite_eq_left (by omega)];exact hi⟩
  rw [erase_eq_of_notMem hi,a.inner a.valid] at hk
  exact ⟨by omega,by rw [ite_eq_left (by omega)];exact mem_sdiff.mpr ⟨hx,hi⟩⟩

theorem Valid.in_punctured (v : Valid h p) (hn : 8 ≤ n) (hx : x ∈ roots h)
    (hc : ((config h p).erase x).card = n)
    (hk : (innerPoints ((config h p).erase x)).card = k) :
    deletion h p x ∈ punctured n k := by
  classical
  rw [card_erase_of_mem (sub hx),v.card] at hc
  obtain ⟨r,a,y,hy,he,hk'⟩ := v.erase_normal (by omega) hx
  obtain ⟨hr,hy'⟩ := a.slot_of_size hy (hk'.symm.trans hk)
  rw [punctured,show n-1 = h by omega,←hr]
  exact mem_image.mpr ⟨y,hy',he.symm⟩

theorem Admissible.slot_size (a : Admissible h (step k))
    (hx : x ∈ slots h k (pole h (step k))) :
    (innerPoints ((config h (pole h (step k))).erase x)).card = k := by
  rw [a.valid.erase_eq (a.valid.slot hx).2]
  unfold slots at hx
  split at hx
  · rw [erase_eq_of_notMem (mem_sdiff.mp hx).2,a.inner a.valid];unfold step;omega
  split at hx
  · rw [card_erase_of_mem hx,a.inner a.valid];unfold step;omega
  simp at hx

theorem slot_mod (hx : x ∈ slots h k p) : k%4 = 0 ∨ k%4 = 3 := by
  by_contra! e
  simp [slots,e.1,e.2] at hx

theorem punctured_sub (hn : 4*k+7 < n) (ho : Odd n) :
    (↑(punctured n k) : Set (Set (Finset ℂ))) ⊆ multiClasses n k (2*n-4) := by
  classical
  intro A hA
  unfold punctured at hA
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
  have a := step_admissible hn ho (slot_mod hx)
  have v := a.valid
  have hu := (v.slot hx).2
  have hc := card_erase_of_mem (sub (p := pole (n-1) (step k)) hu)
  rw [v.card] at hc
  have hm := v.after_delete (by omega) hu
  exact ⟨_,v.general.mono (erase_subset x _),by omega,a.slot_size hx,by omega,rfl⟩


theorem plain_not_mem (hn : 4*k+37 < n) (ho : Odd n) :
    affineClass (Solo.plain n k) ∉ punctured n k := by
  classical
  intro hA
  unfold punctured at hA
  obtain ⟨x,hx,he⟩ := mem_image.mp hA
  have a := step_admissible (by omega : 4*k+7 < n) ho (slot_mod hx)
  exact a.valid.not_solo (by omega) (a.valid.slot hx).2 (d := n-1) (by omega) he

def puncturedCount (n k : ℕ) :=
  if k%4 = 0 then (n-1-k + (if (n-1)%4 = 2 then 2 else 0))/4
  else if k%4 = 3 then (k+1)/4 else 0

theorem punctured_card (hn : 4*k+37 < n) (ho : Odd n) :
    (punctured n k).card = puncturedCount n k := by
  classical
  by_cases h₀ : k%4 = 0
  · have a := step_admissible (by omega : 4*k+7 < n) ho (Or.inl h₀)
    have hc := a.outside_count (by omega)
    rw [show 2*(step k-1) = k by unfold step;omega] at hc
    simp only [puncturedCount,punctured,slots,ite_eq_left h₀]
    rw [←hc,Nat.mul_div_cancel_left _ (by decide)]
  by_cases h₃ : k%4 = 3
  · have a := step_admissible (by omega : 4*k+7 < n) ho (Or.inr h₃)
    have hc := a.inside_count (by omega)
    rw [show 2*(step k-1) = k+1 by unfold step;omega] at hc
    simp only [puncturedCount,punctured,slots,ite_eq_right h₀,ite_eq_left h₃]
    rw [←hc,Nat.mul_div_cancel_left _ (by decide)]
  simp [puncturedCount,punctured,slots,h₀,h₃]

end Twin

end Directions
