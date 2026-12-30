module

public import Lift30.Background.Rigidity.Escape28LanternEnergy

/-!
# Discarding the heavy part of a finite reading

The time of a crossing can be assigned to a cell using any function of
the limiting displacement. Rejecting a heavy cell costs at most its
true direction budget per observer, even in the presence of ties.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Escape28.Shift

variable {P : Finset ℂ} {R : ℂ → ℂ → Prop} {p : ℂ → ℂ} {K C : ℕ}

def lost (P : Finset ℂ) (p : ℂ → ℂ) (U : Finset ℂ) (x : ℂ) :=
  P.filter fun y => x ≠ y ∧ code (p y-p x) ∈ U

theorem lost_le (hp : General (P.image p)) (hi : Set.InjOn p ↑P) {x : ℂ} (hx : x ∈ P)
    (U : Finset ℂ) : (lost P p U x).card ≤ U.card := by
  apply card_le_card_of_injOn (fun y => code (p y-p x))
  · exact fun y h => (mem_filter.mp h).2.2
  intro y hy z hz h
  obtain ⟨hy,hy',_⟩ := mem_filter.mp hy
  obtain ⟨hz,hz',_⟩ := mem_filter.mp hz
  by_contra he
  have hu := (hi.ne_iff hx hy).mpr hy'
  have hv := (hi.ne_iff hx hz).mpr hz'
  exact hp _ (mem_image_of_mem p hx) _ (mem_image_of_mem p hy) _ (mem_image_of_mem p hz)
    hu hv ((hi.ne_iff hy hz).mpr he) ((collinear_iff_code hu hv).mpr h)

variable {ι : Type*} {I : Finset ι} {m : ι → ℕ} {c : ℂ → ι} {H : ι → Finset ℂ}

def tail (I : Finset ι) (m : ι → ℕ) (K : ℕ) :=
  ∑ i ∈ I.filter (fun i => K < m i), m i

def clip (m : ι → ℕ) (K : ℕ) (H : ι → Finset ℂ) (c : ℂ → ι) (w : ℂ) :=
  if m (c w) ≤ K then H (c w) else ∅

theorem clipped_waste (hp : General (P.image p)) (hi : Set.InjOn p ↑P)
    (hh : ∀ i, (H i).card ≤ m i)
    (hr : ∀ x ∈ P, ∀ y ∈ P, R x y → x ≠ y ∧ c (y-x) ∈ I ∧ code (p y-p x) ∈ H (c (y-x)))
    (K : ℕ) :
    waste P (accepts p (clip m K H c)) ≤ waste P R+P.card*tail I m K := by
  let U := (I.filter fun i => K < m i).biUnion H
  have hu : U.card ≤ tail I m K := card_biUnion_le.trans (sum_le_sum fun i _ => hh i)
  have h (x) (hx : x ∈ P) :
      (dissents P (accepts p (clip m K H c)) x).card ≤ (dissents P R x).card+tail I m K := by
    have hs : dissents P (accepts p (clip m K H c)) x ⊆ dissents P R x ∪ lost P p U x := by
      intro y hy
      obtain ⟨hy,ht⟩ := mem_filter.mp hy
      by_cases h₁ : R x y
      · obtain ⟨hn,hI,hH⟩ := hr x hx y hy h₁
        have hw : K < m (c (y-x)) := by
          by_contra! h₂
          exact ht ⟨hn,by simpa only [clip,ite_eq_left h₂] using hH⟩
        exact mem_union_right _ (mem_filter.mpr ⟨hy,hn,
          mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hI,hw⟩,hH⟩⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨hy,h₁⟩)
    exact ((card_le_card hs).trans (card_union_le ..)).trans
      (Nat.add_le_add_left ((lost_le hp hi hx _).trans hu) _)
  apply (sum_le_sum h).trans_eq
  rw [sum_add_distrib,sum_const,smul_eq_mul]
  rfl

theorem transfer (hp : General (P.image p)) (hi : Set.InjOn p ↑P)
    (hh : ∀ i, (H i).card ≤ m i)
    (hr : ∀ x ∈ P, ∀ y ∈ P, R x y → x ≠ y ∧ c (y-x) ∈ I ∧ code (p y-p x) ∈ H (c (y-x)))
    (hn : energyThreshold C K ≤ P.card)
    (hw : toll C*(waste P R+P.card*tail I m K) ≤ P.card^2) :
    C*Dilations.additive P < P.card^3 := by
  apply energy (G:=clip m K H c) hp hi _ hn
    ((Nat.mul_le_mul_left _ (clipped_waste hp hi hh hr K)).trans hw)
  intro w
  unfold clip
  split
  · exact (hh _).trans (by assumption)
  simp

end Directions.BandGap.Escape28.Shift
