/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Scales.AngularGate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection Rank.Wild.Drawing
open scoped Pointwise

variable {P Z : Finset ℂ} {E : Finset (ℂ × ℂ)} {x y z u p : ℂ}
  {H S T k K q D L J b B : ℕ} {A F Λ α : ℝ}

def RatioAt (P : Finset ℂ) (x y : ℂ) (b H : ℕ) (A α : ℝ) : Prop :=
  ∃ u ∈ P, x ≠ u ∧ ∃ z ∈ P, Rich.combine (1-α) α (x,u) = z ∧
  (x ≠ z → tick P x z = tick P x u) ∧
  b ≤ length P (x,u) y ∧ length P (x,u) y ≤ H ∧
  (length P (x,u) y:ℝ) * reach x u ≤ A * reach x y ∧
  (length P (x,u) y:ℝ) * reach x z ≤ A * reach x y

def LineAt (P : Finset ℂ) (x y : ℂ) (k H : ℕ) (A : ℝ) : Prop :=
  ∃ u ∈ P, x ≠ u ∧ k^2 ≤ length P (x,u) y ∧ length P (x,u) y ≤ H ∧
  ∃ Z ⊆ P, u ∈ Z ∧ k ≤ Z.card ∧ ∀ z ∈ Z,
    x ≠ z ∧ tick P x z = tick P x u ∧
    (length P (x,u) y:ℝ) * reach x z ≤ A * k * reach x y

theorem Gate.ratios (hg : Gate P E H T S 1 A F) (hc : Rank.Projection.Clean P)
    (hE : E ⊆ P.offDiag) (hA : 1 ≤ A) (hb : 64*(A*F) ≤ (b:ℝ))
    (hr : ∀ e ∈ E, RatioAt P e.1 e.2 b H A α) :
    Pass (ratioTest α) P S T E := by
  rintro ⟨x,y⟩ he
  obtain ⟨u,hu,hn,z,hz,hz',ht,hb',hl,hu',hz''⟩ :=
    (show RatioAt P x y b H A α from hr _ he)
  refine ⟨u,hu,(Nat.mul_le_mul_right _ hl).trans hg.fits,?_⟩
  intro p hp hclose
  have hm : 64*(A*(↑(1:ℕ):ℝ)*F) ≤ (length P (x,u) y:ℝ) := by
    rw [Nat.cast_one,mul_one]
    exact hb.trans (by exact_mod_cast hb')
  have hx : x ∈ P := (mem_offDiag.mp (hE he)).1
  have hx' := sector_mem (p:=p) (t:=tick P p x) hx hg.positive
    (show Close S (tick P p x) (tick P p x) from ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩)
  have hu'' := hg.sector hc hE he hp hu hn hA hl hm hclose hu (fun _ => rfl)
    (by simpa using hu')
  have hz''' := hg.sector hc hE he hp hu hn hA hl hm hclose hz ht (by simpa using hz'')
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hx',hu''⟩,hz'.symm ▸ hz'''⟩

theorem Gate.lines (hg : Gate P E H T S k A F) (hc : Rank.Projection.Clean P)
    (hE : E ⊆ P.offDiag) (hA : 1 ≤ A) (hk : 64*(A*F) ≤ (k:ℝ))
    (hr : ∀ e ∈ E, LineAt P e.1 e.2 k H A) :
    Pass (lineTest k 1) P S T E := by
  rintro ⟨x,y⟩ he
  obtain ⟨u,hu,hn,hk',hl,Z,hZ,huZ,hZ',hh⟩ :=
    (show LineAt P x y k H A from hr _ he)
  have hx : x ∈ P := (mem_offDiag.mp (hE he)).1
  obtain ⟨w,hw,hnw,ht,hw',hwn⟩ := closest_on_ray hc hx hu hn
  have heq : length P (x,w) y = length P (x,u) y := by simp only [length,ht]
  refine ⟨w,hw,by rw [show (x,y).1 = x by rfl,show (x,y).2 = y by rfl,heq]; exact (Nat.mul_le_mul_right T hl).trans hg.fits,?_⟩
  intro p hp hclose
  change Close (length P (x,w) y*T) _ _ at hclose
  rw [heq] at hclose
  have hm : 64*(A*k*F) ≤ (length P (x,u) y:ℝ) := by
    calc
      _ = 64*(A*F)*k := by ring
      _ ≤ (k:ℝ)*k := mul_le_mul_of_nonneg_right hk (by positivity)
      _ ≤ _ := by rw [←pow_two]; exact_mod_cast hk'
  let Q := Angles.sector P S p (tick P p x/S)
  have hx' : x ∈ Q := sector_mem hx hg.positive ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩
  have hwQ : w ∈ Q := hg.sector hc hE he hp hu hn hA hl hm hclose hw (fun _ => ht)
    ((mul_le_mul_of_nonneg_left hw' (by positivity)).trans (hh u huZ).2.2)
  have hsub : Z ⊆ ray Q x (code (w-x)) := by
    intro z hz
    obtain ⟨hne,ht',hs⟩ := hh z hz
    have hzQ := hg.sector hc hE he hp hu hn hA hl hm hclose (hZ hz) (fun _ => ht') hs
    exact mem_filter.mpr ⟨hzQ,hne,by rw [tick_wrap hc hx (hZ hz) hne,
      tick_wrap hc hx hw hnw,ht,ht']⟩
  have hQP : Q ⊆ P := filter_subset ..
  refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx',hwQ,hnw⟩,hZ'.trans (card_le_card hsub),
    mem_filter.mpr ⟨mem_filter.mpr ⟨hwQ,hnw,rfl⟩,?_⟩⟩
  exact (card_le_card (filter_subset_filter _ (filter_subset_filter _ hQP))).trans
    (mem_filter.mp hwn).2

end Directions.BandGap.Lift.Angles
