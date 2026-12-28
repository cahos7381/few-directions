module

public import Directions.Margin.Sift27LocalList

/-!
# Parallel quadruples with a close neighbor on the second side
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a b c d u v w x y z : ℂ} {k t : ℝ}
variable {s : ℂ → ℂ} {x' y' z' : ℂ}
open Dilations
variable {E F : Finset (ℂ × ℂ)} {K D₀ : ℕ} {Q : Finset Five}
variable {f g h : ℂ → ℂ} {i j l : ℂ}
open Wiring.Sectors
variable {m : ℕ}

def parallelPairs (P : Finset ℂ) (Q : Finset Five) (s h : ℂ → ℂ) :=
  (P ×ˢ P).filter fun e =>
    Frame P (s e.1) e.1 e.2 (h e.2) ∧ Align (s e.1) e.1 e.2 (h e.2) ∧
    s e.1 + e.1 ≠ e.2 + h e.2 ∧ corners (s e.1) e.1 e.2 (h e.2) ∈ Q

theorem parallel_recorded (P : Finset ℂ) (Q : Finset Five) (s h : ℂ → ℂ) :
    Recorded P (parallelPairs P Q s h) s id h Q := by
  refine ⟨⟨filter_subset _ _,Or.inr (fun _ => rfl),?_,?_⟩,?_,?_⟩
  · exact fun he => (mem_filter.mp he).2.1
  · exact fun he => (mem_filter.mp he).2.2.1
  · exact fun he => (mem_filter.mp he).2.2.2.1
  · exact fun he => (mem_filter.mp he).2.2.2.2

def nearby (P : Finset ℂ) (Q : Finset Five) (s : ℂ → ℂ) (m : ℕ) :=
  ((range m) ×ˢ (range m)).biUnion fun j =>
    (parallelPairs P Q s (localPoint P m j.1)).image
      (fun e => (e.1,localPoint P m j.2 e.2))

theorem nearby_intro {r : ℝ} (hf : Frame P (s x) x w z) (hal : Align (s x) x w z)
    (hm : s x + x ≠ w + z) (hQ : corners (s x) x w z ∈ Q)
    (hy : y ∈ P) (hz : ‖z-w‖ ≤ r) (hyw : ‖y-w‖ ≤ r)
    (hcount : (P.filter fun u => ‖u-w‖ ≤ r).card ≤ m) :
    (x,y) ∈ nearby P Q s m := by
  obtain ⟨i,hi,hi'⟩ := local_of_disk hf.extra hz hcount
  obtain ⟨j,hj,hj'⟩ := local_of_disk hy hyw hcount
  refine mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,
    mem_image.mpr ⟨(x,w),?_,?_⟩⟩
  · refine mem_filter.mpr ⟨mem_product.mpr ⟨hf.move,hf.right⟩,?_⟩
    simpa only [hi'] using And.intro hf (And.intro hal (And.intro hm hQ))
  · exact Prod.ext rfl hj'

theorem nearby_card (hg : General P) (hp : 0 < P.card) (hm : (lines P).card ≤ 2*P.card)
    (hc : ¬Chief P 2) (hn : pairLimit K D₀ ≤ P.card) (hq : Q.card ≤ D₀ * P.card)
    (s : ℂ → ℂ) (m : ℕ) :
    K * (nearby P Q s m).card ≤ m^2 * P.card^2 := by
  unfold nearby
  apply le_trans (Nat.mul_le_mul_left _ card_biUnion_le)
  rw [mul_sum]
  have he : ((range m) ×ˢ (range m)).card = m^2 := by rw [card_product,card_range,sq]
  rw [← he]
  apply sum_le_card_nsmul
  intro i _
  exact (Nat.mul_le_mul_left _ card_image_le).trans
    ((parallel_recorded P Q s (localPoint P m i.1)).few hg hp hm hc hn hq).le

end Directions.BandGap.Sift
