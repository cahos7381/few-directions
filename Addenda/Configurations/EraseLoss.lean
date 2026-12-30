module

public import Addenda.Configurations.EraseRemoval

/-!
# The exact number of six-point conics lost at a vertex
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical
open Trim LinearBound

namespace Triple
namespace Deletion

variable {h i j k l n m d e f : ℕ} {z x y p u v w a b c t : ℂ}
variable {O A B X Y U : Finset ℂ} {S T : Finset (Finset ℂ)}

def loss (h e : ℕ) :=
  h/2 - 1 + (if e = 2 then 0 else 2*(h/4)-2) + residual h e

def result (h e : ℕ) := value h - loss h e

theorem incident (a b : ℕ) (ha : a+1 = b) : a.choose 2 + a = b.choose 2 := by
  rw [←ha,Nat.choose_succ_succ,Nat.choose_one_right,add_comm]

theorem paired_loss {a b : ℕ} (hb : 2 ≤ b) (ha : a + indicator e = b) :
    a.choose 2 + (if e = 2 then 0 else b-2) + indicator e = b.choose 2 := by
  simp only [indicator] at ha ⊢
  split
  next h =>
    rw [ite_eq_left h] at ha
    simp only [add_zero] at ha ⊢
    rw [ha]
  next h =>
    rw [ite_eq_right h] at ha
    rw [←incident _ _ ha,add_assoc,show b-2+1=a by omega]

variable (g : Grid O (roots h) u h) (hx : t ∈ roots h)
include g hx

theorem total_loss (hh : 8 ≤ h) :
    count (figure (roots h) u) 6 = count (figure ((roots h).erase t) u) 6 +
      loss h (scale (code u) t) := by
  have hu : Phase.UnitSet (roots h) := fun _ hx => roots_unit g.pos hx
  have h₁ : 7 ≤ ((roots h).erase t).card := by rw [card_erase_of_mem hx,card_roots g.pos];omega
  have hv : Phase.UnitSet ((roots h).erase t) := fun _ hx => hu _ (erase_subset _ _ hx)
  have hn : u ≠ 0 := fun h => g.pair.diff (by simp [h])
  have ht : General (figure (roots h) u) :=
    g.pair.gen.mono (insert_subset g.pair.right (insert_subset g.pair.left g.pair.sub))
  have hp : General (figure ((roots h).erase t) u) :=
    ht.mono (insert_subset_insert _ (insert_subset_insert _ (erase_subset ..)))
  have ha := (figure_pair hu ht hn g.pair.first).decompose g.large (figure_out hu g.pair.first)
  have hb := (figure_pair hv hp hn g.pair.first).decompose h₁ (figure_out hv g.pair.first)
  have h₂ := diam g hx
  have h₃ := drop_edge (roots h) (code u) t
  rw [edge_mark g hx,g.edges_full] at h₃
  have h₄ := drop_both (roots h) (code u) t
  rw [overlapped g hx] at h₄
  have h₅ := drop_rem (roots h) u t
  rw [exact_degree g hx] at h₅
  have h₆ := incident _ _ h₂
  have h₇ := paired_loss (by omega) h₃
  rw [g.diam_full,g.edges_full] at ha
  unfold loss
  omega

end Deletion
end Triple

end Trace

end Directions
