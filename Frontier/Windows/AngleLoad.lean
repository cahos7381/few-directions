/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleWaste

/-!
# Removing endpoints with many partners in a short angular window
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {E : Finset (ℂ × ℂ)} 

/-- The load counts all physical meetings, including on rich lines. -/
def load (P : Finset ℂ) (S : ℕ) (a : ℂ × ℕ) :=
  (P.offDiag.filter fun e => blockKey P S e = a).card

def busy (P : Finset ℂ) (S C : ℕ) :=
  (P ×ˢ bins (lines P).card S).filter fun a => C*S < load P S a

theorem busy_size (P : Finset ℂ) (S C : ℕ) :
    (busy P S C).card*(C*S) ≤ P.card^2 := by
  calc
    (busy P S C).card*(C*S) = ∑ _a ∈ busy P S C, C*S := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ a ∈ busy P S C, load P S a := sum_le_sum fun _ h => (mem_filter.mp h).2.le
    _ ≤ P.offDiag.card := by
      unfold load
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le ..
    _ ≤ P.card^2 := by
      rw [sq,←card_product]
      apply card_le_card
      intro e h
      obtain ⟨hx,hy,_⟩ := mem_offDiag.mp h
      exact mem_product.mpr ⟨hx,hy⟩

def Heavy (P : Finset ℂ) (S C : ℕ) (e : ℂ × ℂ) :=
  C*S < load P S (blockKey P S e)

theorem heavy_charge (hc : Rank.Projection.Clean P) (hs : 0 < S)
    (he : ∀ e ∈ E, Short P K e) (hb : ∀ e ∈ E, Heavy P S C e) :
    E.card*C ≤ K*P.card^2 := by
  have h (e) (h : e ∈ E) : blockKey P S e ∈ busy P S C :=
    mem_filter.mpr ⟨short_block (he e h) S,hb e h⟩
  calc
    E.card*C ≤ K*((busy P S C).card*S)*C := Nat.mul_le_mul_right _ (charge_block hc hs he h)
    _ = K*((busy P S C).card*(C*S)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (busy_size P S C)

theorem reverse_charge (hc : Rank.Projection.Clean P) (hs : 0 < S)
    (he : ∀ e ∈ E, Short P K e) (hb : ∀ e ∈ E, Heavy P S C e.swap) :
    E.card*C ≤ K*P.card^2 := by
  rw [←card_image_of_injective E Prod.swap_injective]
  apply heavy_charge hc hs
  · intro e h
    obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    exact (he f hf).swap
  intro e h
  obtain ⟨f,hf,rfl⟩ := mem_image.mp h
  exact hb f hf

def neighbors (P : Finset ℂ) (S k : ℕ) (x : ℂ) :=
  P.filter fun y => x ≠ y ∧ tick P x y / S = k

theorem neighbor_count (hx : x ∈ P) (S k : ℕ) :
    (neighbors P S k x).card ≤ load P S (x,k) := by
  apply card_le_card_of_injOn (fun y => (x,y))
  · intro y hy
    obtain ⟨hy,hn,hk⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hy,hn⟩,Prod.ext rfl hk⟩
  exact fun _ _ _ _ he => (Prod.mk.inj he).2

theorem not_heavy (hh : ¬Heavy P S C e) (hx : e.1 ∈ P) :
    (neighbors P S (tick P e.1 e.2/S) e.1).card ≤ C*S :=
  (neighbor_count hx _ _).trans (le_of_not_gt hh)

end Directions.BandGap.Lift.Angles
