/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichRare

/-!
# A short-edge exclusion bound at arbitrary multiple crossings
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

open _root_.Directions.BandGap.Lift.Incidence Filter Function
open Directions.LatticeGap

variable {P : Finset ℂ} {Q F : ℤ → ℂ} {g : ℤ → ℤ → ℤ}
  {S X U Y Z E : Finset ℤ} {K n L m N H C B J A : ℕ} {x a b d e i j : ℤ}
  {v u z τ c : ℤ → ℝ} {δ : ℝ}

def Reads (S : Finset ℤ) (Q F : ℤ → ℂ) (g : ℤ → ℤ → ℤ) :=
  ∀ ⦃i j⦄, i ∈ S → j ∈ S → i ≠ j → code (Q j-Q i) = F (g i j)

def block (g : ℤ → ℤ → ℤ) (S : Finset ℤ) (Q : ℤ → ℂ) (K : ℕ)
    (E : Finset ℤ) (x : ℤ) :=
  long S Q K x ∪ S.filter fun y => x ≠ y ∧ g x y ∈ E

theorem clean_edge (hi : Set.InjOn Q ↑S) (hx : x ∈ S) (hj : j ∈ S) (hne : x ≠ j)
    (hh : j ∉ block g S Q K E x) :
    shortEdge (S.image Q) K (Q x) (Q j) ∧ g x j ∉ E := by
  refine ⟨light_of_avoid hi hx hj hne (fun h => hh (mem_union_left _ h)),?_⟩
  exact fun h => hh (mem_union_right _ (mem_filter.mpr ⟨hj,hne,h⟩))

theorem short_count (hi : Set.InjOn Q ↑S) (hr : Reads S Q F g) (hx : x ∈ S)
    (E : Finset ℤ) (K : ℕ) :
    ((block g S Q K E x) \ (long S Q K x)).card ≤ K*E.card := by
  let U := (block g S Q K E x) \ (long S Q K x)
  have hu (y) (hy : y ∈ U) : y ∈ S ∧ x ≠ y ∧ g x y ∈ E ∧ y ∉ long S Q K x := by
    obtain ⟨hb,hl⟩ := mem_sdiff.mp hy
    obtain ⟨hy,hn,he⟩ := mem_filter.mp ((mem_union.mp hb).resolve_left hl)
    exact ⟨hy,hn,he,hl⟩
  apply card_le_mul_card_image_of_maps_to (f:=g x) (fun _ hy => (hu _ hy).2.2.1)
  intro t _
  let V := U.filter fun y => g x y = t
  change V.card ≤ K
  rcases V.eq_empty_or_nonempty with h|⟨y,hy⟩
  · simp [h]
  obtain ⟨hy,ht⟩ := mem_filter.mp hy
  obtain ⟨hy,hn,_,hl⟩ := hu _ hy
  have hs := light_of_avoid hi hx hy hn hl
  apply le_trans _ hs
  apply card_le_card_of_injOn Q
  · intro z hz
    obtain ⟨hz,ht'⟩ := mem_filter.mp hz
    obtain ⟨hz,hn',_,_⟩ := hu _ hz
    refine mem_filter.mpr ⟨mem_image_of_mem _ hz,?_⟩
    rw [hr hx hz hn',hr hx hy hn,ht,ht']
  intro z hz w hw
  exact hi (hu _ (mem_filter.mp hz).1).1 (hu _ (mem_filter.mp hw).1).1

theorem block_bound (hi : Set.InjOn Q ↑S) (hr : Reads S Q F g)
    (hx : x ∈ S) (hh : x ∉ rare S Q K m) (E : Finset ℤ) :
    (block g S Q K E x).card ≤ m+K*E.card := by
  have h₁ := short_count hi hr hx E K
  have h₂ : (long S Q K x).card < m :=
    lt_of_not_ge fun h => hh (mem_filter.mpr ⟨hx,h⟩)
  have h₃ : (block g S Q K E x).card ≤
      ((block g S Q K E x) \ (long S Q K x)).card + (long S Q K x).card :=
    card_le_card_sdiff_add_card
  omega

end Directions.BandGap.Lift.Rich
