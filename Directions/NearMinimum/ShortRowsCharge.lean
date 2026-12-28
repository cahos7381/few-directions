module

public import Directions.NearMinimum.ShortRowsHost

/-!
# An exterior observer leaves at most two rows uncharged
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
namespace Narrow
variable (c₀ : Narrow P I T s)
include c₀

theorem excess (h : Hub P X I T s) (hp : p ∈ P \ X) (hi : i ∈ I) :
    column (I \ twins I T i) T p ⊆ colors P I T \ base P (T i) ∧
    (column (I \ twins I T i) T p).card=(I \ twins I T i).card := by
  have hn (j) (hj : j ∈ I) : p ∉ (T j).pts := fun h' =>
    (mem_sdiff.mp hp).2 (h.vertices j hj h')
  have hy := (mem_sdiff.mp hp).1
  constructor
  · intro w hw
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    obtain ⟨hj,ht⟩ := mem_sdiff.mp hj
    refine mem_sdiff.mpr ⟨in_colors hj hy (hn j hj),?_⟩
    intro hh
    have he : sides (T j) ≠ sides (T i) := fun he => ht (mem_filter.mpr ⟨hj,he⟩)
    exact (mem_sdiff.mp hp).2 (h.shared j hj i hi he (mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨hy,hn j hj⟩,hh⟩))
  apply card_image_of_injOn
  intro j hj k hk
  have ha := (mem_sdiff.mp hj).1
  have hb := (mem_sdiff.mp hk).1
  exact c₀.fixed_observer ha hb hy (hn j ha) (hn k hb)

theorem shortage (h : Hub P X I T s) (hp : p ∈ P \ X) (hi : i ∈ I) :
    I.card ≤ (twins I T i).card+s := by
  obtain ⟨hs,he⟩ := c₀.excess h hp hi
  have ht := (card_le_card hs).trans (c₀.allowance hi)
  have hh := card_sdiff_add_card_eq_card (show twins I T i ⊆ I from filter_subset ..)
  omega

theorem bound (h : Hub P X I T s) (hp : p ∈ P \ X) (hr : 0<I.card) :
    I.card ≤ s+2 := by
  obtain ⟨i,hi⟩ := card_pos.mp hr
  have := c₀.shortage h hp hi
  have := c₀.twins_le hi
  omega

theorem all (hr : s+3≤I.card) : OnConic P := by
  obtain ⟨X,h⟩ := c₀.hub (by omega)
  have hu : P ⊆ X := by
    intro p hp
    by_contra hx
    have := c₀.bound h (mem_sdiff.mpr ⟨hp,hx⟩) (by omega)
    omega
  exact (Subset.antisymm hu h.full.sub).symm ▸ h.full.conic

end Narrow

end CompleteViews

end Directions
