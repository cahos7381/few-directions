module

public import Addenda.Angles.AtlasRays

/-!
# Direction budgets are monotone under preservation of parallel pairs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Atlas

open scoped Classical
open Gauge Parcel
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}

open Filter
open scoped Topology
variable {α : Type} {F : Filter α} {w : α → ι → ℂ} {g : α → ι → ℂ}

def preserves (S : Finset ι) (x y u v : ι → ℂ) :=
  ∀ i∈S, ∀ j∈S, ∀ k∈S, ∀ l∈S, i≠j → k≠l →
    bracket x y i j k l = 0 → bracket u v i j k l = 0

theorem image_le {β γ : Type} [DecidableEq β] [DecidableEq γ] [Inhabited γ]
    {f : ι → β} {g : ι → γ} (h : ∀ i∈S, ∀ j∈S, f i=f j → g i=g j) :
    (S.image g).card ≤ (S.image f).card := by
  let r (a : β) := if he : a∈S.image f then g (mem_image.mp he).choose else default
  refine card_le_card_of_surjOn r ?_
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  have hf := mem_image_of_mem f hi
  refine ⟨f i,hf,?_⟩
  dsimp only [r]
  rw [dite_eq_left hf]
  obtain ⟨hk,he⟩ := (mem_image.mp hf).choose_spec
  exact h _ hk i hi he

theorem preserves.card (h : preserves S x y u v) (hv : separate S u v) :
    (rays S u v).card ≤ (rays S x y).card := by
  unfold rays
  apply image_le
  intro p hp q hq he
  obtain ⟨hi,hj,hn⟩ := edges_mem.mp hp
  obtain ⟨hk,hl,hn'⟩ := edges_mem.mp hq
  exact hv.complete hi hj hk hl hn hn'
    (h _ hi _ hj _ hk _ hl hn hn' (angle_sound he))

theorem preserves.trans {p q : ι → ℂ}
    (h : preserves S x y u v) (h' : preserves S u v p q) : preserves S x y p q :=
  fun i hi j hj k hk l hl hn hn' he =>
    h' i hi j hj k hk l hl hn hn' (h i hi j hj k hk l hl hn hn' he)

def shear (x y : ι → ℂ) (a : ℂ) (i : ι) := x i+a*y i

theorem shear_wedge (x y : ι → ℂ) (a : ℂ) (i j k : ι) :
    wedge (Atlas.shear x y a) y i j k = wedge x y i j k := by
  unfold wedge shear
  ring

theorem shear_bracket (x y : ι → ℂ) (a : ℂ) (i j k l : ι) :
    bracket (Atlas.shear x y a) y i j k l = bracket x y i j k l := by
  unfold bracket shear
  ring

theorem Proper.shear (h : Proper S x y) (a : ℂ) : Proper S (Atlas.shear x y a) y := by
  constructor
  · intro i hi j hj he he'
    exact h.sep i hi j hj (by simpa [Atlas.shear,he'] using he) he'
  · intro i hi j hj k hk hn hn' hn''
    rw [shear_wedge]
    exact h.gen i hi j hj k hk hn hn' hn''

theorem Proper.shear_card (h : Proper S x y) (a : ℂ) :
    (rays S (Atlas.shear x y a) y).card=(rays S x y).card := by
  have hf : preserves S x y (Atlas.shear x y a) y :=
    fun i _ j _ k _ l _ _ _ he => (shear_bracket x y a i j k l).trans he
  have hg : preserves S (Atlas.shear x y a) y x y :=
    fun i _ j _ k _ l _ _ _ he => (shear_bracket x y a i j k l).symm.trans he
  exact (hf.card (h.shear a).sep).antisymm (hg.card h.sep)

end Atlas

end Directions
