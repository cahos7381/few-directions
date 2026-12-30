module

public import Addenda.Limits.ParcelBundles

/-!
# Limits with noncollinear support have no collisions below the threshold
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Parcel

open scoped Classical
open Gauge Polynomial
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}
  {p q : ℂ[X]}
open Filter
open scoped Topology
variable {α : Type} {F : Filter α} {w : α → ι → ℂ} {g : α → ι → ℂ}

theorem Approach.uniform (h : Approach S w x F) :
    ∀ᶠ a in F, ∀ A ⊆ S, holds A x → ∀ y : ι → ℂ, Clean A (w a) y →
      ∀ E, covers A (w a) y x E → A.card ≤ E.card+1 := by
  have he : ∀ᶠ a in F, ∀ A∈S.powerset, holds A x → ∀ y : ι → ℂ, Clean A (w a) y →
      ∀ E, covers A (w a) y x E → A.card ≤ E.card+1 := by
    rw [eventually_all_finset]
    intro A ha
    by_cases hh : holds A x
    · filter_upwards [(h.subset (mem_powerset.mp ha)).across hh] with _ h
      exact fun _ => h
    exact Eventually.of_forall fun _ h => False.elim (hh h)
  simpa only [mem_powerset] using he

theorem Approach.budget (h : Approach S w x F) (y : ι → ℂ) :
    ∀ᶠ a in F, ∀ v, Clean S (w a) v →
      capacity S x y (fun d => (bundle S x y (w a) v d).card+1) := by
  filter_upwards [h.uniform] with a ha
  intro v hv d _ t ht
  exact ha _ (row_sub ..) ht v (hv.subset (row_sub ..)) _ (bundle_covers S x y (w a) v d t)

theorem no_collision (hc : Chart S x y)
    (hx : follows S w x F) (hy : follows S g y F)
    (hp : ∀ᶠ a in F, Clean S (w a) (g a))
    (hm : ∃ᶠ a in F, 2*(dirs S (w a) (g a)).card+2 < 3*S.card) :
    Set.InjOn x ↑S := by
  have h : Approach S w x F := ⟨hx,hp.mono fun _ ha => ha.sep⟩
  obtain ⟨a,hs,h₁,h₂,h₃⟩ :=
    (hm.and_eventually (hp.and ((hx.respects hy).and (h.budget y)))).exists
  exact hc.grouped (h₃ _ h₁) h₂.disjoint (fun d _ => bundle_sub h₁.sep x y (g a) d) hs

theorem collision_cost (hc : Chart S x y)
    (hx : follows S w x F) (hy : follows S g y F)
    (hp : ∀ᶠ a in F, Clean S (w a) (g a))
    (hi : i∈S) (hj : j∈S) (hn : i≠j) (he : x i=x j) :
    ∀ᶠ a in F, 3*S.card ≤ 2*(dirs S (w a) (g a)).card+2 := by
  have hh : ¬∃ᶠ a in F, 2*(dirs S (w a) (g a)).card+2 < 3*S.card :=
    fun h => hn (no_collision hc hx hy hp h hi hj he)
  simpa only [not_frequently,not_lt] using hh

end Parcel

end Directions
