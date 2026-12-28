module

public import Directions.NearMinimum.WireEdge

/-!
# Ranks on a projection with arbitrary collinearities
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Ungar

open scoped Classical
open Wiring Grid
variable {P A B V U : Finset ℂ} {x y z p q a b c : ℂ} {t u d : ℝ}
  {m n k i j l r s h : ℕ} {f g : ℂ → ℕ} {E : Finset ℕ}

/-- The only genericity condition used during the sweep. -/
def sep (P : Finset ℂ) := Set.InjOn Complex.re (P : Set ℂ)

def slot (P : Finset ℂ) (i : ℕ) (x : ℂ) := (Wiring.lower P i x).card

/-- An ordering of a point set, indexed from zero. -/
structure Board (P : Finset ℂ) (f : ℂ → ℕ) : Prop where
  bound : ∀ x∈P, f x < P.card
  inj : Set.InjOn f (P : Set ℂ)

theorem Board.all (hf : Board P f) : P.image f = range P.card :=
  eq_of_subset_of_card_le (image_subset_iff.mpr fun x hx => mem_range.mpr (hf.bound x hx))
    (by rw [card_image_of_injOn hf.inj,card_range])

theorem Board.get (hf : Board P f) (hr : r < P.card) : ∃ x∈P, f x = r :=
  mem_image.mp (hf.all.symm ▸ mem_range.mpr hr : r ∈ P.image f)

theorem Board.sub (hf : Board P f) (ha : A ⊆ P) (hs : ∀ x∈A, f x ∈ E) :
    A.card ≤ E.card := by
  have hh := card_le_card (image_subset_iff.mpr hs)
  rwa [card_image_of_injOn (hf.inj.mono (coe_subset.mpr ha))] at hh

theorem sep.ne (hp : sep P) (hx : x∈P) (hy : y∈P) (hne : x ≠ y) : x.re ≠ y.re :=
  fun e => hne (hp hx hy e)

theorem sep.comp (hp : sep P) (hx : x∈P) (hy : y∈P) (hne : x ≠ y) (i : ℕ) :
    precedes P i x y ∨ precedes P i y x := by
  unfold precedes
  rw [tick_symm P y x]
  rcases lt_or_gt_of_ne (hp.ne hx hy hne) with h|h <;>
    rcases lt_or_ge (tick P x y) i with ht|ht <;> tauto

theorem sep.ordered (hp : sep P) (i : ℕ) :
    ∃ r, ∀ x∈P, ∀ y∈P, precedes P i x y ↔ level r x < level r y := by
  obtain ⟨r,hr⟩ := cut (slopeSet P) i
  refine ⟨r,fun x hx y hy => ?_⟩
  rcases eq_or_ne x y with rfl|hne
  · simp [precedes_irrefl]
  rcases lt_or_gt_of_ne (hp.ne hx hy hne) with h|h
  · exact (precedes_right h (hr _ (slope_mem hx hy h))).1
  exact (precedes_right h (hr _ (slope_mem hy hx h))).2

theorem sep.less (hp : sep P) (hx : x∈P) (hy : y∈P) (he : precedes P i x y) :
    slot P i x < slot P i y := by
  obtain ⟨r,hr⟩ := hp.ordered i
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨hz,hzx⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,(hr z hz y hy).mpr (((hr _ hz _ hx).mp hzx).trans ((hr _ hx _ hy).mp he))⟩
  intro hs
  exact precedes_irrefl P i x (mem_filter.mp (hs (mem_filter.mpr ⟨hx,he⟩))).2

theorem sep.iff (hp : sep P) (hx : x∈P) (hy : y∈P) :
    slot P i x < slot P i y ↔ precedes P i x y := by
  refine ⟨fun hh => ?_,hp.less hx hy⟩
  rcases hp.comp hx hy (ne_of_apply_ne (slot P i) hh.ne) i with h|h
  · exact h
  exact False.elim (hh.not_gt (hp.less hy hx h))

theorem sep.board (hp : sep P) (i : ℕ) : Board P (slot P i) := by
  constructor
  · intro x hx
    exact card_lt_card ⟨filter_subset ..,fun hs =>
      precedes_irrefl P i x (mem_filter.mp (hs hx)).2⟩
  intro x hx y hy he
  by_contra hne
  rcases hp.comp hx hy hne i with h|h
  · exact (hp.less hx hy h).ne he
  exact (hp.less hy hx h).ne he.symm

end Ungar

end Directions
