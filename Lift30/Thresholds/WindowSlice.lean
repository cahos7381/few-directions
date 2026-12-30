/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.WindowFan

/-!
# A filled interval between parallel exchanges
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.SpanCount

open Wiring Wiring.Sectors Observers Rank.Projection
variable {P X A Y U V W : Finset ℂ} {x y z p q : ℂ}
  {B D i j t r s K H L M k u : ℕ} {e f : ℂ × ℂ} {G : Finset (ℂ × ℂ)}

theorem Pair.start (h : Pair P i j e) (hp : Clean P) (he : tick P e.1 e.2 = t) :
    place P t e.1 < place P t e.2 ∧ place P (t+1) e.2 < place P (t+1) e.1 :=
  (meets_iff hp h.left h.right (Nat.le_succ t)).mp ⟨h.cross.1,by omega,by omega⟩

theorem Pair.no_gap (h : Pair P i j e) (hp : Clean P) (he : tick P e.1 e.2 = t)
    (hz : z ∈ P) (hl : place P t e.1 < place P t z) : place P t e.2 ≤ place P t z := by
  have ht := h.cross.2
  rw [he] at ht
  by_contra! hh
  rcases lt_or_ge (place P (t+1) z) (place P (t+1) e.1) with h'|h'
  · have h₁ := ((meets_iff hp h.left hz (Nat.le_succ t)).mpr ⟨hl,h'⟩)
    have h₂ := h₁.2
    have h₃ := h.first.unique hp ht.1 ht.2 (h.edge he) ⟨h.left,hz,(link h₁).1,by omega⟩
    exact hh.ne (congrArg _ h₃.symm)
  have h₁ := (meets_iff hp hz h.right (Nat.le_succ t)).mpr
    ⟨hh,(h.start hp he).2.trans_le h'⟩
  have h₂ := h₁.2
  have h₃ := h.second.unique hp ht.1 ht.2 (h.edge he).flip
    (Edge.flip ⟨hz,h.right,(link h₁).1,by omega⟩)
  exact hl.ne (congrArg _ h₃)

theorem interval_span (hp : Clean P) (t : ℕ) (U V : Finset ℂ) :
    ∃ α, Set.InjOn (level α) ↑P ∧ Span P (inside P U V t) α := by
  obtain ⟨α,h⟩ := Ungar.sep.ordered hp.sep t
  have he (x) (hx : x ∈ P) (y) (hy : y ∈ P) (hl : level α x ≤ level α y) :
      place P t x ≤ place P t y :=
    le_of_not_gt fun hh => hl.not_gt ((h y hy x hx).mp ((order hp hy hx).mp hh))
  refine ⟨α,?_,filter_subset ..,?_⟩
  · intro x hx y hy hh
    exact order_inj hp t hx hy ((he _ hx _ hy hh.le).antisymm (he _ hy _ hx hh.ge))
  intro x hx y hy z hz h₁ h₂
  obtain ⟨hx,hx₁,_⟩ := mem_filter.mp hx
  obtain ⟨hy,_,hy₂⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hz,fun _ ha => (hx₁ _ ha).trans_le (he _ hx _ hz h₁),
    fun _ hb => (he _ hz _ hy h₂).trans_lt (hy₂ _ hb)⟩

theorem interval_hull (hp : Clean P) (ha : U ⊆ P) (hb : V ⊆ P)
    (hc : ∀ x ∈ U, ∀ y ∈ V, meeting P i j x y) (hit : i ≤ t) (htj : t ≤ j) :
    inside P U V t ⊆ hull P U V i j := by
  intro z hz
  obtain ⟨hz,hl,hr⟩ := mem_filter.mp hz
  by_cases hh : ∀ x ∈ U, place P j z < place P j x
  · apply mem_union_right _
    refine mem_filter.mpr ⟨hz,?_⟩
    intro x hx
    obtain ⟨hs,h₁,h₂⟩ := (meets_iff hp (ha hx) hz htj).mpr ⟨hl _ hx,hh _ hx⟩
    exact ⟨hs,hit.trans h₁,h₂⟩
  push Not at hh
  obtain ⟨x,hx,hx'⟩ := hh
  apply mem_union_left _
  refine mem_filter.mpr ⟨hz,?_⟩
  intro y hy
  have he := ((meets_iff hp (ha hx) (hb hy) (hit.trans htj)).mp (hc _ hx _ hy)).2
  obtain ⟨hs,h₁,h₂⟩ := (meets_iff hp hz (hb hy) htj).mpr ⟨hr _ hy,he.trans_le hx'⟩
  exact ⟨hs,hit.trans h₁,h₂⟩

structure Team (P : Finset ℂ) (i j : ℕ) (U V : Finset ℂ) : Prop where
  left : U ⊆ P
  right : V ⊆ P
  cross : ∀ x ∈ U, ∀ y ∈ V, meeting P i j x y
  clear_left : ∀ x ∈ U, Clear P i j x
  clear_right : ∀ y ∈ V, Clear P i j y

structure Group (P : Finset ℂ) (i j t : ℕ) (G : Finset (ℂ × ℂ)) : Prop where
  pairs : ∀ e ∈ G, Pair P i j e
  time : ∀ e ∈ G, tick P e.1 e.2 = t
  cross : ∀ e ∈ G, ∀ f ∈ G, meeting P i j e.1 f.2

theorem Group.fi (h : Group P i j t G) (hp : Clean P) :
    Set.InjOn (Prod.fst : ℂ × ℂ → ℂ) ↑G :=
  fun e he f hf => (h.pairs _ he).fst_inj (h.pairs _ hf) hp (h.time e he) (h.time f hf)

theorem Group.si (h : Group P i j t G) (hp : Clean P) :
    Set.InjOn (Prod.snd : ℂ × ℂ → ℂ) ↑G :=
  fun e he f hf => (h.pairs _ he).snd_inj (h.pairs _ hf) hp (h.time e he) (h.time f hf)

theorem Group.teams (h : Group P i j t G) {S T : Finset (ℂ × ℂ)} (hs : S ⊆ G) (ht : T ⊆ G) :
    Team P i j (S.image Prod.fst) (T.image Prod.snd) := by
  refine ⟨image_subset_iff.mpr (fun _ he => (h.pairs _ (hs he)).left),
    image_subset_iff.mpr (fun _ he => (h.pairs _ (ht he)).right),?_,?_,?_⟩
  · intro x hx y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
    exact h.cross _ (hs he) _ (ht hf)
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (h.pairs _ (hs he)).first
  intro y hy
  obtain ⟨e,he,rfl⟩ := mem_image.mp hy
  exact (h.pairs _ (ht he)).second

end Directions.BandGap.Lift.SpanCount
