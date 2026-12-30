/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildRatio

/-!
# At most three triangles suffice to compare any particle to two fixed anchors
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
variable {d : Matrix} {v τ : ℤ → ℝ} {i j k l w e : ℤ} {X U t : Clock}

def Diverse (v : ℤ → ℝ) := ∀ i k, ∃ w, v w ≠ v i ∧ v w ≠ v k

theorem Flow.Three.diverse {Ω : Type*} {F : Flow Ω} {ω : Ω} (h : F.Three ω) :
    Diverse (F.speed ω) := by
  intro i k
  obtain ⟨j,l,hj,hl,he⟩ := h.other i
  by_cases hk : F.speed ω k = F.speed ω j
  · exact ⟨l,hl.symm,hk ▸ he.symm⟩
  exact ⟨j,hj.symm,Ne.symm hk⟩

structure Geometry (d : Matrix) (v τ : ℤ → ℝ) : Prop where
  distinct : Diverse v
  accurate : AccurateHits d v
  sparse : SparseHits d v τ
  supply : Supply d v τ

structure Realization (d : Matrix) (v τ : ℤ → ℝ) (t X U : Clock) (e : ℤ) : Prop where
  geometry : Geometry d v τ
  equation : Realizes d v t X U
  order : RankedX v X
  limit : Calibrates t e τ

namespace Geometry

theorem last_link (h : Geometry d v τ)
    (hik : v i ≠ v k) (hi : v w ≠ v i) (hk : v w ≠ v k)
    (hw : v w ≠ v l) (hl : v l ≠ v i) :
    ∃ j, Link d v τ i k j ∧ Link d v τ i j l := by
  obtain ⟨j,hj,hjl,he⟩ := h.supply hik hi hk hw _ (h.sparse l (d.hit l i))
  refine ⟨j,he,hl,hjl.symm,fun hh => hj ⟨hjl,?_⟩⟩
  rw [h.accurate.symm hjl]
  exact hh.symm

theorem reach (h : Geometry d v τ) (hik : v i ≠ v k) (hl : v l ≠ v i) :
    ∃ j, Link d v τ i k j ∧ (Link d v τ i j l ∨
      ∃ r, Link d v τ i j r ∧ Link d v τ i r l) := by
  obtain ⟨w,hi,hk⟩ := h.distinct i k
  by_cases hw : v w = v l
  · obtain ⟨j,_,_,he⟩ := h.supply hik hi hk hi ∅ Set.finite_empty
    obtain ⟨r,hr,hr'⟩ := h.last_link he.1.symm hik.symm he.2.1.symm (hw ▸ hk.symm : v k ≠ v l) hl
    exact ⟨j,he,.inr ⟨r,hr,hr'⟩⟩
  obtain ⟨j,hj,he⟩ := h.last_link hik hi hk hw hl
  exact ⟨j,hj,.inl he⟩

end Geometry

namespace Realization

theorem from_anchor (h : Realization d v τ t X U e) (hik : v i ≠ v k) (hl : v l ≠ v i) :
    Known X i k l := by
  obtain ⟨j,hj,ha⟩ := h.geometry.reach hik hl
  apply (hj.known hik h.equation h.order h.limit).extend _ (h.order.apart hj.1)
  rcases ha with h₁ | ⟨r,h₁,h₂⟩
  · exact h₁.known hj.1.symm h.equation h.order h.limit
  exact (h₁.known hj.1.symm h.equation h.order h.limit).extend
    (h₂.known h₁.1.symm h.equation h.order h.limit) (h.order.apart h₁.1)

theorem known (h : Realization d v τ t X U e) (hik : v i ≠ v k) (l : ℤ) :
    Known X i k l := by
  by_cases hi : v l = v i
  · exact (h.from_anchor hik.symm (hi ▸ hik : v l ≠ v k)).change (h.order.apart hik)
  exact h.from_anchor hik hi

end Realization

end Directions.BandGap.Lift.Rank.Wild
