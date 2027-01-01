/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Radial.RadialBasic
public import Odd31.Even.EvenPolygon

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Radial

/-! Reductions to representatives, and to one sign in a symmetric set. -/

open FamilyKey

variable {P Q : Finset ℂ} {x y : ℂ}

theorem Agree.zero (h : Agree P 0 0 x) (h₀ : (0:ℂ) ∈ P) : x = 0 := by
  by_contra hn
  have hi := Set.infinite_range_of_injective (smul_left_injective ℝ hn)
  apply hi
  apply (P.finite_toSet).subset
  rintro _ ⟨t,rfl⟩
  exact (h.scale t).mp (by rw [smul_zero];exact h₀)

theorem reduce (ho : Balanced P 0)
    (hc : ∀ x ∈ P, x ≠ 0 → ∃ y ∈ Q, pointOrbit P x = pointOrbit P y)
    (ht : ∀ x ∈ Q, ∀ y ∈ Q, Agree P 0 x y → pointOrbit P x = pointOrbit P y) :
    Separates P := by
  intro x hx y hy he
  by_cases h₁ : x = 0
  · subst x
    rw [he.zero ho.mem]
  by_cases h₂ : y = 0
  · subst y
    exact (h₁ (he.symm.zero ho.mem)).elim
  obtain ⟨u,hu,hu'⟩ := hc x hx h₁
  obtain ⟨v,hv,hv'⟩ := hc y hy h₂
  have huv := (from_orbit ho hx hu').symm.trans (he.trans (from_orbit ho hy hv'))
  exact hu'.trans ((ht u hu v hv huv).trans hv'.symm)

theorem marked (ho : Balanced P 0) (hl : MarkList P (insert 0 Q))
    (ht : ∀ x ∈ Q, ∀ y ∈ Q, Agree P 0 x y → x=y) :
    Separates P := by
  apply reduce (Q := Q) ho
  · intro x hx hn
    obtain ⟨y,hy,he⟩ := hl.cover x hx
    rcases mem_insert.mp hy with rfl|hy
    · exact (hn ((zero_unique ho).mp he.symm)).elim
    exact ⟨_,hy,he⟩
  exact fun x hx y hy h => congrArg (pointOrbit _) (ht x hx y hy h)

theorem doubled_reduce (Q : Finset ℂ)
    (ht : ∀ x ∈ Q, ∀ y ∈ Q, Agree (doubled Q) 0 x y →
       pointOrbit (doubled Q) x = pointOrbit (doubled Q) y) : Separates (doubled Q) := by
  refine reduce (balanced_neg (mem_insert_self ..) (fun _ hz => neg_doubled hz)) ?_ ht
  intro x hx hn
  rcases core_sign hx hn with hp|hp
  · exact ⟨_,hp,rfl⟩
  exact ⟨_,hp,(orbit_neg (central_doubled _) _).symm⟩

theorem polygon {s : ℕ} (hs : 2 ≤ s) : Separates (insert 0 (roots (2*s))) := by
  apply marked (FamilyKey.balanced (.polygon s hs)) (polygon_marks hs)
  intro x hx y hy _
  exact (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm

theorem symmetric_table {q : Atlas.Spec} (hq : q ∈ Atlas.specs) : Separates (Atlas.model q) := by
  intro x hx y hy he
  apply (Atlas.quartic_recognizes q hq x hx y hy).mpr
  rw [←area_zero,←area_zero]
  exact he.2

end Radial

end Directions.Critical
