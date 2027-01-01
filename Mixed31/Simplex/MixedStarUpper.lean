/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Geometry.MixedMinimum

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Mixed

open Real Label
open scoped Pointwise Topology
variable {d r b k e C L : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}
  {B : Finset (Grid (d+1))} {A : Finset ℂ} {a κ ρ : ℝ}

open Two
variable {u x : ℂ} {S : Finset Chart} {W : Finset ℂ} {w : ℕ}

def units (hu : u ≠ 0) (hq : ∀ i,q i ≠ 0) : Fin (d+1) → ℂˣ :=
  Fin.cons (Units.mk0 u hu) (fun i => Units.mk0 (q i) (hq i))

@[simp] theorem units_zero (hu : u ≠ 0) (hq : ∀ i,q i ≠ 0) :
    (units hu hq 0:ℂ) = u := by simp [units]

@[simp] theorem units_succ (hu : u ≠ 0) (hq : ∀ i,q i ≠ 0) (i : Fin d) :
    (units hu hq i.succ:ℂ) = q i := by simp [units]

theorem allowed (hu : u ≠ 0) (hq : ∀ i,q i ≠ 0) (v : Fin r → ℂ) :
    Wulff.Allowed (star u q v) (units hu hq) := by
  intro g hg
  rcases mem_union.mp hg with h|h
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact .inl rfl
  rcases mem_insert.mp h with rfl|hh
  · exact .inr ⟨0,by simp⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp hh
  exact .inr ⟨i.succ,by simp⟩

theorem offsets (u : ℂ) (q : Fin d → ℂ) (v : Fin r → ℂ) :
    ∀ g∈star u q v, g.2=0 ∨ ∃ i,g.2=v i := by
  intro g hg
  rcases mem_union.mp hg with h|h
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact .inr ⟨i,rfl⟩
  rcases mem_insert.mp h with rfl|hh
  · exact .inl rfl
  obtain ⟨i,_,rfl⟩ := mem_image.mp hh
  exact .inl rfl

theorem star_upper (d r w : ℕ) (hb : 2 ≤ b) (ha : MixedSharp.rate d r b < a) :
    ∀ᶠ k : ℕ in atTop, ∀ {q : Fin d → ℂ} (v : Fin r → ℂ) {W : Finset ℂ},
      (∀ i,q i ≠ 0) → W.card≤w → ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
        score (d+1) k (joint (star b q v) A).card < a := by
  have hu : (b:ℂ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  filter_upwards [MixedSharp.uniform d r b 1 0 (r+(d+1)) w (by omega) le_rfl ha]
    with k hk q v W hq hw
  obtain ⟨D,hc,hm⟩ := MixedSharp.translated v (units hu hq) _ (offsets b q v)
  exact hk _ (units_zero hu hq) _ (star_card b q v) (allowed hu hq v) D hc hm W hw


end Mixed

end ComplexGap

end Directions.Critical
