/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankReverse

public import Lift30.Ranks.RankShift

/-!
# Recovering the reversal from the scale of each crossing triangle
-/

@[expose] public section
open Filter Function MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift.Rank

structure Diagram where
  rank : ℤ → ℤ → ℤ
  hit : ℤ → ℤ → ℤ
  bij : ∀ j, Bijective (rank j)
  order : ∀ {l r x y}, l ≤ r → x ≠ y →
    (Flip (rank l) (rank r) x y ↔ l ≤ hit x y ∧ hit x y < r)

namespace Diagram

variable {d : Diagram} {s : Scale} {H a b : ℕ} {x y z : ℤ}

/-- An exchange triangle cannot have a unique large time separation. -/
def Triangles (d : Diagram) (s : Scale) : Prop :=
  ∀ {x y z : ℤ}, x ≠ y → y ≠ z → x ≠ z → ∀ h,
    s.Linked h (d.hit x y) (d.hit y z) → s.Linked h (d.hit x y) (d.hit x z)

theorem hit_symm (d : Diagram) (hne : x ≠ y) : d.hit x y = d.hit y x := by
  have ht : Flip (d.rank (d.hit x y)) (d.rank (d.hit x y+1)) x y :=
    (d.order (by omega) hne).mpr ⟨le_rfl,by omega⟩
  have hu := (d.order (by omega) hne.symm).mp ht.symm
  omega

theorem Triangles.cliques (ht : d.Triangles s) (hc : s.Block H a b) (hn : 1 < a+b) :
    Cliques (d.rank (-(a:ℤ))) (d.rank b) := by
  have hle : -(a:ℤ) ≤ (b:ℤ) := by omega
  obtain ⟨h,he⟩ := hc.component hn
  intro x y z hxy hyz hxz
  have h₁ := (he _).mp ((d.order hle hxy.ne).mp hxy)
  have h₂ := (he _).mp ((d.order hle hyz.ne).mp hyz)
  exact (d.order hle hxz).mpr ((he _).mpr
    (h₁.trans (ht hxy.ne hyz.ne hxz h (h₁.symm.trans h₂))))

theorem Triangles.reverse (ht : d.Triangles s) (hc : s.Block H a b)
    (hn : 1 < a+b) (hne : x ≠ y) (hit : Scale.InBlock a b (d.hit x y)) :
    d.rank (-(a:ℤ)) x - d.rank (-(a:ℤ)) y = -(d.rank b x - d.rank b y) :=
  (ht.cliques hc hn).distance (d.bij _) (d.bij _) ((d.order (by omega) hne).mpr hit)

def Drifts (d : Diagram) (v : ℤ → ℝ) : Prop :=
  ∀ i, Drift (fun j => d.rank j i) (v i)

theorem Triangles.reverses (ht : d.Triangles s) (h : s.NoRays)
    {v : ℤ → ℝ} (hd : d.Drifts v) (hv : v x ≠ v y) :
    Reverses s.left s.right := by
  refine ⟨h.growth.1,h.growth.2,_,_,_,_,hd x,hd y,hv,?_⟩
  filter_upwards [h.covers (d.hit x y)] with H hh
  exact ht.reverse (s.root H) hh.2 (ne_of_apply_ne v hv) hh.1

end Diagram

theorem no_bounded_scales {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {T : Ω → Ω} {U : Set Ω} {S : Ω → Scale}
    (ht : MeasurePreserving T μ μ) (hU : MeasurableSet U) (h : Scale.Observable S)
    (hs : ∀ᵐ ω ∂μ, ω ∈ U → T ω ∈ U ∧ (S ω).Next (S (T ω)))
    (hd : ∀ᵐ ω ∂μ, ω ∈ U → (S ω).NoRays ∧
      ∃ (d : Diagram) (v : ℤ → ℝ), d.Triangles (S ω) ∧ d.Drifts v ∧ v 0 ≠ v 1) :
    μ U = 0 := by
  apply Scale.null_of_reversals ht hU h hs
  filter_upwards [hd] with ω hw hu
  obtain ⟨hr,d,v,hh,hv,hne⟩ := hw hu
  exact hh.reverses hr hv hne

end Directions.BandGap.Lift.Rank
