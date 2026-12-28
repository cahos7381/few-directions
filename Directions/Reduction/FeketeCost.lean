module

public import Directions.Reduction.FeketeLift

/-!
# A sublinear deletion cost for a moving extremizer
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Fekete

open scoped Classical Topology Matrix
open Frost MaxVol Plex Filter MeasureTheory
variable {v x y z : ℂ} {w : ℂ → ℂ} {P A S : Finset ℂ} {l n : ℕ}

variable {ι : Type*} {L : Filter ι} {Q R I J : ι → Finset ℂ}
  {μ ν : Measure ℂ} {C α B : ℝ} {u : ι → ℂ} {a : ι → ℂ → ℂ}
  {f g : ι → ℂ → ℝ} {F G : ℂ → ℝ}


def Covers (n : ℕ) (v : ℂ) (w : ℂ → ℂ) (A S : Finset ℂ) (k : ℕ) :=
  ∃ t r : Finset ℂ, t.card+r.card = k ∧
    ∀ x∈S, x∉t → ∀ y∈A \ S, y∉r → ratio v w S x y ≤ 1 / (n:ℝ)^4

theorem covers_all (n : ℕ) (v : ℂ) (w : ℂ → ℂ) (A S : Finset ℂ) :
    ∃ k, Covers n v w A S k :=
  ⟨S.card,S,∅,by simp,fun _ hx he => (he hx).elim⟩

def cost (n : ℕ) (v : ℂ) (w : ℂ → ℂ) (A S : Finset ℂ) : ℕ :=
  Nat.find (covers_all n v w A S)

theorem cost_iff {ε : ℝ} :
    cost n v w A S ≤ ε*(n:ℝ) ↔ Screened n v w A S ε := by
  constructor
  · intro h
    obtain ⟨t,r,he,hr⟩ := Nat.find_spec (covers_all n v w A S)
    exact ⟨t,r,by rw [←Nat.cast_add,he];exact h,hr⟩
  · rintro ⟨t,r,he,hr⟩
    have hk : cost n v w A S ≤ t.card+r.card :=
      Nat.find_min' (covers_all n v w A S) ⟨t,r,rfl,hr⟩
    exact (Nat.cast_le.mpr hk).trans (by rwa [Nat.cast_add])

theorem lift_cost (hn : 3≤n) (ha : A.card≤n) (h : Chosen v w A S) (he : S.card=l)
    {D : ℝ} (hc : Control n v w S D) :
    ∃ Z : Matrix (Fin l) (Fin l) ℂ, Z.rank ≤ 2*cost n v w A S ∧ Entries Z (room D n) ∧
      score v w S / 2 ≤ ‖(hankelOn A v w l + Z).det‖ := by
  have hp : (n:ℝ)≠0 := by positivity
  have hx : (cost n v w A S:ℝ) ≤ cost n v w A S / (n:ℝ) * n := by rw [div_mul_cancel₀ _ hp]
  obtain ⟨Z,hz,hb,ho⟩ := lift hn ha h he hc (cost_iff.mp hx)
  rw [div_mul_cancel₀ _ hp] at hz
  exact ⟨Z,by exact_mod_cast hz,hb,ho⟩

theorem cost_limit (h : Cloud L Q I μ C α B)
    (hs : ∀ ε : ℝ, 0<ε → ∀ᶠ i in L, Screened (Q i).card (u i) (a i) (R i) (I i) ε) :
    Tendsto (fun i => cost (Q i).card (u i) (a i) (R i) (I i) / ((Q i).card:ℝ)) L
      (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hs (ε/2) (by positivity),h.card_pos] with i hi hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact lt_of_le_of_lt ((div_le_iff₀ hn).mpr (cost_iff.mpr hi)) (by linarith)

end Fekete

end Directions
