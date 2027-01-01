/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.KitBound
public import Power31.Injective.WildKits

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open _root_.Lift30
open Rich.Witness

namespace Bands
variable {L : ℝ} {d m n K : ℕ} {J : Finset ℤ}
  {a b : labels x L} {p q r : people x L} {P : Finset (people x L)}

variable {Z S : ℝ}

namespace Kit
variable {D : Kit x L} {n : ℕ}

variable {W : Set (labels x L)} {Y : Set (people x L)} {C : Fin 6 → Finset (people x L)}
  {i₀ i₁ i₂ : Fin 6} {f : Fin 6 → people x L}

variable {A U : people x L → ℝ} {c : labels x L → ℝ} {H R : ℝ}

variable {δ ε : ℝ}

theorem three (D : Kit x L) : ThreeTimes (whenAt x L) D.W := by
  have h := D.begins le_rfl
  obtain ⟨p,q,hp,hq,_,hu,hv⟩ := h.ref_pair
  obtain ⟨f,hf⟩ := select_good h (wider h) (h.out_aim hu) (h.out_aim hv) (h.out_aim hu)
    hp hq hp
  obtain ⟨a,ha,ea,_⟩ := hf.pairs 0 1 (by decide)
  obtain ⟨b,hb,eb,_⟩ := hf.pairs 0 2 (by decide)
  obtain ⟨e,he,ee,_⟩ := hf.pairs 1 2 (by decide)
  apply ThreeTimes.of_ne ha hb he
  · rw [←D.drawn.sec ea,←D.drawn.sec eb]
    exact hf.general 0 1 2 (by decide) (by decide) (by decide)
  · rw [←D.drawn.sec ea,←D.drawn.sec ee,secTime_symm _ _ (f 0) (f 1)]
    exact hf.general 1 0 2 (by decide) (by decide) (by decide)
  rw [←D.drawn.sec eb,←D.drawn.sec ee,secTime_symm _ _ (f 0) (f 2),
    secTime_symm _ _ (f 1) (f 2)]
  exact hf.general 2 0 1 (by decide) (by decide) (by decide)

theorem refutation (D : Kit x L) (hn : ¬Rigidity x L) :
    ∃ A U c, tangent x L A U c ∧ Nonquadratic (whenAt x L) c D.W := by
  by_contra hh
  apply hn
  intro A U c hd
  by_cases h : ∃ Q, ClockQuadratic Q ∧ ∀ k ∈ D.W, c k = Q (whenAt x L k)
  · obtain ⟨Q,⟨a,b,e,hQ⟩,hc⟩ := h
    exact ⟨a,b,e,D.extend_poly hd (fun k hk => (hc k hk.1).trans (hQ _))⟩
  exact (hh ⟨A,U,c,hd,h⟩).elim

theorem differs (D : Kit x L) (hn : ¬Rigidity x L) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ n : ℕ in atTop, ∃ A U c,
      D.Governed n R A U c ∧ D.Bound c n 1 ∧ WindowWitness (whenAt x L) c D.W n := by
  obtain ⟨A,U,c,hd,he⟩ := D.refutation hn
  obtain ⟨R,hR,hg⟩ := D.governed
  obtain ⟨r,hr⟩ := he.eventual D.three
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨R,hR,?_⟩
  filter_upwards [hg,ht.eventually (eventually_ge_atTop r)] with n hh h₀
  obtain ⟨ht,hn'⟩ := hr n h₀
  obtain ⟨Q,E,hf⟩ := quadratic_fit_exists (seed_finite D.drawn.toNormal _ _) ht hn'
  obtain ⟨A',U',hs⟩ := hd.fit D.edge_eq hf.polynomial E
  obtain ⟨a,b,hg'⟩ := hh A' U' _ hs hf.unit
  exact ⟨a,b,_,hg',hf.unit,hf.defeats⟩

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
