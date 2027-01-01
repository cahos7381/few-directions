/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Geometry.BlocksLower
public import Mixed31.Simplex.MixedSharpUpper
public import Mixed31.Entropy.MixedFrames
public import Toric31.Volume.TVSupports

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

theorem simplex (d : ℕ) (hp : 0<ρ) {D : ℝ} (hD : 0 ≤ D)
    (ha : a < ρ*((d:ℝ)+1)^(d+1)/(d+1).factorial) :
    ∀ᶠ k : ℕ in atTop, ∀ {A : Finset ℂ} {e : ℕ}, A.card=k →
      (∀ m : ℕ, 0<m → Nonempty
        (Label.Blocks.Certificate (Toric.Spike.standard (d+1)) A e m D ρ)) →
        a < ((e:ℝ)/k)^(d+1) * log k := by
  have hg : Tendsto (fun n : ℕ => ((n • Toric.Spike.standard (d+1)).card:ℝ)/(n:ℝ)^(d+1))
      atTop (𝓝 (1/((d+1).factorial:ℝ))) := by
    simp only [Toric.Spike.count]
    exact Toric.Spike.choose_norm _
  apply Label.Blocks.lower (by omega) hp hD Toric.Spike.zero
    (Toric.Volume.std_generates (Subset.refl _)) (by positivity) hg
  push_cast
  exact ha.trans_eq (by ring)

theorem density (hr : 0 < r) (hb : 2 ≤ b) : 0 < (r:ℝ)*log b := by
  have h : (1:ℝ)<b := by exact_mod_cast (show 1<b by omega)
  exact mul_pos (by positivity) (log_pos h)

theorem lattice_lower (hr : 0 < r) (hb : 2 ≤ b) (C L : ℕ)
    (h₀ : 0 ∈ B) (hgen : AddSubgroup.closure (B : Set (Grid (d+1))) = ⊤)
    (hκ : 0 < κ)
    (hg : Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^(d+1)) atTop (𝓝 κ))
    (ha : a < r*log b*((d:ℝ)+1)^(d+1)*κ) :
    ∀ᶠ k : ℕ in atTop, ∀ {q : Fin d → ℂ} {v : Fin r → ℂ} {A : Finset ℂ} {e : ℕ},
      A.card=k → LatticeFrame B b q v A C L e → a < ((e:ℝ)/k)^(d+1)*log k := by
  obtain ⟨D,hD,hc⟩ := lattice_certificates d r C L hb
  filter_upwards [Label.Blocks.lower (by omega) (density hr hb) hD.le h₀ hgen hκ hg
    (by push_cast; exact ha)] with k hk q v A e hA h
  exact hk hA (hc h)

theorem lower (d : ℕ) (hr : 0 < r) (hb : 2 ≤ b) (C : ℕ)
    (ha : a < MixedSharp.rate d r b) :
    ∀ᶠ k : ℕ in atTop, ∀ {q : Fin d → ℂ} {v : Fin r → ℂ} {A : Finset ℂ} {e : ℕ},
      A.card=k → Frame b q v A C e → a < ((e:ℝ)/k)^(d+1)*log k := by
  obtain ⟨D,hD,hc⟩ := certificates d r C hb
  have he := ha.trans_eq (show MixedSharp.rate d r b =
      r*log b*((d:ℝ)+1)^(d+1)/(d+1).factorial by
    unfold MixedSharp.rate MixedSharp.coefficient
    push_cast
    ring)
  filter_upwards [simplex d (density hr hb) hD.le he] with k hk q v A e hA h
  exact hk hA (hc h)


end Mixed

end ComplexGap

end Directions.Critical
