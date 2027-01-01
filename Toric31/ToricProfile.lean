/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.ToricIntegral
public import Facets31.FreeSpectrum

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric

open Label
variable {L : Finset ℂ} {d f : ℕ} {q : Fin d → ℂ} {B : Finset (Grid d)}


open Fibres Levels
variable {T : Finset Point} {p z w : Point} {A : Finset ℂ}
variable {k r : ℕ} {v : Fin r → ℂ} {κ a : ℝ}

open Real Label.General
open scoped Pointwise Topology
variable {g : Fin d → ℂ}

open GrowthTypes
variable {s D : ℕ} {b : Bool}

theorem calibrated (h : Base T p z) (hn : ¬Flat T) (hc : Coordinates (ratios T p) q f B)
    (hd : 0<d) (hκ : 0<κ)
    (hg : Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^d) atTop (𝓝 κ))
    (hD : κ*d.factorial=(D:ℝ)) : Free.limitAt T d (rank T p z*f.totient*D) := by
  have he : rate d f (rank T p z) κ = Free.cost d (rank T p z*f.totient*D) := by
    unfold rate Free.cost
    rw [Nat.cast_mul,Nat.cast_mul,←hD]
    field_simp
  have hl := exact_limit h hn hc hd hκ hg
  rw [he] at hl
  exact hl

theorem geometry (h : Base T p z) (hn : ¬Flat T) (hc : Coordinates (ratios T p) q f B)
    (hd : 0<d) :
    ∃ D : ℕ, 0<D ∧
      Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^d) atTop (𝓝 ((D:ℝ)/d.factorial)) ∧
      Free.limitAt T d (rank T p z*f.totient*D) := by
  obtain ⟨κ,hκ,hg,_⟩ := hc.growth hd
  obtain ⟨D,hD,hv⟩ := integral_limit hκ hg (khovanskii_add ℝ B)
  exact ⟨D,hD,by rw [←hv,mul_div_cancel_right₀ _ (by positivity)];exact hg,
    calibrated h hn hc hd hκ hg hv⟩

theorem anchored (h : Base T p z) (ht : Admissible T) (hl : Law T d true) :
    ∃ (q : Fin d → ℂ) (f : ℕ) (B : Finset (Grid d)), Coordinates (ratios T p) q f B := by
  obtain ⟨s,g,hg⟩ := GrowthTypes.choose h.first
  rcases hg.dichotomy ht with ⟨hp,hr⟩|⟨_,hr⟩
  · obtain rfl := (hr.unique hl).1
    refine coordinates ?_ ?_ hg.independent ?_ ?_
    · exact mem_image.mpr ⟨p,h.first,div_self (h.ext _ h.first)⟩
    · intro y hy
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
      exact div_ne_zero (h.ext _ h.first) (h.ext _ hw)
    · exact fun i => mem_image.mpr (hg.realized i)
    intro y hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact hp _ hw
  have := (hr.unique hl).2
  contradiction


end Toric

end ComplexGap

end Directions.Critical
