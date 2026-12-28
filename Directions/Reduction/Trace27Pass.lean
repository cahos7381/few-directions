module

public import Directions.Reduction.Trace27CutEnergy

/-!
# Sequential closedness of the signed submeasure test
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {γ p n : Measure ℝ} {L R t : ℝ}
variable {γs ps ns : ℕ → Measure ℝ} {Ls ts : ℕ → ℝ}

/-- The input contains only existence of submeasures for the test at each
index. The proof extracts the submeasure and the remainder on a common
subsequence. Only the limiting sum of the two mask laws must be atomless. -/
theorem pass_limit [IsFiniteMeasure γ] [IsFiniteMeasure p] [IsFiniteMeasure n]
    [∀ j, IsFiniteMeasure (γs j)] [∀ j, IsFiniteMeasure (ps j)]
    [∀ j, IsFiniteMeasure (ns j)] [NullSingletonClass (p + n)]
    (hγ : WeakCDF γs γ) (hp : WeakCDF ps p) (hn : WeakCDF ns n)
    (hg : InBox γ R) (hb : InBox p R) (hc : InBox n R)
    (hgs : ∀ j, InBox (γs j) R) (hbs : ∀ j, InBox (ps j) R) (hcs : ∀ j, InBox (ns j) R)
    (hl : Tendsto Ls atTop (𝓝 L)) (ht : Tendsto ts atTop (𝓝 t))
    (h : ∀ j, PassAt (Ls j) (γs j) (ps j) (ns j) (ts j)) :
    PassAt L γ p n t := by
  unfold PassAt at h
  choose α hα hmass hineq using h
  let νs := fun j => ps j + ns j
  have hv : WeakCDF νs (p + n) := hp.plus hn
  have hi : ∀ j, IsFiniteMeasure (α j) := fun j => isFiniteMeasure_of_le _ (hα j)
  have hb' : ∀ j, InBox (νs j) R := fun j => (hbs j).plus (hcs j)
  obtain ⟨φ, μ, hφ, hμ, hu, hv'⟩ := subseq_submeasure hα hv (hb.plus hc) hb'
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le _ hμ
  have : ∀ j, IsFiniteMeasure ((α ∘ φ) j) := fun j => hi (φ j)
  have : ∀ j, IsFiniteMeasure ((γs ∘ φ) j) := fun j => inferInstanceAs (IsFiniteMeasure (γs (φ j)))
  have hm : InBox μ R := (hb.plus hc).mono hμ
  have hms : ∀ j, InBox ((α ∘ φ) j) R := fun j => (hb' _).mono (hα _)
  have hlhs := (hu.energy_limit (hγ.subseq hφ) hm hg hms (fun j => hgs _)).add
    (hu.energy_limit hv' hm ((hb.plus hc).mono Measure.sub_le) hms
      (fun j => (hb' _).mono Measure.sub_le))
  have hrhs := ((hl.mul ht).add (((hp.energy_limit hp hb hb hbs hbs).add
    (hn.energy_limit hn hc hc hcs hcs)).div_const 2)).comp hφ.tendsto_atTop
  refine ⟨μ, hμ, ?_, ?_⟩
  · apply tendsto_nhds_unique (hu.total hm hms)
    exact (ht.comp hφ.tendsto_atTop).congr' (Eventually.of_forall fun j => (hmass (φ j)).symm)
  · exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun j => hineq (φ j))

theorem atomless_add [NullSingletonClass p] [NullSingletonClass n] :
    NullSingletonClass (p + n) := by
  constructor
  intro x
  rw [add_apply, measure_singleton x, measure_singleton x, add_zero]

theorem pass_fraction_limit [IsFiniteMeasure γ] [IsFiniteMeasure p] [IsFiniteMeasure n]
    [∀ j, IsFiniteMeasure (γs j)] [∀ j, IsFiniteMeasure (ps j)]
    [∀ j, IsFiniteMeasure (ns j)] [NullSingletonClass p] [NullSingletonClass n]
    (hγ : WeakCDF γs γ) (hp : WeakCDF ps p) (hn : WeakCDF ns n)
    (hg : InBox γ R) (hb : InBox p R) (hc : InBox n R)
    (hgs : ∀ j, InBox (γs j) R) (hbs : ∀ j, InBox (ps j) R) (hcs : ∀ j, InBox (ns j) R)
    (hl : Tendsto Ls atTop (𝓝 L)) (ht : Tendsto ts atTop (𝓝 t))
    (h : ∀ j, PassAt (Ls j) (γs j) (ps j) (ns j) (ts j * (mass (ps j) + mass (ns j)))) :
    PassAt L γ p n (t * (mass p + mass n)) := by
  have : NullSingletonClass (p + n) := atomless_add
  exact pass_limit hγ hp hn hg hb hc hgs hbs hcs hl
    (ht.mul ((hp.total hb hbs).add (hn.total hc hcs))) h

end Trace
end Directions
