/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Symbolic.CertMixedStart
public import Critical31.Trees.CertFewLevel3Part0
public import Critical31.Trees.CertManyLevel3Part0
public import Critical31.Mixed.MixedInput

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Cert.Mixed

theorem mixedSymbolic : MixedSymbolic where
  short := fun W h0 h1 hl hw => radius Few.size Few.n3_0 (by decide) W h0 h1 hl hw
  long := fun W h0 h1 hl hw => radius Many.size Many.n3_0 (by decide) W h0 h1 hl hw

end Directions.Critical
