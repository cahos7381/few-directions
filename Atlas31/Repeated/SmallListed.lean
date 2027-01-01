/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Repeated.SmallAtlas
public import Atlas31.Repeated.SmallEnd

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ScaledFan

theorem repeated_listed {P : Finset ℂ} (C : ScaledFan P) (hs : 3 ≤ C.s) (ht : C.T=1)
    (hd : ∀ i : ℤ, 1 < C.indexed.d i) : Atlas.Listed Atlas.repeated P := by
  obtain ⟨F,W,hw,he⟩ := C.twelve_models hs ht hd
  rw [← Atlas.repeated_eq] at hw
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
  exact ⟨r,hr,F,by rw [he,Atlas.model,Atlas.points,List.map_flatten]⟩

end ScaledFan

end Directions.Critical
