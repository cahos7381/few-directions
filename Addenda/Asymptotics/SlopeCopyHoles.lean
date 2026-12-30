module

public import Addenda.Asymptotics.SlopeCopyRank

/-!
# A single model keeps the unpaired endpoints at all positions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Copy

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid
open Real (pi)
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ} {a b d r : ℝ}
    {n m i j k l N : ℕ} {F L : PlaneMap} {ι : Type}
    {f h : ι → ℝ} {p q e : ι → ℂ}


variable {G : ℂ → ℂ} {D : ℝ → ℝ} (o : Drawing P G D)
include o

theorem Drawing.active_iff (hx : x∈P) :
    active (P.image G) i (G x) ↔ active P i x := by
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h.snd
    exact ⟨z,(o.edge_iff hx hz).mp h⟩
  rintro ⟨y,h⟩
  exact ⟨G y,(o.edge_iff hx h.snd).mpr h⟩

theorem Drawing.unpaired (i : ℕ) : Wiring.holes (P.image G) i=(Wiring.holes P i).image G := by
  rw [Wiring.holes,Wiring.holes,filter_image]
  congr 1
  exact filter_congr (fun _ hx => (o.active_iff hx).not)

theorem Drawing.num_holes (i : ℕ) : (Wiring.holes (P.image G) i).card=(Wiring.holes P i).card := by
  rw [o.unpaired,card_image_of_injOn (o.inj.mono (by intro x hx;exact (mem_filter.mp hx).1))]

theorem Drawing.gaps (i : ℕ) : vacancies (P.image G) i=vacancies P i := by
  rw [vacancies,vacancies,o.num_holes,o.num_holes]

theorem Drawing.slope_lt (hx : x∈P) (hy : y∈P) (hne : x≠y) (hz : z∈P) (hw : w∈P)
    (hne' : z≠w) :
    Directions.slope (G x) (G y)<Directions.slope (G z) (G w) ↔ Directions.slope x y<Directions.slope z w := by
  rw [o.edge _ hx _ hy hne,o.edge _ hz _ hw hne']
  exact o.inc.lt_iff_lt (chord_mem hx hy hne) (chord_mem hz hw hne')

end Turn.Copy

end Directions
