/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.ToricSpectrum

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace RealModel

namespace Cartesian

open Real Levels
open scoped Topology
variable {V : Finset (ℝ × ℝ)} {d n D : ℕ}

def normalizer (d : ℕ) : ℝ := d.factorial/(d:ℝ)^(d-1)

def scaleExcess (V : Finset (ℝ × ℝ)) (d : ℕ) (mark : ℕ → Bool) (k : ℕ) : ℝ :=
  normalizer d * (((leastExcess V k (mark k):ℝ)/k)^d * log k / log (log k))

theorem norm_pos (hd : 1≤d) : 0<normalizer d := by
  unfold normalizer
  positivity

theorem norm_cost (hd : 1≤d) (D : ℕ) : normalizer d*Free.cost d D = D := by
  unfold normalizer Free.cost
  field_simp

theorem normalized_limit (hd : 1≤d) :
    (∀ mark, Tendsto (scaleExcess V d mark) atTop (𝓝 (D:ℝ))) ↔
    Free.limitAt (liftTemplate V) d D := by
  have h (mark : ℕ → Bool) : scaleExcess V d mark = fun k : ℕ => normalizer d *
      Free.value d k (Fibres.leastExcess (liftTemplate V) k (mark k)) := by
    funext k
    rw [scaleExcess,least_eq];rfl
  simp_rw [h]
  constructor
  · intro hl mark
    have he := (hl mark).const_mul (normalizer d)⁻¹
    rw [←norm_cost hd D,inv_mul_cancel_left₀ (norm_pos hd).ne'] at he
    simpa only [inv_mul_cancel_left₀ (norm_pos hd).ne'] using he
  intro hl mark
  rw [←norm_cost hd D]
  exact (hl mark).const_mul _

theorem normalized_divergence (hd : 1≤d) :
    (∀ mark, Tendsto (scaleExcess V d mark) atTop atTop) ↔ Toric.Diverges (liftTemplate V) d := by
  have h (mark : ℕ → Bool) : scaleExcess V d mark = fun k : ℕ => normalizer d *
      Free.value d k (Fibres.leastExcess (liftTemplate V) k (mark k)) := by
    funext k
    rw [scaleExcess,least_eq];rfl
  simp_rw [h]
  exact forall_congr' fun mark => tendsto_const_mul_atTop_of_pos (norm_pos hd)


end Cartesian

end RealModel

end ComplexGap

end Directions.Critical
