module

public import Addenda.Asymptotics.BadBuild

/-!
# The square of the repeated point is a single quotient
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Tangencies

open Atoms Frequency
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a b c : Mark} {W : ℂ → ℕ}

theorem square {F : Frame} (g : Ref h K p Y v) (hf : F.charts Y v) (hv : Even h) (hp : p ∉ roots h) (hn : ‖p‖ = 1)
    (hx : x ∈ roots h) (hy : y ∈ roots h) (hz : z ∈ roots h)
    (ha : x+y ≠ 0) (hb : x+z ≠ 0) (hc : y+z ≠ 0) (he : vertexSum x x y z p = 0)
    (hk : covers k (6*Y.card)) :
    (x/F.origin)^(2*k) ∈ F.cube 5 k := by
  have q := make g.pos hv hp hn hx hy hz ha hb hc he
  have ht : ({x,y,z} : Finset ℂ) ⊆ roots h := insert_subset hx
    (insert_subset hy (singleton_subset_iff.mpr hz))
  have hr : x^2*y*z ∈ roots h := by
    rw [pow_two]
    exact mul_mem_roots g.pos (mul_mem_roots g.pos (mul_mem_roots g.pos hx hx) hy) hz
  have hy' := unit_ne (roots_unit g.pos hy)
  have hz' := unit_ne (roots_unit g.pos hz)
  have h₁ : (z,true) ∈ marks {x,y,z} := mem_marks.mpr (by simp)
  have h₂ : (y,false) ∈ marks {x,y,z} := mem_marks.mpr (by simp)
  have h₃ : F.site (x^2*y*z) (y,false) / F.site (x^2*y*z) (z,true) = (x/F.origin)^2 := by
    have ht := F.nz
    simp [Frame.site,Frame.gauge,mon]
    field_simp
  rw [pow_mul,←h₃]
  exact ratios g hf q ht hr hk h₁ h₂

theorem cover24 : covers 223092870 24 := by
  have ht : ∀ i : Fin 25, (i:ℕ).Prime → (i:ℕ) ∣ 223092870 := by decide
  exact fun r hr hn => ht ⟨r,by omega⟩ hr

end Tangencies

end Trace

end Directions
