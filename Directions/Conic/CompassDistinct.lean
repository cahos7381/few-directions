module

public import Directions.Conic.CompassFar

/-!
# Power comparisons away from order collisions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


theorem Distinct.conj_ne (hd : Distinct g n) (hu : ‖g‖=1)
    (hp : 0< i+j) (hl : i+j<n) : g^i≠conj (g^j) := by
  intro he
  apply hd _ hp hl
  rw [pow_add,he,mul_comm,unit_conj (by rw [norm_pow,hu,one_pow])]

theorem Distinct.cos_ne (hd : Distinct g n) (hu : ‖g‖=1)
    (he : i≠j) (hl : i+j<n) : (g^i).re≠(g^j).re := by
  have hi : ‖g^i‖=1 := by rw [norm_pow,hu,one_pow]
  have hj : ‖g^j‖=1 := by rw [norm_pow,hu,one_pow]
  rw [Ne,cos_iff hi hj,←conj_unit hj]
  exact fun h => (h.resolve_left (fun hh => he (hd.inj (unit_ne hu) (by omega) (by omega) hh)))
    |> hd.conj_ne hu (by omega) hl

theorem Distinct.abs_ne (hd : Distinct (g^2) n) (hu : ‖g‖=1)
    (he : i≠j) (hl : i+j<n) : |(g^i).re|≠|(g^j).re| := by
  have h := hd.cos_ne (by rw [norm_pow,hu,one_pow]) he hl
  rw [Ne,←double_cos (by rw [norm_pow,hu,one_pow]) (by rw [norm_pow,hu,one_pow])]
  rw [←pow_mul g i,mul_comm i,pow_mul,←pow_mul g j,mul_comm j,pow_mul]
  exact h

def High (g : ℂ) (k r : ℕ) := ∀ i, 1≤ i → i≤k → i≠r → (g^i).re<(g^r).re

def Low (g : ℂ) (k : ℕ) := ∀ i, i≤k → i≠1 → g.re<(g^i).re

def Narrow (g : ℂ) (k : ℕ) := ∀ i, 2≤ i → i≤k → |(g^i).re|<g.re

end Turn.Shapes

end Directions
