module

public import Addenda.Angles.AngleFlatSharp
public import Addenda.Results.JamisonSmallOrder

/-!
# A smaller uniform threshold for primitive denominators
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleFlat

open scoped Classical
open AngleGrid AngleRay AngleSieve Matrix
variable {n m r d b N M : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
  {p q z : Fin n → ℤ} {s : Finset (Fin n)} {i j : Fin n}
  {P : Finset (Fin n → ℤ)} {x y : Fin n → ℝ}
variable {i₁ i₂ i₃ i₄ : Fin (n+1)} {t : ℤ}
  {f g : Fin (n+1) → ℝ} {u v w : Fin (n+1) → ℤ}

def ready (n N : ℕ) := onset n+width N*tinyCost n*ceilingSize n≤N

def threshold (n : ℕ) := max (2*onset n) (2240*(2*tinyCost n*ceilingSize n)^2)

theorem ready_of_large (hn : 0<n) (hN : threshold n≤N) : ready n N := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hN
  have hh := onset_pos hn
  have hb := reserve_le (by omega : 0<N) h₂
  unfold ready
  omega

theorem eventually_fin (hf : AngleGrid.normalized 0 f) (hh : mobile 0 f)
    (hN : ready (n+1) N) :
    N∈AngleSieve.spectrum 0 f ↔ period 0 f∣N := by
  refine ⟨spectrum_dvd,fun hd => ?_⟩
  obtain ⟨M,⟨z,hz⟩,hb⟩ := initial 0 f
  rw [Fintype.card_fin] at hb
  obtain ⟨w,φ,hφ,ht,hl⟩ := short_motion hf hh
  let t := width N*2^n
  have he : onset (n+1)+t*M≤N := by
    apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left t hb) _)
    simpa [t,ready,tinyCost] using hN
  have hx : N=N-t*M+t*M := by omega
  have hm := period_dvd (show M∈AngleSieve.support 0 f from ⟨z,hz⟩)
  have hv : period 0 f∣N-t*M := Nat.dvd_sub hd (dvd_mul_of_dvd_right hm t)
  obtain ⟨v,hv⟩ := (support_large hf (N:=N-t*M) (by rw [Fintype.card_fin];omega)).mpr hv
  exact primitive_grid hz hv ht hl hφ hx

end AngleFlat

end Directions
