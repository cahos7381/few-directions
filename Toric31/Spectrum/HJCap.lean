/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Spectrum.HJTotient

@[expose] public section

open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Joint

open Label Fibres Levels RealModel GrowthTypes
open scoped Pointwise Topology

variable {d n m h D r s f N : ℕ} {B : Finset (Grid d)}
variable {T : Finset Point} {p z w : Point} {q : Fin d → ℂ} {L U : Finset ℂ}

/-- A finite arithmetic test for the large-height complex spectrum. -/
def cap (d D : ℕ) : ℕ :=
  ((Icc 1 (2*D^2)).filter fun f => f.totient ∣ D).sup fun f => f*(d+D/f.totient)

theorem le_cap_iff (hh : 0<h) :
    h≤cap d D ↔ ∃ f N : ℕ, 0<f ∧ 0<N ∧ D=f.totient*N ∧ h≤f*(d+N) := by
  unfold cap
  rw [Finset.le_sup_iff (show (⊥:ℕ)<h from hh)]
  simp only [mem_filter,mem_Icc]
  constructor
  · rintro ⟨f,⟨⟨hf,hf'⟩,ht⟩,hu⟩
    have hD : 0<D := by
      by_contra! h0
      rw [show D=0 by omega] at hf'
      simp at hf'
      omega
    exact ⟨f,D/f.totient,hf,Nat.div_pos (Nat.le_of_dvd hD ht) (Nat.totient_pos.mpr hf),
      (Nat.mul_div_cancel' ht).symm,hu⟩
  rintro ⟨f,N,hf,hN,rfl,hu⟩
  refine ⟨f,⟨⟨hf,(phase_bound hf hN rfl).1⟩,dvd_mul_right ..⟩,?_⟩
  rwa [Nat.mul_div_cancel_left _ (Nat.totient_pos.mpr hf)]

theorem signed_le_cap (d : ℕ) (hD : 0<D) : 2*(d+D)≤cap d D := by
  exact (le_cap_iff (by positivity)).mpr
    ⟨2,D,by decide,hD,by rw [Nat.totient_two,one_mul],le_rfl⟩

theorem odd_cap (d : ℕ) (hD : Odd D) : cap d D=2*(d+D) := by
  have hpos : 0<D := by obtain ⟨k,hk⟩ := hD; omega
  have hl := signed_le_cap d hpos
  refine le_antisymm ?_ hl
  obtain ⟨f,N,hf,hN,he,hu⟩ := (le_cap_iff ((by positivity : 0<2*(d+D)).trans_le hl)).mp le_rfl
  have hs := Nat.odd_totient_iff.mp (Nat.odd_mul.mp (he ▸ hD : Odd (f.totient*N))).1
  exact hu.trans (Nat.mul_le_mul (by omega)
    (Nat.add_le_add_left (phase_bound hf hN he).2 _))

theorem even_cap (d : ℕ) (hD : 0<D) (he : Even D) : 6*d+3*D≤cap d D := by
  obtain ⟨N,rfl⟩ := he
  refine (le_cap_iff (by omega)).mpr ⟨6,N,by decide,by omega,?_,by omega⟩
  rw [show Nat.totient 6=2 by decide]
  omega

theorem cap_eq_signed_iff (d : ℕ) (hD : 0<D) : cap d D=2*(d+D) ↔ Odd D := by
  refine ⟨?_,odd_cap d⟩
  intro he
  rcases Nat.even_or_odd D with heven|hodd
  · have := even_cap d hD heven
    omega
  exact hodd

theorem cap_two (d : ℕ) : cap d 2=6*(d+1) := by
  refine le_antisymm ?_ (by have := even_cap d (by decide : 0<2) (by decide); omega)
  apply Finset.sup_le
  intro f hf
  have table : ∀ u ∈ ((Icc 1 (2*2^2)).filter fun u : ℕ => u.totient ∣ 2),
      (u≤2 ∧ 2/u.totient≤2) ∨ (u≤6 ∧ 2/u.totient≤1) := by decide
  rcases table f hf with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact (Nat.mul_le_mul h₁ (Nat.add_le_add_left h₂ d)).trans (by omega)
  exact Nat.mul_le_mul h₁ (Nat.add_le_add_left h₂ d)

end Toric.Joint

end ComplexGap


end Directions.Critical
