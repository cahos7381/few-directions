module

public import Addenda.Angles.AngleSieveRoom

/-!
# A rigid cell has exactly one primitive denominator
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleSieve

open scoped Classical
open AngleGrid AngleRay
variable {ι : Type} {a i j k l : ι} {t : ℤ} {M N J K d u m n b : ℕ}
  {f g : ι → ℝ} {z v w : ι → ℤ}
variable {h H T L : ℕ} {c : ℤ} {φ : Form ι}

theorem fractions_cross (hm : 0<M) (hn : 0<N) :
    fractions M z=fractions N v ↔ ∀ i,(N:ℤ)*z i=(M:ℤ)*v i := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [fractions,fractions,div_eq_div_iff (by positivity) (by positivity),
    mul_comm (z i:ℝ),mul_comm (v i:ℝ)]
  norm_cast

theorem same_rigid (hf : normalized a f) (hh : ¬mobile a f) (hg : onGrid a f N z) :
    fractions N z=f := by
  by_contra h
  exact hh ⟨_,hg.normal hf,hg.2.2,h⟩

theorem exact_fractions (hg : onGrid a f M z) (hn : 0<N)
    (hh : ∀ i,(M:ℤ)∣(N:ℤ)*z i) :
    ∃ v, onGrid a f N v ∧ fractions M z=fractions N v := by
  choose v hv using hh
  have he := (fractions_cross hg.1 hn).mpr hv
  have ha := hv a
  rw [hg.2.1,mul_zero] at ha
  exact ⟨v,⟨hn,(mul_eq_zero.mp ha.symm).resolve_left
    (by exact_mod_cast hg.1.ne'),by rw [←he];exact hg.2.2⟩,he⟩

theorem regrid (hg : onGrid a f M z) (hn : 0<N)
    (hh : ∀ i,(M:ℤ)∣(N:ℤ)*z i) : N∈support a f := by
  obtain ⟨v,hv,_⟩ := exact_fractions hg hn hh
  exact ⟨v,hv⟩

theorem divides_grid (hp : primitive M z) (hm : 0<M) (hn : 0<N)
    (he : fractions M z=fractions N v) : M∣N := by
  have h := (fractions_cross hm hn).mp he
  exact hp _ fun i => ⟨v i,h i⟩

variable [Fintype ι]

theorem period_primitive (hg : onGrid a f (period a f) z) : primitive (period a f) z := by
  intro J hh
  by_cases hj : J=0
  · rw [hj];exact dvd_zero _
  exact period_dvd (regrid hg (Nat.pos_of_ne_zero hj) hh)

theorem rigid_grid (hf : normalized a f) (hh : ¬mobile a f) :
    period a f∈support a f := by
  obtain ⟨u,⟨z,hz⟩,⟨v,hv⟩⟩ := (period_spacing a f).2.1
  have he := (same_rigid hf hh hz).trans (same_rigid hf hh hv).symm
  apply regrid hz (period_pos a f)
  intro i
  refine ⟨v i-z i,?_⟩
  have h := (fractions_cross hz.1 hv.1).mp he i
  rw [Nat.cast_add] at h
  linarith

theorem rigid_iff (hf : normalized a f) (hh : ¬mobile a f) :
    N∈spectrum a f ↔ N=period a f := by
  obtain ⟨z,hz⟩ := rigid_grid hf hh
  constructor
  · rintro ⟨v,hv,hp⟩
    have he := (same_rigid hf hh hv).trans (same_rigid hf hh hz).symm
    exact Nat.dvd_antisymm (divides_grid hp hv.1 hz.1 he) (period_dvd ⟨v,hv⟩)
  rintro rfl
  exact ⟨z,hz,period_primitive hz⟩

end AngleSieve

end Directions
