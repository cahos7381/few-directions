module

public import Addenda.Angles.AngleSieveBasis

/-!
# A finite gcd and a uniform onset of periodicity for ordered comparison grids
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
variable {S B : Set ℕ} {h H T L : ℕ}

def onset (n : ℕ) := ceilingSize n + (tinyCost n-1)^2

variable [Fintype ι]

def period (a : ι) (f : ι → ℝ) := (boundedGrids a f).gcd id

theorem period_spacing (a : ι) (f : ι → ℝ) : spacing (support a f) (period a f) := by
  obtain ⟨u,hu,_⟩ := initial a f
  obtain ⟨d,hd⟩ := least_distance (support_closed a f) hu (support_pos hu)
  have he : period a f=d := by
    apply Nat.dvd_antisymm
    · exact hd.greatest (common_initial fun x hx => Finset.gcd_dvd (f:=id) hx)
    exact Finset.dvd_gcd fun x hx => hd.2.2 x (mem_bounded.mp hx).2
  rwa [he]

theorem period_dvd (hn : N∈support a f) : period a f∣N := (period_spacing a f).2.2 _ hn
theorem period_pos (a : ι) (f : ι → ℝ) : 0<period a f := (period_spacing a f).1

theorem tiny_shift (hf : normalized a f) :
    ∃ h : ℕ,0<h ∧ h≤tinyCost (Fintype.card ι) ∧ shift (support a f) h := by
  obtain ⟨h,hb,z,hz⟩ := AngleRay.small hf
  exact ⟨h,hz.1,hb,boundary_shift ⟨z,hz⟩⟩

theorem period_le (hf : normalized a f) : period a f≤tinyCost (Fintype.card ι) := by
  obtain ⟨h,hh,ht,hs⟩ := tiny_shift hf
  exact (Nat.le_of_dvd hh ((period_spacing a f).common hs)).trans ht

theorem support_large (hf : normalized a f) (hl : onset (Fintype.card ι)≤N) :
    N∈support a f ↔ period a f∣N := by
  obtain ⟨h,hh,ht,hs⟩ := tiny_shift hf
  exact conductor (descends_grid a f) (support_closed a f) (period_spacing a f) hh ht hs hl

theorem least_period
    (hh : ∃ H : ℕ,∀ N≥H,N∈support a f ↔ N+h∈support a f) : period a f∣h := by
  obtain ⟨H,hu⟩ := hh
  obtain ⟨v,hv,_⟩ := initial a f
  have hv' := (support_closed a f).combo hv hv H
  have hw : H≤v+H*v := (Nat.le_mul_of_pos_right H (support_pos hv)).trans (Nat.le_add_left ..)
  exact (Nat.dvd_add_iff_right (period_dvd hv')).mpr (period_dvd ((hu _ hw).mp hv'))

theorem repeats (hf : normalized a f) (hd : period a f∣h) :
    ∀ N≥onset (Fintype.card ι),N∈support a f ↔ N+h∈support a f := by
  intro M hm
  rw [support_large hf hm, support_large hf (hm.trans (Nat.le_add_right M h)),
    Nat.dvd_add_iff_left hd]

theorem period_iff (hf : normalized a f) :
    (∃ H : ℕ,∀ N≥H,N∈support a f ↔ N+h∈support a f) ↔ period a f∣h :=
  ⟨least_period,fun hd => ⟨_,repeats hf hd⟩⟩

omit [Fintype ι] in
theorem meshes_support (hf : normalized a f) : meshes a f=support a f := by
  ext M
  constructor
  · rintro ⟨hm,z,hz,hg⟩
    have ht := hz.1
    rw [fractions,div_eq_zero_iff] at ht
    have ha : z a=0 := by exact_mod_cast (ht.resolve_right (by positivity))
    exact ⟨z,hm,ha,(ordered.iff_compare hf hz).mp hg⟩
  rintro ⟨z,hz⟩
  have hh := hz.normal hf
  exact ⟨hz.1,z,hh,(ordered.iff_compare hf hh).mpr hz.2.2⟩

end AngleSieve

end Directions
