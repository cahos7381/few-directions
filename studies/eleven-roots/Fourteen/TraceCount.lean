/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.TraceFamily

/-!
# Exactly ten matches with one exceptional order
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


open Complex _root_.Fourteen.Torsion Chord Polar
open scoped ComplexConjugate

namespace TracePole

variable {q h : ℕ} {z : ℂ}

theorem domain_eq (hq : 3 ≤ q) (hz : IsPrimitiveRoot z (6*q)) (hh : 0<h) :
    dom (graph z) h = ends h (r z) := by
  have hu : ‖z‖=1 := norm_eq_one_of_pow_eq_one hz.pow_eq_one (by omega)
  ext x
  rw [dom,ends,mem_filter,mem_filter]
  constructor
  · rintro ⟨hx,y,hy,he⟩
    have ht : Through (r z) x y := by rw [Through,real hu];exact ray_iff.mp he
    exact ⟨hx,by rw [ht.partner_eq (roots_unit hh hx) (off hq hz)];exact hy⟩
  rintro ⟨hx,hy⟩
  exact ⟨hx,_,hy,by simpa only [graph,real hu] using ray_holds (roots_unit hh hx) (off hq hz)⟩

theorem outside (hq : 3 ≤ q) (hz : IsPrimitiveRoot z (6*q)) (hh : 0<h)
    (hx : z ∈ ends h (r z)) : z ∈ hits h (r z) := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hx
  refine mem_hits.mpr ⟨ha,hb,?_⟩
  intro he
  have hu := roots_unit hh ha
  have hs := through_partner hu (off hq hz)
  rw [Through,he,real hu] at hs
  apply hz.pow_ne_one_of_pos_of_lt (by decide : (2:ℕ) ≠ 0) (by omega)
  apply mul_left_cancel₀ (nz hq hz)
  linear_combination -hs

theorem exceptional (hq : 3 ≤ q) (hz : IsPrimitiveRoot z (6*q))
    (hc : 11 ≤ (torsion (graph z)).ncard) : q=10 := by
  have ho := off hq hz
  have hn := nz hq hz
  have hu : ‖z‖=1 := norm_eq_one_of_pow_eq_one hz.pow_eq_one (by omega)
  have hs := coe_subset.mpr (vertices_dom hq hz)
  have h₀ : 1 ∈ torsion (graph z) :=
    dom_subset _ (by omega : 0 < 6*q) (hs (endpoints q z).1)
  have h₁ : z ∈ torsion (graph z) :=
    dom_subset _ (by omega : 0 < 6*q) (hs (endpoints q z).2)
  obtain ⟨h,hh,he⟩ := realized (proper hq hz) (mixed hq hz)
  rw [he,Set.ncard_coe_finset] at hc
  rw [he] at h₀ h₁
  have hd := paired (proper hq hz) (mixed hq hz) hh hc h₀
    (by rw [value_eq (proper hq hz) (opposite z),neg_neg];exact ray_symm (opposite z))
  have ht := (extremal_domain (proper hq hz) (mixed hq hz) hh hd).sixty h₁ h₀
  rw [one_pow] at ht
  have hdv := (hz.pow_eq_one_iff_dvd 60).mp ht
  have hq' : q ≤ 10 := by have := Nat.le_of_dvd (by decide : 0 < 60) hdv;omega
  have hq'' : q = 5 ∨ q = 10 := by
    interval_cases q <;> first | decide | exact False.elim ((by decide : ¬ _ ) hdv)
  rcases hq'' with rfl|hv
  · rw [domain_eq (by decide) hz hh] at hc
    rw [domain_eq (by decide) hz hh] at h₁
    obtain ⟨m,⟨_,ha⟩|⟨_,ha⟩⟩ := layers hh (real hu) hn ho hc
    · exact (no_golden (by decide) hz ha.golden.2).elim
    have hp := ha.power z (outside (by decide) hz hh h₁)
    obtain ⟨k,hk⟩ := ha.secondary.1
    rw [hk,← mul_assoc,pow_mul,show z^(2*15)=1 from hz.pow_eq_one,one_pow] at hp
    norm_num at hp
  exact hv

theorem sixty (hz : IsPrimitiveRoot z 60) : (dom (graph z) 60).card=14 := by
  have h₁ : IsPrimitiveRoot (z^4) 15 := hz.pow_of_dvd (by decide : (4:ℕ)≠0) (by decide)
  have h₂ : IsPrimitiveRoot (-(z^2)) 15 := by
    rw [←neg_one_mul,←phase_half hz,←pow_add,show 30+2=4*8 by decide,pow_mul]
    exact h₁.pow_of_coprime 8 (by decide)
  have hu : ‖z‖=1 := norm_eq_one_of_pow_eq_one hz.pow_eq_one (by decide)
  rw [domain_eq (by decide : 3 ≤ 10) hz (by decide)]
  apply fourteen_real (by decide) (real hu)
  have hn := hz.ne_zero (by decide)
  refine .inr ⟨dvd_rfl,_,h₂,.inl ?_⟩
  rw [r,inv_neg]
  field_simp
  ring

end TracePole

end Fourteen
