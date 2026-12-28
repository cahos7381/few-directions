module

public import Directions.NearMinimum.FixedClassCount

/-!
# One restored vertex is enough in the presence of opposite poles

Any non-axial secant through the first pole must lose an opposite
endpoint to the second. Reflection produces a disjoint secant, which
would require a second restored vertex. No density bound on the
interior is needed.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord

variable {A P : Finset ℂ} {p x y u v z : ℂ} {h : ℕ}

theorem Through.negate (hc : Through p x y) : Through (-p) (-x) (-y) := by
  rw [Through,map_neg,neg_mul_neg,mul_neg,←neg_add,←neg_add]
  exact congrArg Neg.neg hc

theorem Saturated.restored_full (a : Saturated (insert z A) p h)
    (he : Even h) (hs : A ⊆ P) (hz : -z ∈ A)
    (hg : General P) (hp : p ∈ P) (hn : -p ∈ P) : insert z A = roots h := by
  obtain ⟨t,ht,u,hu,htn,ht',hu'⟩ := a.contacts
  have htH := a.sub ht
  have huH := a.sub hu
  have hr := ht'.outside (roots_unit a.pos htH) a.off
  have hp0 := norm_pos_iff.mp (zero_lt_one.trans hr)
  have no_axis (w) (hw : w ∈ insert z A) (ha : w^2 = t*u) : False := by
    have hw' := roots_unit a.pos (a.sub hw)
    have hi : w^2*conj p = p := by rw [ha,ht'.axis_eq hu' htn]
    rcases mem_insert.mp hw with rfl|hw
    · exact axis_forbidden hg hp a.off (hs hz) (by rw [norm_neg];exact hw') (Or.inr hn)
        hp0 (by rwa [neg_sq])
    exact axis_forbidden hg hp a.off (hs hw) hw' (Or.inr hn) hp0 hi
  have orth {x y : ℂ} (hx : x ∈ roots h) (hy : y ∈ roots h)
      (hxy : x ≠ y) (hc : Through p x y) : x^2+y^2 = 0 := by
    rcases ht'.dichotomy hu' htn hc hxy a.pos htH huH hx hy with e|e
    · have hxy' : x^2 = t*u := ht'.axis hu' htn (by rwa [show -x = y by rw [e,neg_neg]])
      by_cases hx' : x ∈ insert z A
      · exact (no_axis _ hx' hxy').elim
      obtain ⟨w,hw,hc'⟩ := a.charge x hx hx'
      have heq := through_unique a.off (roots_unit a.pos hx) hc hc'
      exact (no_axis _ hw (by rw [←heq];rwa [e,neg_sq] at hxy')).elim
    exact e.2
  have opp {x y : ℂ} (hx : x ∈ roots h) (hy : y ∈ roots h)
      (hxy : x ≠ y) (hc : Through p x y) : -x ∈ insert z A := by
    by_contra hm
    have hx' := Moving.neg_root a.pos he hx
    obtain ⟨w,hw,hd⟩ := a.charge (-x) hx' hm
    exact no_opposite_secants a.off (roots_unit a.pos hy) hc hd (orth hx hy hxy hc)
      (orth hx' (a.sub hw) (fun e => hm (e.symm ▸ hw)) hd)
  have forced {x y : ℂ} (hx : x ∈ roots h) (hy : y ∈ roots h)
      (hxy : x ≠ y) (hc : Through p x y) : -x = z ∨ -y = z := by
    by_contra! e
    have hx' := (mem_insert.mp (opp hx hy hxy hc)).resolve_left e.1
    have hy' := (mem_insert.mp (opp hy hx hxy.symm hc.swap)).resolve_left e.2
    exact hc.negate.forbidden hg hn (hs hx') (hs hy')
      (by rw [norm_neg];exact roots_unit a.pos hx) (by rw [norm_neg];exact roots_unit a.pos hy)
      (by rw [norm_neg];exact a.off) (neg_injective.ne hxy)
  have no_secant {x y : ℂ} (hx : x ∈ roots h) (hy : y ∈ roots h)
      (hxy : x ≠ y) (hc : Through p x y) (hxz : -x = z) : False := by
    have h1 := roots_unit a.pos hx
    have h2 := roots_unit a.pos hy
    have hx0 := unit_ne h1
    have hy0 := unit_ne h2
    have hax : code p ∈ roots h := by
      rw [ht'.code_eq hu' htn hp0]
      exact mul_mem_roots a.pos htH huH
    have hx' : code p/x ∈ roots h := by
      rw [div_eq_mul_inv];exact mul_mem_roots a.pos hax (inv_mem_roots a.pos hx)
    have hy' : code p/y ∈ roots h := by
      rw [div_eq_mul_inv];exact mul_mem_roots a.pos hax (inv_mem_roots a.pos hy)
    have hnq : code p/x ≠ code p/y := fun e =>
      hxy ((mul_right_inj' (unit_ne (roots_unit a.pos hax))).mp ((div_eq_div_iff hx0 hy0).mp e).symm)
    have hneg : x ≠ -y := by
      intro e
      have h := orth hx hy hxy hc
      rw [e,neg_sq,←two_mul] at h
      exact hy0 (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (by norm_num)))
    obtain ⟨hu,hv⟩ := mirror_disjoint hp0 hr h1 h2 hc hneg
    rcases forced hx' hy' hnq (hc.reflect hp0 hx0 hy0) with e|e
    · exact hu (neg_inj.mp (e.trans hxz.symm))
    exact hv (neg_inj.mp (e.trans hxz.symm))
  refine Subset.antisymm a.sub ?_
  intro x hx
  by_contra hm
  obtain ⟨y,hy,hc⟩ := a.charge x hx hm
  have hn' : x ≠ y := fun e => hm (e.symm ▸ hy)
  rcases forced hx (a.sub hy) hn' hc with e|e
  · exact no_secant hx (a.sub hy) hn' hc e
  exact no_secant (a.sub hy) hx hn'.symm hc.swap e

end Chord

end Directions
