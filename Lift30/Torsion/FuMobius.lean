/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuAnti

/-!
# Fourteen roots on a non-monomial projective graph
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion
open scoped ComplexConjugate

variable {ι : Type*} {S T : Finset ι} {x y : ι → ℂ} {F G : Form} {h m : ℕ}

theorem Sample.free (a : Sample T x y h F) (hh : 0 < h)
    (hn : ∀ i ∈ T, ¬ F.Holds (-x i) (-y i)) : Free T x y F.Holds := by
  intro i hi s t hs ht hg
  have hl := a.holds i hi
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    simp only [one_mul,neg_one_mul] at hg
  · exact ⟨rfl,rfl⟩
  · exact False.elim ((unit_ne (roots_unit hh (a.hy i hi)))
      (by linear_combination -(a.proper.unique hg hl)/2))
  · exact False.elim ((unit_ne (roots_unit hh (a.hx i hi)))
      (by linear_combination -(a.proper.inject hg hl)/2))
  exact False.elim (hn i hi hg)

theorem descend (a : Sample T x y (2*m) F) (hm : 0 < m) (he : Even m)
    (f : Free T x y F.Holds) (hc : 8 < T.card) :
    ∃ u v : ℂ, u ≠ 0 ∧ v ≠ 0 ∧ Scaled T x y m u v := by
  have hh : 0 < 2*m := by omega
  have hcop : (m+1).Coprime (2*m) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_two_right,Nat.odd_iff]
      rw [Nat.even_iff] at he
      omega
    rw [Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  obtain ⟨G,htop,hg⟩ := Form.moved hh hcop a.proper.top
  have h (i) (hi : i ∈ T) : G.Holds (x i^m*x i) (y i^m*y i) := by
    rw [← pow_succ, ← pow_succ]
    exact hg _ (a.hx i hi) _ (a.hy i hi) (a.holds i hi)
  have sc : Scaled T x y (2*m) 1 1 := fun i hi => by
    simpa only [one_mul] using And.intro (a.hx i hi) (a.hy i hi)
  obtain ⟨s,t,hs,ht,S,hS,hb,hst⟩ := sc.part hm
  simp only [one_mul] at hst
  have hr := Form.compare (a.hi.mono (coe_subset.mpr hS)) (a.hj.mono (coe_subset.mpr hS))
    (htop.scale hs.ne ht.ne) (by omega) (fun i hi => a.holds i (hS hi)) (fun i hi => by
      rw [Form.scale_iff, ← (hst i hi).1, ← (hst i hi).2]
      exact h i (hS hi))
  have full (i) (hi : i ∈ T) : x i^m = s ∧ y i^m = t := by
    obtain ⟨r,hr',er⟩ := hs.rel (Polar.half_sign hm (a.hx i hi))
    obtain ⟨w,hw,ew⟩ := ht.rel (Polar.half_sign hm (a.hy i hi))
    have hf := f i hi r w hr' hw (hr _ _ (by
      rw [Form.scale_iff, ← mul_assoc, ← mul_assoc, ← er, ← ew]
      exact h i hi))
    rw [er,ew,hf.1,hf.2,mul_one,mul_one]
    exact ⟨rfl,rfl⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
  have hx := unit_ne (roots_unit hh (a.hx i hi))
  have hy := unit_ne (roots_unit hh (a.hy i hi))
  refine ⟨(x i)⁻¹,(y i)⁻¹,inv_ne_zero hx,inv_ne_zero hy,?_⟩
  intro j hj
  rw [mem_roots hm,mem_roots hm,mul_pow,mul_pow,inv_pow,inv_pow,
    (full j hj).1,(full j hj).2,(full i hi).1,(full i hi).2,
    inv_mul_cancel₀ hs.ne,inv_mul_cancel₀ ht.ne]
  exact ⟨rfl,rfl⟩

theorem fourteen (a : Sample T x y h F) (hh : 0 < h) : T.card ≤ 14 := by
  induction h using Nat.strong_induction_on generalizing x y F with
  | ind h ih =>
    rcases Nat.even_or_odd h with he|he
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
      rcases Nat.even_or_odd m with he|he
      · by_cases hn : ∀ i ∈ T, ¬ F.Holds (-x i) (-y i)
        · by_contra! hc
          obtain ⟨u,v,hu,hv,hs⟩ := descend a (by omega) he (a.free hh hn) (by omega)
          exact hc.not_ge (ih m (by omega) (rescale a hu hv hs) (by omega))
        push Not at hn
        obtain ⟨i,hi,hf⟩ := hn
        exact antipodal a (by omega) hi hf
      exact a.twice he
    exact (a.odd he).trans (by decide)

/-- Fu's sharp bound on projectively equivalent sets of roots of unity.
The input and output can lie on independently rotated regular polygons.
The two monomial maps are excluded by the mixed-support hypothesis. -/
theorem mobius (hh : 0 < h) (hi : Set.InjOn x ↑T) (hj : Set.InjOn y ↑T)
    (arc : Arcs T x y h)
    (hf : F.Proper) (hm : F.Mixed) (he : ∀ i ∈ T, F.Holds (x i) (y i)) : T.card ≤ 14 := by
  obtain ⟨u,v,hu,hv,ha⟩ := arc.scales
  apply fourteen (T := T) (x := fun i => u*x i) (y := fun i => v*y i)
    (F := F.scale u⁻¹ v⁻¹) _ hh
  refine ⟨fun _ ha _ hb e => hi ha hb (mul_left_cancel₀ hu e),
    fun _ ha _ hb e => hj ha hb (mul_left_cancel₀ hv e),
    fun _ h => (ha _ h).1,fun _ h => (ha _ h).2,
    scale_proper hf (inv_ne_zero hu) (inv_ne_zero hv),
    scale_mixed hm (inv_ne_zero hu) (inv_ne_zero hv),?_⟩
  intro i h
  rw [Form.scale_iff, inv_mul_cancel_left₀ hu, inv_mul_cancel_left₀ hv]
  exact he i h

end Directions.BandGap.Lift.Fu
