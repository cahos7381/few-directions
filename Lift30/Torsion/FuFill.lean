/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuCarrier

/-!
# A multiplicative certificate for each missing vertex
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord
open scoped ComplexConjugate

variable {A B C : Finset ℂ} {w u v p q : ℂ} {F : Form} {h : ℕ} {i j : Fin 5}

set_option maxHeartbeats 1800000 in
theorem labels_fill (i : Fin 5) :
    ∀ a ∈ labels i, ∃ b ∈ labels i, ∃ c ∈ labels i, b ≠ a ∧ c ≠ a ∧
      ((a+b)%60 = (2*c)%60 ∨ (a+5*b)%60 = (6*c)%60) := by
  fin_cases i <;> decide +kernel

/-- Every vertex can be recovered by one of two multiplicative identities
between vertices of the punctured configuration. -/
theorem Extremal.fill (ha : Extremal A) (hu : u ∈ A) :
    ∃ b ∈ A.erase u, ∃ c ∈ A.erase u,
      u*b = c^2 ∨ u*b^5 = c^6 := by
  have hw := Apex.edge_root (show 0 < 60 by decide)
  obtain ⟨i,t,⟨k,hk,he⟩,rfl⟩ := (extremal_iff hw).mp ha
  have ht := unit_ne (roots_unit hk ((mem_roots hk).mpr he))
  let w := Apex.edge 60
  have hw' : IsPrimitiveRoot w 60 := hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,c,hc,hba,hca,h⟩ := labels_fill i a ha
  have hm (d) (hd : d ∈ labels i) (hne : d ≠ a) :
      t*w^d ∈ ((model w i).image (t*·)).erase (t*w^a) := by
    refine mem_erase.mpr ⟨?_,mem_image_of_mem _ (mem_image_of_mem _ hd)⟩
    exact fun e => hne (hw'.pow_inj (labels_range i _ hd) (labels_range i _ ha)
      (mul_left_cancel₀ ht e))
  refine ⟨_,hm b hb hba,_,hm c hc hca,?_⟩
  rcases h with h|h
  · have hh := congrArg (fun k => w^k) h
    change w^((a+b)%60) = w^((2*c)%60) at hh
    rw [phase_power hw',phase_power hw',pow_add,mul_comm 2 c,pow_mul] at hh
    left
    change t*w^a*(t*w^b) = (t*w^c)^2
    linear_combination t^2*hh
  have hh := congrArg (fun k => w^k) h
  change w^((a+5*b)%60) = w^((6*c)%60) at hh
  rw [phase_power hw',phase_power hw',pow_add,mul_comm 5 b,mul_comm 6 c,pow_mul,pow_mul] at hh
  right
  change t*w^a*(t*w^b)^5 = (t*w^c)^6
  linear_combination t^6*hh

theorem Extremal.fill_roots (ha : Extremal A) (hu : u ∈ A) (hh : 0 < h)
    (hs : A.erase u ⊆ roots h) : u ∈ roots h := by
  obtain ⟨b,hb,c,hc,he⟩ := ha.fill hu
  have eb := (mem_roots hh).mp (hs hb)
  have ec := (mem_roots hh).mp (hs hc)
  apply (mem_roots hh).mpr
  rcases he with he|he
  · have ha' := congrArg (fun z => z^h) he
    change (u*b)^h = (c^2)^h at ha'
    rwa [mul_pow,eb,mul_one,←pow_mul,mul_comm 2 h,pow_mul,ec,one_pow] at ha'
  have ha' := congrArg (fun z => z^h) he
  change (u*b^5)^h = (c^6)^h at ha'
  rwa [mul_pow,←pow_mul,←pow_mul,mul_comm 5 h,mul_comm 6 h,pow_mul,pow_mul,eb,ec,
    one_pow,mul_one,one_pow] at ha'

variable {k : ℕ}

/-- For arbitrary input and output orders, the completion of a mixed
projectivity stays inside the two prescribed root groups. -/
theorem Carries.complete (hc : Carries F A B) (hm : F.Mixed) (ha : A.card = 13)
    (hh : 0 < h) (hk : 0 < k) (hs : A ⊆ roots h) (ht : B ⊆ roots k) :
    ∃! e : ℂ × ℂ, e.1 ∉ A ∧ e.2 ∉ B ∧ e.1 ∈ roots h ∧ e.2 ∈ roots k ∧
      F.Holds e.1 e.2 := by
  have admA : Admissible13 A := by
    refine ⟨ha,F,hc.proper,hm,?_⟩
    intro x hx
    obtain ⟨y,hy,he⟩ := hc.into x hx
    exact ⟨⟨h,hh,(mem_roots hh).mp (hs hx)⟩,y,⟨k,hk,(mem_roots hk).mp (ht hy)⟩,he⟩
  have admB : Admissible13 B := by
    refine ⟨hc.count.symm.trans ha,swap F,hc.reverse.proper,swap_mixed hm,?_⟩
    intro y hy
    obtain ⟨x,hx,he⟩ := hc.reverse.into y hy
    exact ⟨⟨k,hk,(mem_roots hk).mp (ht hy)⟩,x,⟨h,hh,(mem_roots hh).mp (hs hx)⟩,he⟩
  obtain ⟨A,hA,u,hu,rfl⟩ := admA.puncture
  obtain ⟨B,hB,v,hv,rfl⟩ := admB.puncture
  have hg := hc.missing (hc.lift_mixed hA hB hu hv hm) hu
  refine ⟨(u,v),⟨by simp,by simp,hA.fill_roots hu hh hs,
    hB.fill_roots hv hk ht,hg⟩,?_⟩
  rintro ⟨x,y⟩ ⟨hx,_,hr,hq,he⟩
  have heq := hc.torsion_set hA hB hu hm
  have hm' : x ∈ (A : Set ℂ) := by
    rw [← heq]
    exact ⟨⟨h,hh,(mem_roots hh).mp hr⟩,y,⟨k,hk,(mem_roots hk).mp hq⟩,he⟩
  have hxu : x = u := Classical.byContradiction fun hne => hx (mem_erase.mpr ⟨hne,hm'⟩)
  exact Prod.ext hxu (hc.proper.unique he (by rw [← hxu] at hg; exact hg))

end Directions.BandGap.Lift.Fu
