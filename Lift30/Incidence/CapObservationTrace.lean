/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapObservationBound
public import Lift30.Incidence.CapConic
public import Directions.NearMinimum.JointChoice

/-!
# A full trace traps the starting vertices of many rows
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open Corners Grid Views Views.Spread Dilations Observers

namespace CapSample

variable {P O : Finset ℂ} {I : Finset ℕ} {T : ℕ → Tri} {V : ℕ → Finset ℂ}
    {B C r c i j : ℕ} {x y : ℂ}
variable {X Y : Finset ℂ} {J : Finset ℕ}

/-- Retain only selected rows and selected observers. -/
theorem restrict (h : CapSample P O I T V B) (hJ : J ⊆ I) (X : Finset ℂ) :
    CapSample P X J T (fun i => V i ∩ X) B :=
  ⟨h.bound,fun i hi => h.triangles i (hJ hi),fun i hi => h.turns i (hJ hi),
    h.start.mono (coe_subset.mpr hJ),fun i hi => inter_subset_left.trans (h.sub i (hJ hi)),
    fun _ _ => inter_subset_right,fun i hi x hx => h.sees i (hJ hi) x (mem_inter.mp hx).1,
    fun i hi x hx => h.legal i (hJ hi) x (mem_inter.mp hx).1⟩

theorem fewer (hJ : J ⊆ I) (X : Finset ℂ) :
    observations J T (fun i => V i ∩ X) ⊆ observations I T V := by
  intro z hz
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp hz
  exact mem_biUnion.mpr ⟨i,hJ hi,image_mono _ inter_subset_left he⟩

theorem anchor_conic (h : CapSample P O I T V B)
    (hi : i ∈ I) (hj : j ∈ I) (hd : skew T i j) :
    OnConic (insert (T i).a (shared T V i j)) := by
  have hm : ∀ x ∈ shared T V i j, ∃ y,
      Matches (T i).a (T i).b (T i).c (T j).a (T j).b (T j).c x y := by
    intro x hx
    obtain ⟨hx',y,hy,he⟩ := mem_filter.mp hx
    exact ⟨y,matched (h.legal _ hi _ hx') (h.legal _ hj _ hy) he⟩
  obtain ⟨a,b,c,d,e,f,hn,ht⟩ := through_three (h.turns _ hi) hd hm
  refine ⟨a,b,c,d,e,f,hn,fun x hx => ht _ ?_⟩
  exact insert_subset_insert _ (subset_insert _ _ |>.trans (subset_insert _ _)) hx

theorem enters (h : CapSample P O I T V B)
    (hi : i ∈ I) (hj : j ∈ I) (hd : skew T i j)
    (hh : 5 ≤ (shared T V i j).card)
    (hx : Full P X) (hg : General X) (ho : O ⊆ X) :
    (T i).a ∈ X := by
  obtain ⟨_,q,hq,rfl⟩ := hx
  have hu := h.anchor_conic hi hj hd
  have hs := (h.shared_conic hi hj hd).1.trans ho
  refine mem_filter.mpr ⟨(h.triangles i hi).1,?_⟩
  by_contra hn
  have := Corners.limit (q:=q) hg (fun _ hx => (mem_filter.mp hx).2) hs hu hn
  omega

def factor (C : ℕ) := 2*C^5

def second (C : ℕ) := 2*C*factor C

def traceThreshold (B C : ℕ) :=
  obsThreshold B C + factor C*(2*B+5) + obsThreshold B (second C) + factor (second C)*5 + 1

theorem large_trace (h : CapSample P O I T V B)
    (hr : traceThreshold B C ≤ r) (hn : P.card ≤ C*r)
    (hi : I.card ≤ C*r) (hm : r^2 ≤ C*Spread.mass I V)
    (hk : (observations I T V).card ≤ C*r) (ho : O ⊆ P) :
    ∃ X, Full P X ∧ General X ∧ r ≤ factor C*(O ∩ X).card := by
  obtain ⟨W,hw,hc,he⟩ := h.conic (C:=C) (r:=r) (by unfold traceThreshold at hr;omega) hn hi hm hk
  obtain ⟨X,hx,hu⟩ := Observers.extend (hw.trans ho) hc
  have hl : r ≤ factor C*(O ∩ X).card :=
    he.trans (Nat.mul_le_mul_left _ (card_le_card (subset_inter hw hu)))
  have hs : 2*B < X.card := by
    by_contra! hh
    have h₁ := he.trans (Nat.mul_le_mul_left _ ((card_le_card hu).trans hh))
    change r ≤ factor C*(2*B) at h₁
    unfold traceThreshold at hr
    rw [mul_add (factor C)] at hr
    omega
  exact ⟨X,hx,(h.bound.mono hx.sub).general_of_conic hx.conic hs,hl⟩

theorem mass_lower (X : Finset ℂ) (I : Finset ℕ) (V : ℕ → Finset ℂ)
    (h : ∀ x ∈ X, r ≤ C*(I.filter fun i => x ∈ V i).card) :
    r*X.card ≤ C*Spread.mass I (fun i => V i ∩ X) := by
  have he := sum_le_sum h
  rw [sum_const_nat (m:=r) (fun _ _ => rfl),← mul_sum,Nat.mul_comm X.card] at he
  apply he.trans
  apply Nat.mul_le_mul_left
  apply le_of_eq
  calc
    _ = ∑ x ∈ X, ∑ i ∈ I, if x ∈ V i then 1 else (0 : ℕ) := by simp
    _ = ∑ i ∈ I, ∑ x ∈ X, if x ∈ V i then 1 else (0 : ℕ) := sum_comm
    _ = _ := by
      unfold Spread.mass
      apply sum_congr rfl
      intro i _
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      congr 1
      ext x
      simp [and_comm]

theorem first_mass (h : CapSample P O I T V B) (ha : O.card = r)
    (hd : ∀ x ∈ O, r ≤ C*(I.filter fun i => x ∈ V i).card) :
    r^2 ≤ C*Spread.mass I V := by
  have hu : Spread.mass I (fun i => V i ∩ O) = Spread.mass I V := by
    exact sum_congr rfl fun i hi => congrArg Finset.card (inter_eq_left.mpr (h.observers _ hi))
  have he := mass_lower O I V hd
  rwa [hu,ha,← sq] at he

end CapSample

end Directions.BandGap.Lift

