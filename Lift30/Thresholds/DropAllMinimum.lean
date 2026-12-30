/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.DropAll
/-!
# A bounded candidate search and the minimum degree for every budget
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Literal

variable {n m M t r : ℕ} {K : IntermediateField ℚ ℝ}

private theorem offset_bound (hn : 0<n) (ht : 0<t) (ho : Offset n t r) : t ≤ 2*n := by
  obtain ⟨k,hk,_,he⟩ := (offset_iff hn ht).mp ho
  have := Nat.le_mul_of_pos_left t (show 0<2*k-1 by omega)
  omega

theorem OrderAll.bound (h : OrderAll n m t) (hn : 3≤n) (ht : 4≤t) : 3*t ≤ 8*n := by
  rcases h with ⟨_,_,rfl⟩|⟨_,⟨_,rfl⟩|ho|rfl|⟨_,rfl⟩⟩|⟨hm,ht'⟩
  · omega
  · omega
  · rcases ho with ho|⟨_,ho⟩ <;>
      have := offset_bound (by omega) (by omega) ho <;> omega
  · omega
  · omega
  rcases ht' with ⟨_,⟨k,hk,_,he⟩|⟨q,s,⟨_,hq,_,_,he⟩,rfl⟩⟩|⟨_,_,rfl⟩
  · have := Nat.le_mul_of_pos_left t hk
    omega
  · have hl := Nat.mul_le_mul_right s hq
    have hb : m+s=2*(q*s) := by rw [he,dir_add hq]
    omega
  omega

theorem spectrum_bounded (hn : 3≤n) :
    SpectrumAll K n m ↔ ∃ t∈Icc 4 (8*n/3), OrderAll n m t ∧ Admissible K t := by
  constructor
  · rintro ⟨t,ht,ha⟩
    exact ⟨t,mem_Icc.mpr ⟨ha.1,by have := ht.bound hn ha.1;omega⟩,ht,ha⟩
  rintro ⟨t,_,ht,ha⟩
  exact ⟨t,ht,ha⟩

def AllowedAll (n M t : ℕ) : Prop := 4≤t ∧ ∃ m≤M, OrderAll n m t

def OptimalAll (n M d : ℕ) : Prop :=
  ∃ t, AllowedAll n M t ∧ 2*d=t.totient ∧
    ∀ u, AllowedAll n M u → t.totient ≤ u.totient

theorem AllowedAll.minimum (hn : 5≤n) (hM : n≤M) :
    ∃ t, AllowedAll n M t ∧ ∀ u, AllowedAll n M u → t.totient ≤ u.totient := by
  let S := (Icc 4 (8*n/3)).filter (AllowedAll n M)
  have hw : OrderAll n n n :=
    .inr (.inr ⟨by omega,.inl ⟨by omega,.inl ⟨1,by decide,by omega,by omega⟩⟩⟩)
  have hs : S.Nonempty := ⟨n,mem_filter.mpr
    ⟨mem_Icc.mpr (by omega),by omega,n,hM,hw⟩⟩
  obtain ⟨t,ht,hu⟩ := exists_min_image S Nat.totient hs
  refine ⟨t,(mem_filter.mp ht).2,fun u h => hu u (mem_filter.mpr ⟨mem_Icc.mpr ?_,h⟩)⟩
  obtain ⟨ha,v,_,hv⟩ := h
  have := hv.bound (by omega) ha
  omega

theorem Five.all_minimum (h : Five) :
    ∃ N : ℕ, ∀ n M : ℕ, N ≤ n → n ≤ M →
      IsLeast {d | HasBudget FieldCount n M d} (degree n M) ∧
      IsLeast {d | HasBudget FrameCount n M d} (degree n M) ∧
      OptimalAll n M (degree n M) := by
  obtain ⟨N,hN⟩ := h.all
  refine ⟨max N 5,?_⟩
  intro n M hn hM
  obtain ⟨t,ht,hmin⟩ := AllowedAll.minimum (by omega) hM
  obtain ⟨K,hK,ha,hd⟩ := least_trace_field ht.1
  have hw : HasBudget FieldCount n M (Module.finrank ℚ K) := by
    obtain ⟨_,m,hm,hb⟩ := ht
    exact ⟨K,hK,rfl,m,hm,(hN n m (by omega) K).2.mpr ⟨t,hb,ha⟩⟩
  have hl : IsLeast {d | HasBudget FrameCount n M d} (Module.finrank ℚ K) := by
    refine ⟨hw.frame,?_⟩
    rintro d ⟨L,hL,rfl,m,hm,hc⟩
    obtain ⟨u,hu,hs,w,hw',hr⟩ := (hN n m (by omega) L).1.mp hc
    have hφ := Nat.le_of_dvd (by have := Module.finrank_pos (R:=ℚ) (M:=L);omega)
      (degree_dvd L (by omega) hw' hr)
    have := (hmin u ⟨hs,m,hm,hu⟩).trans hφ
    omega
  have hf : IsLeast {d | HasBudget FieldCount n M d} (Module.finrank ℚ K) :=
    ⟨hw,fun _ hc => hl.2 (HasBudget.frame hc)⟩
  rw [degree,hf.csInf_eq]
  exact ⟨hf,hl,t,ht,hd,hmin⟩

def firstCount (K : IntermediateField ℚ ℝ) (n : ℕ) := sInf {m | SpectrumAll K n m}

theorem Five.field_minimum (h : Five) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ K : IntermediateField ℚ ℝ,
      IsLeast {m | FieldCount K n m} (firstCount K n) ∧
      IsLeast {m | FrameCount K n m} (firstCount K n) := by
  obtain ⟨N,hN⟩ := h.all
  refine ⟨max N 3,?_⟩
  intro n hn K
  have hs : {m | SpectrumAll K n m}.Nonempty := by
    have hb : 2*n≤n.choose 2+3 := by
      rw [Nat.choose_two_right]
      have hx : n*(n-1) = n*n-n := by rw [Nat.mul_sub,mul_one]
      have hy : (5:ℤ)*n ≤ (n:ℤ)*n+6 := by nlinarith [show (3:ℤ)≤n by omega]
      omega
    exact ⟨n.choose 2,6,.inl ⟨hb,le_rfl,rfl⟩,six_admissible K⟩
  have ht : IsLeast {m | SpectrumAll K n m} (firstCount K n) :=
    ⟨Nat.sInf_mem hs,fun _ hm => Nat.sInf_le hm⟩
  exact ⟨⟨(hN n _ (by omega) K).2.mpr ht.1,
      fun _ hc => ht.2 ((hN n _ (by omega) K).2.mp hc)⟩,
    (hN n _ (by omega) K).1.mpr ht.1,
      fun _ hc => ht.2 ((hN n _ (by omega) K).1.mp hc)⟩

end Directions.BandGap.Lift.Drop
