/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitraryRadii

/-!
# Radius representatives for each admissible order
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Wheel

open LinearBound Chord
open scoped ComplexConjugate

namespace Census

/-- Data for one admissible order. -/
structure Plan (w : ℂ) (B n h : ℕ) : Prop where
  primitive : IsPrimitiveRoot w 60
  cap : 3 ≤ B
  big : 9 ≤ h
  size : n=h+2+n%2
  multiple : 30 ∣ h
  shifted : B<4+n%2 → ∃ k, h=30*k ∧ Odd k

def indices (B n h : ℕ) : Finset Index :=
  if 4+n%2 ≤ B then
    if 60 ∣ h then univ else univ.filter fun i => i.1=0
  else univ.filter fun i => i.1≠0

def pole (w : ℂ) (B n : ℕ) (i : Index) : ℂ :=
  if 4+n%2 ≤ B then lengthRep w i else w*lengthRep w i

def radialCount (B n h : ℕ) : ℕ :=
  if 4+n%2 ≤ B then if 60 ∣ h then 10 else 2 else 8

theorem count_indices (B n h : ℕ) : (indices B n h).card = radialCount B n h := by
  unfold indices radialCount
  split_ifs <;> decide

variable {P : Finset ℂ} {w p : ℂ} {B n h : ℕ} {i : Index}

namespace Plan
variable (a : Plan w B n h)
include a

theorem pos : 0 < h := by have := a.big;omega

theorem even : Even h := even_iff_two_dvd.mpr (dvd_trans (by decide : 2∣30) a.multiple)

theorem unit : ‖w‖ = 1 := a.primitive.norm'_eq_one (by decide)

theorem phase (hl : B<4+n%2) : w^h = -1 := by
  obtain ⟨k,hk,ho⟩ := a.shifted hl
  rw [hk,pow_mul,Fu.phase_half a.primitive,ho.neg_one_pow]

theorem norm_pole (i : Index) : ‖pole w B n i‖ = ‖lengthRep w i‖ := by
  unfold pole
  split
  · rfl
  rw [norm_mul,a.unit,one_mul]

theorem code_pole (i : Index) : code (pole w B n i) = if 4+n%2 ≤ B then 1 else w^2 := by
  have hr := length_real a.primitive i
  have h₁ : code (lengthRep w i) = 1 := by rw [code,hr.real,div_self hr.nz]
  unfold pole
  split
  · exact h₁
  rw [code_mul,code_unit a.unit,h₁,mul_one]

theorem valid (i : Index) : Valid h (pole w B n i) := by
  have hr := length_real a.primitive i
  refine ⟨by have := a.big;omega,a.even,?_,?_,?_⟩
  · rw [← norm_ne_zero_iff,a.norm_pole]
    exact norm_ne_zero_iff.mpr hr.nz
  · rw [a.norm_pole]
    exact hr.off
  rw [a.code_pole,mem_roots a.pos]
  split
  · rw [one_pow]
  rename_i hl
  rw [←pow_mul,Nat.mul_comm,pow_mul,a.phase (by omega)]
  norm_num

theorem primary (hi : i∈indices B n h) (hl : 4+n%2 ≤ B) :
    30∣h ∧ Fu.Golden (lengthRep w i) ∨ 60∣h ∧ Fu.Secondary (lengthRep w i) := by
  by_cases h₀ : i.1=0
  · exact Or.inl ⟨a.multiple,length_primary a.primitive h₀⟩
  refine Or.inr ⟨?_,length_secondary a.primitive h₀⟩
  by_contra h
  simp [indices,hl,h,h₀] at hi

theorem secondary (hi : i∈indices B n h) (hl : ¬4+n%2 ≤ B) : Fu.Secondary (lengthRep w i) := by
  apply length_secondary a.primitive
  simpa [indices,hl] using hi

theorem marked (hi : i∈indices B n h) (hn : P.card=n)
    (hm : B=4 → 4+n%2 ≤ B → ∃ x∈axisFive (pole w B n i) 1, x∉P) :
    Marked P B h (pole w B n i) := by
  rw [Marked,hn]
  split
  · rename_i hl
    exact ⟨1,(mem_roots a.pos).mpr (one_pow _),lengthRep w i,by rw [pole,ite_eq_left hl,one_mul],
      (length_real a.primitive i).real,a.primary hi hl,fun e => hm e hl⟩
  rename_i hl
  exact ⟨w,lengthRep w i,by rw [pole,ite_eq_right hl],(length_real a.primitive i).real,
    a.unit,a.phase (by omega),a.shifted (by omega),a.secondary hi hl⟩

theorem representative (hm : Marked P B h p) (hn : P.card=n) :
    ∃ i∈indices B n h, p^h = (pole w B n i)^h := by
  have hpow {r z : ℂ} (hr : r=z ∨ r= -z) : r^h=z^h := by
    rcases hr with rfl|e
    · rfl
    rw [e,a.even.neg_pow]
  rw [Marked,hn] at hm
  split at hm
  · rename_i hl
    obtain ⟨u,hu,r,hp,_,hg,_⟩ := hm
    have hs : ∃ i∈indices B n h, r=lengthRep w i ∨ r= -lengthRep w i := by
      rcases hg with ⟨_,hg⟩|⟨hd,hg⟩
      · have hc : Fu.Companion r (Fu.radius w 0) := hg.companion (Fu.primary_golden a.primitive)
        obtain ⟨i,hi,he⟩ := represents hc
        exact ⟨i,by unfold indices;rw [ite_eq_left hl];split <;> simp [hi],he⟩
      obtain ⟨j,_,hc⟩ := hg.companion a.primitive
      obtain ⟨i,_,he⟩ := represents hc
      exact ⟨i,by simp [indices,hl,hd],he⟩
    obtain ⟨i,hi,he⟩ := hs
    exact ⟨i,hi,by rw [hp,pole,ite_eq_left hl,mul_pow,(mem_roots a.pos).mp hu,one_mul,hpow he]⟩
  rename_i hl
  obtain ⟨u,r,hp,_,_,hu,_,hs⟩ := hm
  obtain ⟨j,hj,hc⟩ := hs.companion a.primitive
  obtain ⟨i,hi,he⟩ := represents hc
  refine ⟨i,by simp [indices,hl,hi,hj],?_⟩
  rw [hp,pole,ite_eq_right hl,mul_pow,hu,mul_pow,a.phase (by omega),hpow he]

theorem distinct {j : Index} (he : (pole w B n i)^h = (pole w B n j)^h) : i=j := by
  have ht := congrArg norm he
  rw [norm_pow,norm_pow,a.norm_pole,a.norm_pole] at ht
  exact length_injective a.primitive
    ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) a.pos.ne').mp ht)

end Plan
end Census


end Wheel

end Directions.BandGap.Lift

