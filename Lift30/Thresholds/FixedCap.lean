/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.FixedGains
/-!
# The largest direction saving for degree at most d
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

/-- The degree may be any integer up to d, so the totient is bounded
above without a divisibility condition. -/
def Eligible (d t : ℕ) : Prop := 4≤t ∧ t.totient≤2*d

def cap (d : ℕ) : ℕ := ((range (8*d^2+1)).filter (Eligible d)).sup id

theorem Eligible.le_cap (h : Eligible d t) : t≤cap d := by
  have ht : t≤8*d^2 := by nlinarith [h.2,(totient_sq t).1]
  exact le_sup (f:=id) (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)

theorem six_eligible (hd : 0<d) : Eligible d 6 := by
  exact ⟨by decide,by rw [show Nat.totient 6=2 by decide];omega⟩

theorem six_le_cap (hd : 0<d) : 6≤cap d := (six_eligible hd).le_cap

theorem cap_eligible (hd : 0<d) : Eligible d (cap d) := by
  have hn : ((range (8*d^2+1)).filter (Eligible d)).Nonempty :=
    ⟨6,mem_filter.mpr ⟨mem_range.mpr (by nlinarith),six_eligible hd⟩⟩
  obtain ⟨t,ht,he⟩ := Finset.sup_mem_of_nonempty (f:=id) hn
  unfold cap
  rw [←he]
  exact (mem_filter.mp ht).2

theorem cap_one : cap 1 = 6 := by
  apply le_antisymm _ (six_le_cap (by decide))
  unfold cap
  refine Finset.sup_le ?_
  intro t ht
  obtain ⟨hr,_,hq⟩ := mem_filter.mp ht
  have ht : t<9 := mem_range.mp hr
  interval_cases t <;> first | decide | exact absurd hq (by decide)

theorem cap_mono : Monotone cap := by
  intro d e h
  refine Finset.sup_le ?_
  intro t ht
  obtain ⟨_,hl,hq⟩ := mem_filter.mp ht
  exact Eligible.le_cap (d:=e) (t:=t) ⟨hl,by omega⟩

theorem cap_even (hd : 0<d) : Even (cap d) := by
  have ht := six_le_cap hd
  rcases Nat.even_or_odd (cap d) with h|h
  · exact h
  have h₂ : Eligible d (2*cap d) :=
    ⟨by omega,by rw [Nat.totient_two_mul_of_odd h];exact (cap_eligible hd).2⟩
  have := h₂.le_cap
  omega

theorem cap_totient (hd : 0<d) : d<(cap d).totient := by
  have ht := six_le_cap hd
  by_contra! h
  have h₂ : Eligible d (2*cap d) :=
    ⟨by omega,by rw [Nat.totient_mul_of_dvd (even_iff_two_dvd.mp (cap_even hd))];omega⟩
  have := h₂.le_cap
  omega

theorem cap_degree [FiniteDimensional ℚ K] (hk : Module.finrank ℚ K ≤ d)
    (ha : Admissible K (cap d)) : 2*Module.finrank ℚ K = (cap d).totient := by
  obtain ⟨ht,w,hw,hr⟩ := ha
  have hp := Module.finrank_pos (R:=ℚ) (M:=K)
  have hh := cap_totient (by omega : 0<d)
  exact Nat.eq_of_dvd_of_lt_two_mul (by omega) (degree_dvd K (by omega) hw hr) (by omega)

theorem admissible_eligible [FiniteDimensional ℚ K] (hk : Module.finrank ℚ K ≤ d)
    (ha : Admissible K t) : Eligible d t := by
  obtain ⟨ht,w,hw,hr⟩ := ha
  have hp := Module.finrank_pos (R:=ℚ) (M:=K)
  have := Nat.le_of_dvd (by omega) (degree_dvd K (by omega) hw hr)
  exact ⟨ht,by omega⟩

theorem periodBound_le_cap [FiniteDimensional ℚ K] (hk : Module.finrank ℚ K ≤ d) :
    periodBound K ≤ cap d :=
  (admissible_eligible hk (periodBound_admissible K)).le_cap

theorem cap_field (hd : 0<d) :
    ∃ K : IntermediateField ℚ ℝ, ∃ _ : FiniteDimensional ℚ K,
      Module.finrank ℚ K ≤ d ∧ periodBound K = cap d := by
  obtain ⟨ht,hu⟩ := cap_eligible hd
  obtain ⟨K,hK,ha,he⟩ := least_trace_field ht
  exact ⟨K,hK,by omega,le_antisymm (periodBound_le_cap (by omega)) ha.le_periodBound⟩

/-- The necessity part is uniform in the field, even before periodicity. -/
theorem OrderAll.at_top (h : OrderAll n m t) (hn : 9≤n) (hs : 6≤s)
    (hm : m+s=2*n) : s≤t ∧ (s=t → t∣n) := by
  rcases h with ⟨_,_,_⟩|⟨_,_⟩|⟨_,h⟩
  · omega
  · omega
  rcases h with ⟨_,⟨k,hk,hl,he⟩|⟨j,u,⟨_,hj,hu,hl,he⟩,rfl⟩⟩|⟨_,_,rfl⟩
  · exact ⟨by omega,fun h => ⟨k,by rw [mul_comm];omega⟩⟩
  · have h₁ := Nat.mul_le_mul_right u hj
    have h₂ : m+u=2*(j*u) := by rw [he,dir_add hj]
    have h₃ := hu.pos
    omega
  omega

theorem order_divisible (ht : 6≤t) (hn : 0<n) (hd : t∣n) :
    OrderAll n (2*n-t) t := by
  obtain ⟨k,hk⟩ := hd
  rw [mul_comm] at hk
  have hk' : 0<k := Nat.pos_of_ne_zero (fun e => by rw [e,zero_mul] at hk;omega)
  have := Nat.le_mul_of_pos_left t hk'
  exact .inr (.inr ⟨by omega,.inl ⟨by omega,.inl ⟨k,hk',hk.le,by omega⟩⟩⟩)

/-- A single threshold N works simultaneously for every number field. -/
theorem Five.fixed_sharp (h : Five) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → ∀ K : IntermediateField ℚ ℝ, ∀ [FiniteDimensional ℚ K],
      (∀ m, FrameCount K n m → 2*n≤m+periodBound K ∧
        (m+periodBound K=2*n → periodBound K∣n)) ∧
      (periodBound K∣n → FieldCount K n (2*n-periodBound K)) := by
  obtain ⟨N,hN⟩ := h.all
  refine ⟨max N 9,?_⟩
  intro n hn K hK
  have h₆ := (six_admissible K).le_periodBound
  constructor
  · intro m hm
    by_cases hu : m+6≤2*n
    · obtain ⟨t,ht,ha⟩ := (hN n m (by omega) K).1.mp hm
      have hb := ha.le_periodBound
      obtain ⟨hs,hd⟩ := ht.at_top (by omega) (by omega : 6≤2*n-m) (by omega)
      refine ⟨by omega,fun he => ?_⟩
      rw [show periodBound K=t by omega]
      exact hd (by omega)
    omega
  intro hd
  exact (hN n _ (by omega) K).2.mpr
    ⟨_,order_divisible h₆ (by omega) hd,periodBound_admissible K⟩

theorem Five.bounded_sharp (h : Five) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → ∀ d : ℕ, 0<d →
      (∀ m, HasCount FrameCount n m d → 2*n≤m+cap d ∧
        (m+cap d=2*n → cap d∣n)) ∧
      (cap d∣n → HasCount FieldCount n (2*n-cap d) d) := by
  obtain ⟨N,hN⟩ := h.fixed_sharp
  refine ⟨N,?_⟩
  intro n hn d hd
  constructor
  · rintro m ⟨K,hK,hk,hm⟩
    have hu := periodBound_le_cap hk
    obtain ⟨hl,hdiv⟩ := (hN n hn K).1 m hm
    refine ⟨by omega,fun he => ?_⟩
    rw [show cap d=periodBound K by omega]
    exact hdiv (by omega)
  intro hdiv
  obtain ⟨K,hK,hk,hb⟩ := cap_field hd
  exact ⟨K,hK,hk,by rw [←hb] at hdiv ⊢;exact (hN n hn K).2 hdiv⟩

end Directions.BandGap.Lift.Drop

