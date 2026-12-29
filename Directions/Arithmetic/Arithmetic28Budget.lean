module

public import Directions.Arithmetic.Arithmetic28Spectrum

/-!
# From the exact spectrum to the least field degree for a direction budget

The centred exception n = 2h+1 with h odd has ambient order 4h.
When changing fields is allowed, a regular polygon of order 3h,
or of order 8h/3 if 3 divides h, costs at most the same degree.
This removes the exceptional term from the minimum over fields.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical

namespace Directions.Arithmetic

open Literal

variable {K : IntermediateField ℚ ℝ} {n m M k h t q : ℕ}

def Window (n M h : ℕ) : Prop :=
  (n≤h ∧ h≤M) ∨ (n≤2*h ∧ 3*h≤M)

theorem Window.bounds (hw : Window n M h) : n≤2*h ∧ h≤M := by
  unfold Window at hw
  omega

theorem Window.attain (hw : Window n M h) (ha : Admissible K h) (hm : M+5≤2*n) :
    ∃ m≤M, FieldCount K n m := by
  rcases hw with ⟨hn,hh⟩|⟨hn,hh⟩
  · have hs : SpectrumTest K n h := .inl ⟨1,h,by decide,ha,by omega,by omega⟩
    exact ⟨h,hh,hs.field (by omega)⟩
  have hs : SpectrumTest K n (3*h) := .inl ⟨2,h,by decide,ha,hn,by omega⟩
  exact ⟨3*h,hh,hs.field (by omega)⟩

private theorem four_odd (ho : Odd h) : (4*h).totient=2*h.totient := by
  rw [show 4*h=2*(2*h) by omega,Nat.totient_mul_of_dvd (Nat.dvd_mul_right 2 h),
    Nat.totient_two_mul_of_odd ho]

theorem replace_centre (ho : Odd h) :
    ∃ t, 2*h+1≤t ∧ t≤3*h ∧ t.totient≤(4*h).totient := by
  rw [four_odd ho]
  by_cases hd : 3∣h
  · obtain ⟨s,rfl⟩ := hd
    have hs : Odd s := (Nat.odd_mul.mp ho).2
    have hphi := Nat.totient_super_multiplicative 3 s
    rw [show Nat.totient 3=2 by decide] at hphi
    refine ⟨8*s,by have := hs.pos;omega,by omega,?_⟩
    rw [show 8*s=2*(4*s) by omega,Nat.totient_mul_of_dvd (by exact ⟨2*s,by omega⟩ : 2∣4*s),
      four_odd hs]
    exact Nat.mul_le_mul_left _ hphi
  refine ⟨3*h,by have := ho.pos;omega,le_rfl,?_⟩
  rw [Nat.totient_mul (Nat.prime_three.coprime_iff_not_dvd.mpr hd)]
  exact le_rfl

/-- At least three layers would exceed the budget. -/
theorem two_layers (hn : 2000≤n) (hm : 500*m≤751*n)
    (hu : n≤k*h+1) (he : m+h=2*(k*h)) : k≤2 := by
  by_contra! hh
  have := Nat.mul_le_mul_right h (show 3≤k by omega)
  omega

theorem SpectrumTest.window [FiniteDimensional ℚ K] (hs : SpectrumTest K n m)
    (hn : 2000≤n) (hm : 500*M≤751*n) (hl : m≤M) :
    ∃ h, Window n M h ∧ h.totient ≤ 2*Module.finrank ℚ K := by
  have hd : ∀ j, Admissible K j → j.totient ≤ 2*Module.finrank ℚ K := by
    rintro j ⟨hj,w,hw,ht⟩
    exact Nat.le_of_dvd (by have := Module.finrank_pos (R:=ℚ) (M:=K);omega)
      (degree_dvd K (by omega) hw ht)
  rcases hs with ⟨k,h,hk,ha,hu,he⟩|⟨q,h,hf,ha⟩
  · have hk' := two_layers hn (by omega : 500*m≤751*n) (by omega) he
    exact ⟨h,by unfold Window;interval_cases k <;> omega,hd h ha⟩
  obtain ⟨_,hq,ho,hu,he⟩ := hf
  have hbal : m+h=2*(q*h) := by rw [he,dir_add hq]
  have hq' := two_layers hn (by omega : 500*m≤751*n) hu hbal
  obtain rfl : q=2 := by omega
  rw [show 2*(2*h)=4*h by omega] at ha
  by_cases hh : n≤2*h
  · have hphi := hd _ ha
    rw [four_odd ho] at hphi
    exact ⟨h,.inr ⟨hh,by omega⟩,by omega⟩
  obtain ⟨t,ht,ht',htφ⟩ := replace_centre ho
  exact ⟨t,.inl ⟨by omega,by omega⟩,htφ.trans (hd _ ha)⟩

/-- Exact degree d and a budget M on the number of directions. -/
def HasBudget (count : IntermediateField ℚ ℝ → ℕ → ℕ → Prop) (n M d : ℕ) : Prop :=
  ∃ (K : IntermediateField ℚ ℝ) (_ : FiniteDimensional ℚ K),
    Module.finrank ℚ K=d ∧ ∃ m≤M, count K n m

theorem HasBudget.frame {d : ℕ} (hs : HasBudget FieldCount n M d) :
    HasBudget FrameCount n M d := by
  obtain ⟨K,hk,e,m,hm,hp⟩ := hs
  exact ⟨K,hk,e,m,hm,hp.frame⟩

/-- An elliptic witness suffices when one minimizes the field degree. -/
def EllipseCount (K : IntermediateField ℚ ℝ) (n m : ℕ) : Prop :=
  ∃ P : Finset ℂ, FieldSample K P n ∧ (lines P).card=m

theorem EllipseCount.field (hs : EllipseCount K n m) : FieldCount K n m := by
  obtain ⟨P,⟨hp,hg,_,_,hc⟩,hl⟩ := hs
  exact ⟨P,hc,no_three_iff.mpr hg,hp,by rw [card_slopes,hl]⟩

theorem HasBudget.field {d : ℕ} (hs : HasBudget EllipseCount n M d) :
    HasBudget FieldCount n M d := by
  obtain ⟨K,hk,e,m,hm,hp⟩ := hs
  exact ⟨K,hk,e,m,hm,hp.field⟩

theorem Window.ellipse (hw : Window n M h) (ha : Admissible K h) (hn : 0<n)
    (hm : M+5≤2*n) : ∃ m≤M, EllipseCount K n m := by
  obtain ⟨k,hk,hh,hl⟩ : ∃ k : ℕ, 0<k ∧ n≤k*h ∧ (2*k-1)*h≤M := by
    rcases hw with h|h
    · exact ⟨1,by decide,by omega,by omega⟩
    exact ⟨2,by decide,by omega,by omega⟩
  have ht : Offset n h (2*n-(2*k-1)*h) :=
    (offset_iff hn (by have := ha.1;omega)).mpr ⟨k,hk,hh,by omega⟩
  obtain ⟨P,hp,hc⟩ := ordinary_attain ha hn ht
  exact ⟨(lines P).card,by omega,P,hp,rfl⟩

theorem Window.least_field (hw : Window n M h) (hn : 2000≤n) (hm : 500*M≤751*n) :
    HasBudget EllipseCount n M (h.totient/2) ∧ 2*(h.totient/2)=h.totient := by
  obtain ⟨K,hk,ha,hd⟩ := least_trace_field (by have := hw.bounds;omega : 4≤h)
  exact ⟨⟨K,hk,by omega,hw.ellipse ha (by omega) (by omega)⟩,by omega⟩

theorem Window.minimum (n M : ℕ) (hm : n≤M) :
    ∃ h, Window n M h ∧ ∀ t, Window n M t → h.totient≤t.totient := by
  let S := (range (M+1)).filter (Window n M)
  have hs : S.Nonempty := ⟨n,mem_filter.mpr ⟨mem_range.mpr (by omega),.inl ⟨le_rfl,hm⟩⟩⟩
  obtain ⟨h,hh,ht⟩ := exists_min_image S Nat.totient hs
  exact ⟨h,(mem_filter.mp hh).2,fun t h => ht t
    (mem_filter.mpr ⟨mem_range.mpr (by have := h.bounds;omega),h⟩)⟩

end Directions.Arithmetic
