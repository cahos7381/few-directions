/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.DropIsolated
/-!
# Absolute degree law up to the last seven directions
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Literal

def Seven : Prop :=
  ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
    (lines P).card + 7 ≤ 2*P.card → EllipseOrCentre P

namespace Seven

theorem reduces (h : Seven) :
    ∃ N : ℕ, ∀ n M : ℕ, N ≤ n → M + 7 ≤ 2*n → Reduces FrameCount n M := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,?_⟩
  rintro n M hn hM K m hl ⟨P,rfl,hg,hp,rfl⟩
  rw [card_slopes] at hl ⊢
  have he := no_three_iff.mp hg
  exact hp.spectrum he (hN P he hn (by omega)) (by omega)

theorem spectrum (h : Seven) :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → m + 7 ≤ 2*n → ∀ K : IntermediateField ℚ ℝ,
      (FrameCount K n m ↔ SpectrumTest K n m) ∧
      (FieldCount K n m ↔ SpectrumTest K n m) := by
  obtain ⟨N,hN⟩ := h.reduces
  refine ⟨N,?_⟩
  intro n m hn hm K
  have hs := hN n m hn hm
  have ht : SpectrumTest K n m → FieldCount K n m := fun hw => hw.field (by omega)
  exact ⟨⟨hs K m le_rfl,fun hw => (ht hw).frame⟩,hs.field K m le_rfl,ht⟩

theorem degree_spectrum (h : Seven) :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → m + 7 ≤ 2*n → ∀ d : ℕ,
      (HasCount FrameCount n m d ↔ ∃ t, SpectralOrder n m t ∧ t.totient ≤ 2*d) ∧
      (HasCount FieldCount n m d ↔ ∃ t, SpectralOrder n m t ∧ t.totient ≤ 2*d) := by
  obtain ⟨N,hN⟩ := h.reduces
  refine ⟨N,?_⟩
  intro n m hn hm d
  have hf : HasCount FrameCount n m d → ∃ t, SpectralOrder n m t ∧ t.totient ≤ 2*d := by
    rintro ⟨K,hK,hd,he⟩
    obtain ⟨t,ht,ha,w,hw,htrace⟩ := (hN n m hn hm K m le_rfl he).order
    have hp := Nat.le_of_dvd (by have := Module.finrank_pos (R:=ℚ) (M:=K);omega)
      (degree_dvd K (by omega) hw htrace)
    exact ⟨t,ht,by omega⟩
  have ht : (∃ t, SpectralOrder n m t ∧ t.totient ≤ 2*d) → HasCount FieldCount n m d := by
    rintro ⟨t,ht,hφ⟩
    exact ht.realize hφ (by omega)
  exact ⟨⟨hf,fun he => (ht he).frame⟩,fun he => hf he.frame,ht⟩

theorem minimum (h : Seven) :
    ∃ N : ℕ, ∀ n M : ℕ, N ≤ n → n ≤ M → M + 7 ≤ 2*n →
      IsLeast {d | HasBudget FieldCount n M d} (degree n M) ∧
      IsLeast {d | HasBudget FrameCount n M d} (degree n M) ∧
      IsLeast {d | HasBudget ConvexCount n M d} (degree n M) ∧
      IsLeast {d | HasBudget EllipseCount n M d} (degree n M) ∧
      Stair.Optimal n M (degree n M) := by
  obtain ⟨N,hN⟩ := h.reduces
  refine ⟨max 60000000000000 N,?_⟩
  intro n M hn hM hm
  have hr := hN n M (by omega) hm
  obtain ⟨hf,ho⟩ := solve inclField hr.field (by omega) hM hm
  obtain ⟨hw,ho'⟩ := solve inclFrame hr (by omega) hM hm
  obtain ⟨hv,ho''⟩ := solve inclConvex (redConvex (by omega) hm) (by omega) hM hm
  rw [ho'.eq ho] at hw
  rw [ho''.eq ho] at hv
  refine ⟨hf,hw,hv,?_,ho⟩
  obtain ⟨t,ht,he,-⟩ := ho
  have hd : degree n M = t.totient / 2 := by change 2*degree n M = _ at he;omega
  refine ⟨hd.symm ▸ (ht.attain (by omega) hm).1,?_⟩
  exact fun d he => hf.2 (HasBudget.field he)

/-- One threshold on total size, independent of the number of layers. -/
theorem isolated (h : Seven) :
    ∃ N : ℕ, ∀ p t : ℕ, 0 < p → 7 ≤ t → N ≤ p*t → Even t → Isolated p t →
      Minimum p t (t.totient/2) ∧
      ∀ (P : Finset ℂ) (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K],
        General P → Over K P → P.card = p*t → (lines P).card ≤ (2*p-1)*t →
        2*Module.finrank ℚ K ≤ t.totient → ∃ F, Full P K p t F := by
  obtain ⟨N,hN⟩ := h.minimum
  obtain ⟨M,hM⟩ := h
  refine ⟨max N M,?_⟩
  intro p t hp ht hn hev hu
  have hf := Nat.le_mul_of_pos_left t hp
  have hfit := Nat.mul_le_mul_right t (show p ≤ 2*p-1 by omega)
  have hb : (2*p-1)*t + 7 ≤ 2*(p*t) := by rw [Nat.sub_mul,one_mul,mul_assoc];omega
  obtain ⟨hl,hfr,hv,he,ho⟩ := hN _ _ (by omega) hfit hb
  have hd : 2*(t.totient/2) = t.totient := Nat.mul_div_cancel' (even_iff_two_dvd.mp
    (Nat.totient_even (by omega)))
  have hd' := ho.eq (hu.optimal hp hd)
  rw [hd'] at hl hfr hv he ho
  have hs : ∀ (P : Finset ℂ) (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K],
        General P → Over K P → P.card = p*t → (lines P).card ≤ (2*p-1)*t →
        2*Module.finrank ℚ K ≤ t.totient → ∃ F, Full P K p t F := by
    intro P K hK hg hP hn' hm hφ
    have hr := hM P hg (by omega) (by omega)
    exact hu.full hp ht hev hg hP hr hn' hm hφ
  refine ⟨⟨hd',hl,hfr,hv,he,ho,fun ha hm => hu.eq_order hp ha (by omega),?_⟩,hs⟩
  intro P K hK hg hP hn' hφ hm
  obtain ⟨_,hF⟩ := hs P K hg hP hn' hm (by omega)
  exact hF.directions

end Seven

end Directions.BandGap.Lift.Drop
