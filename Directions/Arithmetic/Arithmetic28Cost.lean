module

public import Directions.Arithmetic.Arithmetic28Budget

/-!
# Least field degree for a direction budget or an exact direction count

The least degree for a budget M is half the least Euler totient in two
explicit intervals. The result is uniform for n ≤ M ≤ 751 n / 500.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical

namespace Directions

open Arithmetic

/-- Either arbitrary directions in a K-frame, K-coordinates, or K-coordinates
on an ellipse give the same minimum degree. -/
theorem jamison_least_degree :
    ∃ N : ℕ, ∀ n M : ℕ, N≤n → n≤M → 500*M≤751*n →
      ∃ h : ℕ, Window n M h ∧ (∀ t, Window n M t → h.totient≤t.totient) ∧
        2*(h.totient/2)=h.totient ∧
        IsLeast {d : ℕ | HasBudget FrameCount n M d} (h.totient/2) ∧
        IsLeast {d : ℕ | HasBudget FieldCount n M d} (h.totient/2) ∧
        IsLeast {d : ℕ | HasBudget EllipseCount n M d} (h.totient/2) := by
  obtain ⟨N,H⟩ := principal_spectrum
  refine ⟨max N 2000,?_⟩
  intro n M hn hM hm
  obtain ⟨h,hw,hmin⟩ := Window.minimum n M hM
  obtain ⟨ha,hd⟩ := hw.least_field (by omega) hm
  have hlow : ∀ d, HasBudget FrameCount n M d → h.totient/2≤d := by
    rintro d ⟨K,hk,rfl,m,hl,hc⟩
    obtain ⟨t,ht,hφ⟩ := (H n m (by omega) (by omega) K hc).window (by omega) hm hl
    have := (hmin t ht).trans hφ
    omega
  exact ⟨h,hw,hmin,hd,⟨ha.field.frame,fun _ hs => hlow _ hs⟩,
    ⟨ha.field,fun _ hs => hlow _ (HasBudget.frame hs)⟩,
    ⟨ha,fun _ hs => hlow _ (HasBudget.field hs).frame⟩⟩

theorem jamison_degree_bound :
    ∃ N : ℕ, ∀ n M d : ℕ, N≤n → 500*M≤751*n → HasBudget FrameCount n M d →
      n ≤ (64*Nat.log 2 (Nat.log 2 M)+80)*d := by
  obtain ⟨N,H⟩ := principal_spectrum
  refine ⟨max N 2000,?_⟩
  rintro n M d hn hm ⟨K,hk,rfl,m,hl,hc⟩
  obtain ⟨t,ht,hφ⟩ := (H n m (by omega) (by omega) K hc).window (by omega) hm hl
  obtain ⟨h1,h2⟩ := ht.bounds
  have hlog := Nat.log_mono_right (b:=2) (Nat.log_mono_right (b:=2) h2)
  calc
    n ≤ 2*t := h1
    _ ≤ 2*((16*Nat.log 2 (Nat.log 2 t)+20)*t.totient) :=
      Nat.mul_le_mul_left _ (totient_loglog t (by omega))
    _ ≤ 2*((16*Nat.log 2 (Nat.log 2 M)+20)*(2*Module.finrank ℚ K)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) hφ)
    _ = _ := by ring

namespace Arithmetic

/-- An exact direction count may retain an exceptional centred order. -/
def SpectralOrder (n m t : ℕ) : Prop :=
  4≤t ∧ ((∃ k, 0<k ∧ n≤k*t ∧ m+t=2*(k*t)) ∨
    ∃ q h, Feasible n m q h ∧ t=2*(q*h))

def HasCount (count : IntermediateField ℚ ℝ → ℕ → ℕ → Prop) (n m d : ℕ) : Prop :=
  ∃ (K : IntermediateField ℚ ℝ) (_ : FiniteDimensional ℚ K),
    Module.finrank ℚ K≤d ∧ count K n m

variable {n m t d : ℕ} {K : IntermediateField ℚ ℝ}

theorem SpectrumTest.order (hs : SpectrumTest K n m) :
    ∃ t, SpectralOrder n m t ∧ Admissible K t := by
  rcases hs with ⟨k,t,hk,ht,hu,he⟩|⟨q,h,hf,ha⟩
  · exact ⟨t,⟨ht.1,.inl ⟨k,hk,hu,he⟩⟩,ht⟩
  exact ⟨_,⟨ha.1,.inr ⟨q,h,hf,rfl⟩⟩,ha⟩

theorem SpectralOrder.realize (hs : SpectralOrder n m t) (hd : t.totient≤2*d)
    (hm : m+5≤2*n) : HasCount FieldCount n m d := by
  obtain ⟨K,hk,ha,he⟩ := least_trace_field hs.1
  refine ⟨K,hk,by omega,SpectrumTest.field ?_ hm⟩
  rcases hs.2 with ⟨k,hk,hn,he⟩|⟨q,h,hf,rfl⟩
  · exact .inl ⟨k,t,hk,ha,hn,he⟩
  exact .inr ⟨q,h,hf,ha⟩

theorem HasCount.frame (hs : HasCount FieldCount n m d) :
    HasCount FrameCount n m d := by
  obtain ⟨K,hk,hd,hc⟩ := hs
  exact ⟨K,hk,hd,hc.frame⟩

end Arithmetic

/-- Existence over a field of degree at most d for an exact direction count m. -/
theorem jamison_degree_spectrum :
    ∃ N : ℕ, ∀ n m : ℕ, N≤n → 500*m≤751*n → ∀ d : ℕ,
      (HasCount FrameCount n m d ↔ ∃ t, SpectralOrder n m t ∧ t.totient≤2*d) ∧
      (HasCount FieldCount n m d ↔ ∃ t, SpectralOrder n m t ∧ t.totient≤2*d) := by
  obtain ⟨N,H⟩ := principal_spectrum
  refine ⟨max N 2000,?_⟩
  intro n m hn hm d
  have h1 : HasCount FrameCount n m d → ∃ t, SpectralOrder n m t ∧ t.totient≤2*d := by
    rintro ⟨K,hk,hd,hc⟩
    obtain ⟨t,ht,ha,w,hw,he⟩ := (H n m (by omega) hm K hc).order
    have hp := Nat.le_of_dvd (by have := Module.finrank_pos (R:=ℚ) (M:=K);omega)
      (degree_dvd K (by omega) hw he)
    exact ⟨t,ht,by omega⟩
  have h2 : (∃ t, SpectralOrder n m t ∧ t.totient≤2*d) → HasCount FieldCount n m d := by
    rintro ⟨t,ht,hφ⟩
    exact ht.realize hφ (by omega)
  exact ⟨⟨h1,fun hs => (h2 hs).frame⟩,⟨fun hs => h1 hs.frame,h2⟩⟩

end Directions
