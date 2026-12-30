/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitrarySharp

/-!
# Exact examples at the threshold for each parity and line bound
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open LinearBound

namespace Wheel

variable {k h B d r : ℕ} {p z : ℂ}

theorem Seven.exact_ends (e : Ceiling) (hz : IsPrimitiveRoot z 30) (hk : 0 < k) :
    (ends (30*k) (z^6-z^9)).card = 14 := by
  have v := Seven.valid hz hk
  exact (e.all_bound v.pos v.nz v.off).antisymm (Seven.count_ends hz hk)

theorem Six.exact_ends (e : Ceiling) (hz : IsPrimitiveRoot z 30) (hk : 0 < k) (ho : Odd k) :
    (ends (30*k) (z^6-z^10)).card = 12 := by
  have v := Six.valid hz hk
  have hs : code (z^6-z^10) = z := by
    rw [code,div_eq_iff (by simpa only [map_ne_zero] using v.nz :
      (starRingEnd ℂ) (z^6-z^10) ≠ 0),Thirty.conjugate hz (show 10 + 5 = 15 by decide)]
    ring
  have he : (code (z^6-z^10))^(15*k) = -1 := by
    rw [hs,pow_mul,Thirty.half hz,ho.neg_one_pow]
  apply Nat.le_antisymm _ (Six.count_ends hz hk)
  rw [show 30*k=2*(15*k) by omega]
  exact e.loss (by omega) v.nz v.off he

/-- A compact assertion about both parities, keeping the same full polygon. -/
structure Pair (P : Finset ℂ) (h B₀ B₁ d : ℕ) : Prop where
  without : P.card = h+2
  withCentre : (insert 0 P).card = h+3
  cap : LineBound P B₀
  capCentre : LineBound (insert 0 P) B₁
  count : (lines P).card + d = 2*h
  countCentre : (lines (insert 0 P)).card + d = 2*h
  exceptional : ¬ EllipseOrCentre P
  exceptionalCentre : ¬ EllipseOrCentre (insert 0 P)

theorem pair_seven (e : Ceiling) (hk : 0 < k) :
    ∃ P, Pair P (30*k) 4 5 14 := by
  have hz : IsPrimitiveRoot (Apex.edge 30) 30 := Apex.edge_root (by decide)
  have v := Seven.valid hz hk
  obtain ⟨hc,hl,hd,he⟩ := v.without_centre
  have hc' := v.count
  rw [Seven.exact_ends e hz hk] at hd hc'
  exact ⟨_,hc,v.size,hl,v.five,hd,hc',he,v.nonellipse⟩

theorem pair_six (e : Ceiling) (hk : 0 < k) (ho : Odd k) :
    ∃ P, Pair P (30*k) 3 3 12 := by
  have hz : IsPrimitiveRoot (Apex.edge 30) 30 := Apex.edge_root (by decide)
  have v := Six.valid hz hk
  have hl := Six.three hz ho
  obtain ⟨hc,_,hd,he⟩ := v.without_centre
  have hc' := v.count
  rw [Six.exact_ends e hz hk ho] at hd hc'
  exact ⟨_,hc,v.size,hl.mono (subset_insert ..),hl,hd,hc',he,v.nonellipse⟩

/-- For each parity, each collinearity bound at least three and any size
cutoff, the sharp direction threshold fails if decreased by one. -/
theorem sharp_exact (e : Ceiling) (hb : 3 ≤ B) (hr : r < 2) (N : ℕ) :
    ∃ P : Finset ℂ, N ≤ P.card ∧ P.card % 2 = r ∧ LineBound P B ∧
      (lines P).card + threshold B P.card = 2*P.card + 1 ∧ ¬ EllipseOrCentre P := by
  obtain ⟨P,hp⟩ := pair_seven e (show 0 < 2*N+1 by omega)
  obtain ⟨Q,hq⟩ := pair_six e (show 0 < 2*N+1 by omega) (show Odd (2*N+1) from ⟨N,rfl⟩)
  rcases Nat.eq_zero_or_pos r with rfl|hr'
  · by_cases h₀ : B = 3
    · have := hq.without
      have := hq.count
      exact ⟨Q,by omega,by omega,hq.cap.weaken hb,by simp [threshold,h₀];omega,hq.exceptional⟩
    have := hp.without
    have := hp.count
    refine ⟨P,by omega,by omega,hp.cap.weaken (by omega),?_,hp.exceptional⟩
    unfold threshold
    split_ifs <;> omega
  by_cases h₀ : 5 ≤ B
  · have := hp.withCentre
    have := hp.countCentre
    exact ⟨insert 0 P,by omega,by omega,hp.capCentre.weaken h₀,
      by simp [threshold,h₀];omega,hp.exceptionalCentre⟩
  have := hq.withCentre
  have := hq.countCentre
  refine ⟨insert 0 Q,by omega,by omega,hq.capCentre.weaken hb,?_,hq.exceptionalCentre⟩
  unfold threshold
  split_ifs <;> omega

end Wheel

end Directions.BandGap.Lift

