/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.DropFourPole
public import Directions.Occupancy.Fresh

/-!
# The complete direction spectrum over an arbitrary real field

The order 6 denotes an integral realization. Its trace belongs to every
field. At 2n−4 it suffices to track a single additional pole and the
signed pentagon colouring alongside the two elliptic candidates.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Phase Corona Literal

def OrderFour (n t : ℕ) : Prop :=
  (Even n ∧ t=6) ∨ (Offset n t 4 ∨ TwinOrder t ∧ Offset n t 2) ∨
  t=n-1 ∨ (5 ∣ n ∧ t=n)

def OrderAll (n m t : ℕ) : Prop :=
  (2*n ≤ m+3 ∧ m ≤ n.choose 2 ∧ t=6) ∨
  (m+4=2*n ∧ OrderFour n t) ∨
  (m+5≤2*n ∧ OrderFive n m t)

def SpectrumAll (K : IntermediateField ℚ ℝ) (n m : ℕ) : Prop :=
  ∃ t, OrderAll n m t ∧ Admissible K t

variable {n m t d : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

theorem four_necessary (hg : General P) (hp : Over K P) (hn : 10^6 ≤ P.card)
    (hm : (lines P).card+4=2*P.card) (ha : ∃ F : PlaneMap, Alternatives (P.image F)) :
    ∃ t, OrderFour P.card t ∧ Admissible K t := by
  have hel : FourEllipse K P.card → ∃ t, OrderFour P.card t ∧ Admissible K t := by
    rintro ⟨t,ht,h⟩
    exact ⟨t,.inr (.inl h),ht⟩
  rcases Nat.even_or_odd P.card with he|ho
  · exact ⟨6,.inl ⟨he,rfl⟩,six_admissible K⟩
  obtain ⟨F,hF⟩ := ha
  have hc := card_image_of_injective P F.injective
  have hl := card_lines_affine F P
  rcases hF with hd|hr|hh|⟨p,h,hu⟩
  · have he : EllipseOrCentre P := ⟨F,fun _ hx => hd _ (mem_image_of_mem F hx)⟩
    rcases he.cases with he|⟨p,hp',he⟩
    · exact hel (four_ellipse hp he (by omega) ho hm)
    obtain ⟨hd,ha⟩ := pentagon_admissible hg hp hp' he (by omega) hm ho
    exact ⟨_,.inr (.inr (.inr ⟨hd,rfl⟩)),ha⟩
  · have ht := para_lower hr
    rw [←card_lines] at ht
    omega
  · have ht := hyperbola_even (hg.image_affine F) (by omega) (by omega) hh
    rw [hc] at ht
    exact (Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr ht)).elim
  rcases four_outlying hg hp hn ho hm hu with ht|ht
  · exact hel ht
  exact ⟨_,.inr (.inr (.inl rfl)),ht⟩

theorem OrderFour.field (ht : OrderFour n t) (ha : Admissible K t)
    (hn : 9 ≤ n) (hm : m+4=2*n) : FieldCount K n m := by
  rcases Nat.even_or_odd n with he|ho
  · exact sample_field K (integer_even (by omega) he hm)
  rcases ht with ⟨he,_⟩|hel|rfl|⟨hd,rfl⟩
  · exact (Nat.not_even_iff_odd.mpr ho he).elim
  · exact FourEllipse.field ⟨t,ha,hel⟩ (by omega) hm
  · exact solo_field hn hm ho ha
  exact pentagon_field (by omega) hm ho hd ha

theorem SpectrumAll.field (h : SpectrumAll K n m) (hn : 9 ≤ n) : FieldCount K n m := by
  obtain ⟨t,ht,ha⟩ := h
  rcases ht with ⟨hl,hu,_⟩|⟨hm,ht⟩|⟨hm,ht⟩
  · exact sample_field K (integer_high (by omega) hl hu)
  · exact ht.field ha hn hm
  apply SpectrumFive.field _ hn hm
  rcases ht with ⟨_,⟨k,hk,hs,he⟩|⟨q,r,hf,rfl⟩⟩|⟨hb,he,rfl⟩
  · exact .inl (.inl ⟨k,t,hk,ha,hs,he⟩)
  · exact .inl (.inr ⟨q,r,hf,ha⟩)
  exact .inr ⟨hb,he,ha⟩

theorem Five.all (h : Five) :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → ∀ K : IntermediateField ℚ ℝ,
      (FrameCount K n m ↔ SpectrumAll K n m) ∧
      (FieldCount K n m ↔ SpectrumAll K n m) := by
  obtain ⟨N,hN⟩ := h
  refine ⟨max N (10^6),?_⟩
  intro n m hn K
  have hf : FrameCount K n m → SpectrumAll K n m := by
    rintro ⟨P,rfl,hg,hp,rfl⟩
    rw [card_slopes]
    have he := no_three_iff.mp hg
    by_cases hh : 2*P.card ≤ (lines P).card + 3
    · exact ⟨6,.inl ⟨hh,lines_le_choose P,rfl⟩,six_admissible K⟩
    have ha := hN P he (by omega) (by omega)
    by_cases hm : (lines P).card+4=2*P.card
    · obtain ⟨t,ht,hu⟩ := four_necessary he hp (by omega) hm ha
      exact ⟨t,.inr (.inl ⟨hm,ht⟩),hu⟩
    have hl : (lines P).card+5≤2*P.card := by omega
    obtain ⟨t,ht,hu⟩ := (spectrum_alternatives hp he (by omega) hl ha).order
    exact ⟨t,.inr (.inr ⟨hl,ht⟩),hu⟩
  have ht : SpectrumAll K n m → FieldCount K n m := fun hw => hw.field (by omega)
  exact ⟨⟨hf,fun hw => (ht hw).frame⟩,fun hw => hf hw.frame,ht⟩

theorem Five.all_degrees (h : Five) :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → ∀ d : ℕ,
      (HasCount FrameCount n m d ↔ ∃ t, 4≤t ∧ OrderAll n m t ∧ t.totient ≤ 2*d) ∧
      (HasCount FieldCount n m d ↔ ∃ t, 4≤t ∧ OrderAll n m t ∧ t.totient ≤ 2*d) := by
  obtain ⟨N,hN⟩ := h.all
  refine ⟨N,?_⟩
  intro n m hn d
  have hf : HasCount FrameCount n m d → ∃ t, 4≤t ∧ OrderAll n m t ∧ t.totient ≤ 2*d := by
    rintro ⟨K,hK,hd,he⟩
    obtain ⟨t,ht,ha,w,hw,htrace⟩ := (hN n m hn K).1.mp he
    have hp := Nat.le_of_dvd (by have := Module.finrank_pos (R:=ℚ) (M:=K);omega)
      (degree_dvd K (by omega) hw htrace)
    exact ⟨t,ha,ht,by omega⟩
  have ht : (∃ t, 4≤t ∧ OrderAll n m t ∧ t.totient ≤ 2*d) → HasCount FieldCount n m d := by
    rintro ⟨t,ht,hs,hφ⟩
    obtain ⟨K,hK,ha,hd⟩ := least_trace_field ht
    exact ⟨K,hK,by omega,(hN n m hn K).2.mpr ⟨t,hs,ha⟩⟩
  exact ⟨⟨hf,fun he => (ht he).frame⟩,fun he => hf he.frame,ht⟩

end Directions.BandGap.Lift.Drop
