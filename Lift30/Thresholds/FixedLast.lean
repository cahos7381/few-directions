/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.FixedTail
public import Lift30.Thresholds.FixedTraceField
/-!
# Sharp last failures of the periodic law over real cyclotomic fields
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

theorem Largest.period [FiniteDimensional ℚ K] (h : Largest K t) :
    periodBound K=t :=
  le_antisymm (h.upper _ (periodBound_admissible K)) h.admissible.le_periodBound

theorem not_small_offset (hu : 4≤q) (hd : q∣t) (hr : 1≤r) (hr' : r≤2)
    (hs : 2≤s) : ¬Offset (t+r) q s := by
  rw [add_comm t,offset_add hd]
  intro ho
  obtain ⟨k,hk,_,he⟩ := (offset_iff (by omega) (by omega)).mp ho
  have := Nat.le_mul_of_pos_left q (show 0<2*k-1 by omega)
  omega

theorem not_twin_four : ¬TwinOrder 4 := by
  rintro ⟨_,e,h₁,ho,hd⟩
  have h₂ := Nat.le_of_dvd (by decide) hd
  obtain ⟨u,hu⟩ := ho
  have : e=3 := by omega
  rw [this] at hd
  exact absurd hd (by decide)

theorem trace_possible (ht : 6≤t) (hd : 6∣t) (hw : IsPrimitiveRoot w t)
    (hr : 1≤r) (hr' : r≤2) :
    Possible (realCyclo w) (t+r) s ↔ s=3 ∨ (s=4 ∧ r=2) := by
  have he : Even t := even_iff_two_dvd.mpr (dvd_trans (by decide : 2∣6) hd)
  constructor
  · rintro (h|⟨h,h'⟩|⟨q,ha,h⟩)
    · exact .inl h
    · omega
    have hh : q=4 ∨ q∣t := by
      rcases (trace_orders ht he hw).mp ha with h|rfl|h
      · exact .inl h
      · exact .inr hd
      exact .inr h.2
    rcases hh with rfl|hdiv
    · rcases h with ⟨_,h⟩|⟨_,h,_⟩
      · unfold Offset at h
        omega
      exact (not_twin_four h).elim
    rcases h with ⟨hs,h⟩|⟨_,_,h⟩
    · exact (not_small_offset ha.1 hdiv hr hr' (by omega) h).elim
    exact (not_small_offset ha.1 hdiv hr hr' (by decide) h).elim
  rintro (h|⟨h,h'⟩)
  · exact .inl h
  exact .inr (.inl ⟨h,by omega⟩)

theorem trace_late (ht : 6≤t) (hd : 6∣t) (hw : IsPrimitiveRoot w t)
    (hr : 1≤r) (hr' : r≤2) :
    Late (realCyclo w) (t+r) s ↔ s=3 ∨ s=4 ∨ (s=6 ∧ r=2) := by
  have ha : Admissible (realCyclo w) t := ⟨by omega,w,hw,trace_mem (by omega) hw⟩
  unfold Late
  rw [trace_possible ht hd hw hr hr']
  constructor
  · rintro (h|⟨_,_⟩|⟨_,he,_⟩)
    · omega
    · omega
    rw [even_iff_two_dvd] at he
    omega
  rintro (rfl|rfl|⟨rfl,rfl⟩)
  · exact .inl (.inl rfl)
  · rcases (show r=1 ∨ r=2 by omega) with rfl|rfl
    · exact .inr (.inl ⟨rfl,.inl (by simpa using ha)⟩)
    exact .inl (.inr ⟨rfl,rfl⟩)
  exact .inr (.inr ⟨rfl,even_iff_two_dvd.mpr (by omega),by simpa using ha⟩)

theorem trace_best (ht : 6≤t) (hd : 6∣t) (hw : IsPrimitiveRoot w t)
    [FiniteDimensional ℚ (realCyclo w)] :
    best (realCyclo w) (t+1)=3 ∧ best (realCyclo w) (t+2)=4 := by
  have h₁ := (trace_possible ht hd hw (by decide : 1≤1) (by decide)).mp
    (best_possible (realCyclo w) (t+1))
  have h₂ := (trace_possible ht hd hw (by decide : 1≤2) (by decide)).mp
    (best_possible (realCyclo w) (t+2))
  have := best_even (realCyclo w) (by omega : 2∣t+2)
  omega

theorem Five.last_counts (h : Five) :
    ∃ N : ℕ, ∀ t r m s : ℕ, N≤t → 6∣t → 1≤r → r≤2 → 3≤s → m+s=2*(t+r) →
      ∀ w : ℂ, IsPrimitiveRoot w t →
      (FrameCount (realCyclo w) (t+r) m ↔ s=3 ∨ s=4 ∨ (s=6 ∧ r=2)) ∧
      (FieldCount (realCyclo w) (t+r) m ↔ s=3 ∨ s=4 ∨ (s=6 ∧ r=2)) := by
  obtain ⟨N,hN⟩ := h.late_counts
  refine ⟨max N 6,?_⟩
  intro t r m s hn hd hr hr' hs hm w hw
  obtain ⟨hL,_⟩ := realCyclo_degree (by omega) hw
  have he : Even t := even_iff_two_dvd.mpr (by omega)
  have hp := (largest_trace (by omega) he hw).period
  have hl := hN (t+r) m s (by omega) hs hm (realCyclo w) (by omega)
  rw [trace_late (by omega) hd hw hr hr'] at hl
  exact hl

theorem Five.last_minimum (h : Five) :
    ∃ N : ℕ, ∀ t : ℕ, N≤t → 6∣t → ∀ w : ℂ, IsPrimitiveRoot w t →
      ∃ _ : FiniteDimensional ℚ (realCyclo w), periodBound (realCyclo w)=t ∧
        best (realCyclo w) (t+1)=3 ∧ best (realCyclo w) (t+2)=4 ∧
        ∀ r, 1≤r → r≤2 →
          IsLeast {m | FrameCount (realCyclo w) (t+r) m} (2*t-2) ∧
          IsLeast {m | FieldCount (realCyclo w) (t+r) m} (2*t-2) := by
  obtain ⟨N,hN⟩ := h.last_counts
  refine ⟨max N 6,?_⟩
  intro t hn hd w hw
  obtain ⟨hL,_⟩ := realCyclo_degree (by omega) hw
  have he : Even t := even_iff_two_dvd.mpr (by omega)
  have hp := (largest_trace (by omega) he hw).period
  obtain ⟨h₁,h₂⟩ := trace_best (by omega) hd hw
  refine ⟨hL,hp,h₁,h₂,?_⟩
  intro r hr hr'
  have hf := (hN t r (2*t-2) (2*r+2) (by omega) hd hr hr' (by omega)
    (by omega) w hw).2.mpr (by omega)
  have hmin : IsLeast {m | FrameCount (realCyclo w) (t+r) m} (2*t-2) := by
    refine ⟨hf.frame,?_⟩
    intro m hm
    by_contra! hl
    have := (hN t r m (2*(t+r)-m) (by omega) hd hr hr' (by omega)
      (by omega) w hw).1.mp hm
    omega
  exact ⟨hmin,hf,fun _ h => hmin.2 (FieldCount.frame h)⟩

end Directions.BandGap.Lift.Drop

