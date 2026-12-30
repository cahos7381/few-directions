/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapMarksTraffic
public import Lift30.Incidence.CapMarksSpan

/-!
# Global concentration of marked pairs for a bounded number of points per line

The original full loci and the original marked pairs are used without
modification. A threshold strictly above twice the line bound guarantees
individual general position throughout the dyadic summation.
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift.CapMarks

open Grid Corners Views Views.Spread Observers Wiring Wiring.Sectors
variable {P X : Finset ℂ} {F : Finset (Finset ℂ)} {B k t r A C : ℕ}

theorem bright_general (hb : LineBound P B) (ht : 2*B < t) (hx : X ∈ bright P k t) :
    General X := by
  obtain ⟨hf,hw⟩ := in_bright.mp hx
  exact (hb.mono hf.sub).general_of_conic hf.conic (ht.trans_le (hw.trans (picked_le P X k)))

theorem intersections (hg : ∀ X∈F, General X) (hh : ∀ X∈F, Full P X) :
    totalHits F ^ 2 ≤ P.card*(4*F.card^2 + totalHits F) := by
  have h := weighted F P id (fun _ => 1) (fun X hx => (hh _ hx).sub)
  simp only [id_eq,sum_const,smul_eq_mul,mul_one,one_pow] at h
  apply h.trans
  apply Nat.mul_le_mul_left
  have hs (X) (hx : X∈F) : (∑ Y∈F, (X∩Y).card)≤4*F.card+X.card := by
    have hr (Y) (hy : Y∈F) : (X∩Y).card≤4+(if X=Y then X.card else 0) := by
      split
      next he => rw [he,inter_self];omega
      next he => by_contra! ht;exact he (full_same (hh X hx) (hh Y hy) (hg _ hx) (hg _ hy) (by omega))
    apply (sum_le_sum hr).trans_eq
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm]
    simp [hx]
  apply (sum_le_sum hs).trans_eq
  rw [sum_add_distrib,sum_const,smul_eq_mul,totalHits]
  ring

theorem large_incidence (hb : LineBound P B) (hr : 2*B < r) (ht : 36*P.card≤r^2) :
    8*totalHits (family P r) ≤ 9*P.card := by
  let F := family P r
  have hh (X) (hx : X∈F) := in_family.mp hx
  have hg (X) (hx : X∈F) : General X :=
    (hb.mono (hh X hx).1.sub).general_of_conic (hh X hx).1.conic (hr.trans_le (hh X hx).2)
  have he := intersections hg (F:=F) (fun X hx => (hh X hx).1)
  have ht' : r*F.card≤totalHits F := by
    rw [mul_comm,←smul_eq_mul,←sum_const]
    exact sum_le_sum fun _ hx => (hh _ hx).2
  have hp := Nat.pow_le_pow_left ht' 2
  rw [mul_pow] at hp
  have hf := (Nat.mul_le_mul_right (F.card^2) ht).trans hp
  change 8*totalHits F ≤ 9*P.card
  by_cases hz : totalHits F=0
  · simp [hz]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hz)
  linarith only [hf,he]

theorem heavy_score (hb : LineBound P B) (hr : 2*B < t) (ht : 36*P.card ≤ t^2) (k : ℕ)
    (hm : ∀ X, Full P X → General X → A*X.card ≤ P.card) :
    A * score P k t ≤ 2*P.card^2 := by
  have hh (X) (h : X ∈ bright P k t) :
      A*(marks P X k).card^2 ≤ P.card*X.card := by
    apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card (marks_sub P X k)) 2))
    rw [sq,← mul_assoc]
    exact Nat.mul_le_mul_right _ (hm X (in_bright.mp h).1 (bright_general hb hr h))
  rw [score,mul_sum]
  apply (sum_le_sum hh).trans
  rw [← mul_sum]
  have hsub : bright P k t ⊆ family P t := filter_subset ..
  have he := Nat.mul_le_mul_left P.card (sum_le_sum_of_subset (f:=card) hsub)
  have hl := large_incidence hb hr ht
  unfold totalHits at hl
  linarith only [he,Nat.mul_le_mul_left P.card hl,Nat.zero_le (P.card^2)]

theorem score_tail (hb : LineBound P B) (hs : Set.InjOn re ↑P) (hk : 0 < k)
    (hm : ∀ X, Full P X → General X → A*X.card ≤ P.card) (ht : 2*B < t) :
    t*A*score P k t ≤ 2*t*P.card^2 + A*toll k*P.card^2 := by
  suffices ∀ i t : ℕ, P.card+1 ≤ t+i → 2*B < t →
      t*A*score P k t ≤ 2*t*P.card^2 + A*toll k*P.card^2 from
    this (P.card+1) t (by omega) ht
  intro i
  induction i with
  | zero =>
    intro t ht _
    have he : bright P k t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro X hX
      obtain ⟨hf,hh⟩ := in_family.mp (mem_filter.mp hX).1
      have := card_le_card hf.sub
      omega
    simp [score,he]
  | succ i ih =>
    intro t hn ht
    by_cases ha : 36*P.card ≤ t^2
    · have hs := heavy_score hb ht ha k hm
      linarith only [Nat.mul_le_mul_left t hs,Nat.zero_le (A*toll k*P.card^2)]
    have hh := ih (2*t) (by omega) (by omega)
    have hcount := counted (κ:=k) (U:=bright P k t) hs (by omega) (by omega)
      (fun _ h => (in_bright.mp h).1) (fun _ h => bright_general hb ht h) (fun _ h => (in_bright.mp h).2)
    have hc := Nat.mul_le_mul_left (2*t*A) (split_score P hk t)
    unfold toll at hh ⊢
    linarith only [hh,hc,Nat.mul_le_mul_left (32*A*k^2) hcount]

theorem score_gain (hb : LineBound P B) (hs : Set.InjOn re ↑P) (hn : 0 < P.card) (hk : 0 < k) (ht : 2*B < t)
    (ha : 4*C*toll k ≤ t) (hc : P.card^2 ≤ C*(tagged P k t).card) :
    ∃ X, Full P X ∧ General X ∧ P.card < 4*C*X.card := by
  by_contra! hm
  have htail := score_tail hb hs hk hm ht
  have hd := hc.trans (Nat.mul_le_mul_left C (tagged_le P k t))
  linarith only [htail,Nat.mul_le_mul_left (4*t) hd,Nat.mul_le_mul_right (P.card^2) ha,
    Nat.mul_pos (show 0<t by omega) (Nat.pow_pos (n:=2) hn)]

end Directions.BandGap.Lift.CapMarks
