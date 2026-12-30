module

public import Addenda.Asymptotics.Burst29Centers

/-!
# A quantitative test for new integer relations

Appending a gap to an independent tuple can fail only if the gap is near
one of finitely many quotients. The previously established margin gives
a lower bound on every positive quotient after one common rescaling.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Burst

open scoped Classical

open Steps

variable {r L K J : ℕ} {t : ℝ} {x : Fin r → ℝ}

def Free (x : Fin r → ℝ) (L K : ℕ) : Prop :=
  ∀ m : Fin r → ℤ, (∀ i, |m i| ≤ (L:ℤ)) → (∃ i, m i ≠ 0) →
    1 ≤ (K:ℝ)*|∑ i, (m i:ℝ)*x i|

abbrev Code (r L : ℕ) := Fin (r+1) → ↥(Icc (-(L:ℤ)) (L:ℤ))

def roots (x : Fin r → ℝ) (L K : ℕ) (m : Code r L) : ℝ :=
  -((K:ℝ)*L)*(∑ i : Fin r, ((m i.succ).val:ℝ)*x i) / ((m 0).val:ℝ)

theorem detected {α : Type} [Fintype α] {g : α → ℝ} (i : α) (ht : 0 ≤ t)
    (hp : 1 ≤ |g i| ∨ g i = 0) (hh : (J:ℝ)*|t-g i| ≤ 1) : Match g J t := by
  rcases le_or_gt (g i) 0 with h|h
  · apply match_zero
    apply le_trans _ hh
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [abs_of_nonneg ht]
    exact (show t ≤ t-g i by linarith only [h]).trans (le_abs_self _)
  exact match_one i (by simpa only [abs_of_pos h] using hp.resolve_right h.ne') hh

theorem extend (h : Free x L K) (hl : 0 < L) (hk : 0 < K) (hj : 0 < J)
    (ht : 0 ≤ t) (hn : ¬Match (roots x L K) J ((K:ℝ)*L*t)) :
    Free (Fin.cons t x) L (J*(K*L)) := by
  intro m hm hu
  let z : Fin r → ℤ := fun i => m i.succ
  let y := ∑ i, (z i:ℝ)*x i
  let c := (K:ℝ)*L
  have hc : 0 < c := by unfold c; positivity
  have hy : (∃ i, z i ≠ 0) → 1 ≤ (K:ℝ)*|y| :=
    h z (fun i => hm i.succ)
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Nat.cast_mul]
  change 1 ≤ (J:ℝ)*c*|(m 0:ℝ)*t+y|
  by_cases hz : m 0 = 0
  · have hw : ∃ i, z i ≠ 0 := by
      obtain ⟨i,hi⟩ := hu
      cases i using Fin.cases with
      | zero => exact False.elim (hi hz)
      | succ i => exact ⟨i,hi⟩
    rw [hz,Int.cast_zero,zero_mul,zero_add]
    apply (hy hw).trans
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.mpr hl)).trans
      (le_mul_of_one_le_left hc.le (Nat.one_le_cast.mpr hj))
  let u := (m 0:ℝ)
  have hu₀ : u ≠ 0 := by unfold u; exact_mod_cast hz
  have hu₁ : 1 ≤ |u| := by unfold u; exact_mod_cast Int.one_le_abs hz
  have hu₂ : |u| ≤ (L:ℝ) := by unfold u; exact_mod_cast hm 0
  let v : Code r L := fun i => ⟨m i,mem_Icc.mpr (abs_le.mp (hm i))⟩
  have hv : roots x L K v = -c*y/u := rfl
  have hp : 1 ≤ |roots x L K v| ∨ roots x L K v = 0 := by
    rw [hv]
    by_cases hw : ∃ i, z i ≠ 0
    · left
      rw [abs_div,abs_mul,abs_neg,abs_of_pos hc,one_le_div (abs_pos.mpr hu₀)]
      apply hu₂.trans
      have h₁ := mul_le_mul_of_nonneg_left (hy hw) (Nat.cast_nonneg (α:=ℝ) L)
      unfold c
      linarith only [h₁]
    right
    have hz' : z = 0 := funext fun i => by
      by_contra hh
      exact hw ⟨i,hh⟩
    simp [y,hz']
  by_contra! hh
  apply hn
  apply detected v (mul_nonneg hc.le ht) hp
  rw [hv,show c*t - -c*y/u = c*(u*t+y)/u by field_simp; ring,
    abs_div,abs_mul,abs_of_pos hc,← mul_div_assoc,← mul_assoc]
  exact (div_le_iff₀ (abs_pos.mpr hu₀)).mpr (by rw [one_mul]; exact hh.le.trans hu₁)

def Index (S : Finset ℝ) (M : ℕ) (d : ℝ) (i : ℕ) : Prop :=
  i+1 < S.card ∧ rank S d ≤ i+M ∧ i < rank S d+M

def Found (S : Finset ℝ) (μ d : ℝ) (r L M K : ℕ) : Prop :=
  ∃ p : Fin r → ℕ, (∀ i, Index S M d (p i)) ∧ Free (fun i => gap S μ (p i)) L K

theorem Found.zero (S : Finset ℝ) (μ d : ℝ) (L M K : ℕ) :
    Found S μ d 0 L M K := by
  refine ⟨Fin.elim0,fun i => i.elim0,?_⟩
  rintro _ _ ⟨i,_⟩
  exact i.elim0

theorem Found.cover {S : Finset ℝ} {μ d : ℝ} {M M' : ℕ}
    (h : Found S μ d r L M K) (hl : 0 < L) (hk : 0 < K) (hj : 0 < J) (hm : 0 < μ)
    (hf : ¬ Found S μ d (r+1) L (M+M') (J*(K*L))) :
    ∃ g : Code r L → ℝ, Covers S g J M' ((↑(K*L):ℝ)*μ) d := by
  obtain ⟨p,hp,hx⟩ := h
  refine ⟨roots (fun i => gap S μ (p i)) L K,?_⟩
  intro i hi ha hb
  by_contra hn
  apply hf
  refine ⟨Fin.cons i p,?_,?_⟩
  · intro a
    cases a using Fin.cases with
    | zero =>
      rw [Fin.cons_zero]
      exact ⟨hi,by omega,by omega⟩
    | succ a =>
      rw [Fin.cons_succ]
      obtain ⟨ha',hb',hc'⟩ := hp a
      exact ⟨ha',by omega,by omega⟩
  have ht : 0 ≤ gap S μ i :=
    mul_nonneg hm.le (sub_nonneg.mpr (dir_mono (Nat.le_succ _) hi))
  rw [gap,Nat.cast_mul,mul_assoc] at hn
  have he := extend hx hl hk hj ht hn
  convert he using 1
  funext a
  cases a using Fin.cases <;> simp

end Directions.BandGap.Escape28.Clock.Burst
