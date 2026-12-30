/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LiftNearby

/-!
# Uniform sparsity of nonhorizontal secants without a moving-line limit
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Incidence

open MeasureTheory Topology Function Rank
open Directions.LatticeGap

open Directions.ST
variable {τ c : ℤ → ℝ} {A D : Finset ℂ} {l p q : ℂ} {i j k : ℤ} {n r d : ℕ}


theorem pin_or_pack (hl : l.re ≠ 0)
    (hA : ∀ a ∈ A, Hit l a ∧ |a.im| ≤ r ∧
      ∃ i ∈ Tail.axis n, tag τ c i = a ∧ ¬remote τ c r d i) :
    A.card ≤ 2*d+1 ∨ A.card*r ≤ 2*(n+r)+1 := by
  by_cases hc : A.card ≤ 2*d+1
  · exact .inl hc
  right
  choose! f hf he hg using fun a ha => (hA a ha).2.2
  refine spaced hf fun a ha b hb hn => ?_
  by_contra hh
  apply hc
  apply pinned (i := f a) (j := f b) (l := l)
    (by rw [he a ha];exact (hA a ha).1)
    (by rw [he b hb];exact (hA b hb).1) _ hn (hg a ha)
  · exact fun x hx => ⟨(hA x hx).1,(hA x hx).2.1,f x,he x hx⟩
  have h := mark_ne hl (hA a ha).1 (hA b hb).1 hh
  rw [← he a ha,← he b hb] at h
  exact h

theorem count_short (hl : l.re ≠ 0)
    (hA : ∀ a ∈ A, Hit l a ∧ |a.im| ≤ r ∧ ∃ i ∈ Tail.axis n, tag τ c i = a)
    (k : ℕ) (hr : 10*k ≤ r) (hm : r ≤ n)
    (hd : 2*k*(2*d+1) ≤ n) (hu : 2*k*(unusual τ c r d n).card < n) :
    k*A.card ≤ n := by
  let E := (unusual τ c r d n).image (tag τ c)
  have hg : ∀ a ∈ A \ E, Hit l a ∧ |a.im| ≤ r ∧
      ∃ i ∈ Tail.axis n, tag τ c i = a ∧ ¬remote τ c r d i := by
    intro a ha
    obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
    obtain ⟨h₁,h₂,i,hi,he⟩ := hA a ha
    exact ⟨h₁,h₂,i,hi,he,fun hr => hn (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hr⟩,he⟩)⟩
  have hc : 2*k*(A \ E).card ≤ n := by
    rcases pin_or_pack hl hg with h|h
    · exact (Nat.mul_le_mul_left _ h).trans hd
    have hx := (Nat.mul_le_mul_left (A \ E).card hr).trans h
    rw [mul_comm (A \ E).card,show 10*k = 5*(2*k) by omega,mul_assoc] at hx
    omega
  have hx : 2*k*E.card < n := lt_of_le_of_lt (Nat.mul_le_mul_left _ card_image_le) hu
  have hf : 2*k*A.card ≤ 2*k*((A \ E).card+E.card) :=
    Nat.mul_le_mul_left _ (card_le_card_sdiff_add_card ..)
  rw [mul_add] at hf
  simp only [mul_assoc] at hc hx hf
  omega

def Short (D : Finset ℂ) (H : ℕ) :=
  ∀ l : ℂ, l.re ≠ 0 → (D.filter (Hit l)).card ≤ H

theorem Short.clean {H : ℕ} (h : Short D H) (ht : p.re ≠ q.re) (hc : p.im ≠ q.im) :
    Clean D H p q := by
  refine ⟨ht,h _ ?_⟩
  have hp := through_left p q
  have hq := through_right ht
  intro he
  simp only [Hit,ST.val,he,zero_mul] at hp hq
  exact hc (hp.symm.trans hq)

theorem Regular.short (h : Regular τ c) (C k : ℕ) (hk : 0 < k) :
    ∀ᶠ n in atTop, ∀ D ⊆ (Tail.axis n).image (tag τ c),
      (∀ a ∈ D, |a.im| ≤ C) → Short D (n/k) := by
  let r := max C (10*k)
  obtain ⟨d,hd⟩ := h r (2*k)
  filter_upwards [hd,eventually_ge_atTop r,eventually_ge_atTop (2*k*(2*d+1))]
    with n hu hm he D hD hc l hl
  rw [Nat.le_div_iff_mul_le hk,mul_comm]
  apply count_short hl _ k (le_max_right C _) hm he hu
  intro a ha
  obtain ⟨ha,hp⟩ := mem_filter.mp ha
  exact ⟨hp,(hc a ha).trans (by exact_mod_cast le_max_left C (10*k)),mem_image.mp (hD ha)⟩

end Directions.BandGap.Lift.Incidence
