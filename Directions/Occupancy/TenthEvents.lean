module

public import Directions.Occupancy.LookTrim
public import Directions.Occupancy.SweepFamily

/-!
# Pairs of a row and an incident line in the projected shape table
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

variable {I : Finset ℕ} {R : ℕ → Finset Key} {q n h k j i L H T U : ℕ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {l : ℂ}

namespace Table

variable (a : Table I R n q)

def events (H : ℕ) := (I ×ˢ a.band 1 H).filter fun e => ST.Hit e.2 (a.pos e.1)

def mult (e : ℕ × ℂ) := ST.degree a.points e.2

def hits (e : ℕ × ℂ) := (a.lens e.1 e.2).card

theorem event : e ∈ a.events H ↔
    e.1 ∈ I ∧ e.2 ∈ a.lines ∧ ST.Hit e.2 (a.pos e.1) ∧ 1 ≤ a.mult e ∧ a.mult e < H := by
  simp only [events,band,mult,mem_filter,mem_product]
  tauto

theorem event_sum (H : ℕ) (f : ℕ × ℂ → ℕ) :
    (∑ e ∈ a.events H, f e) = ∑ i ∈ I, ∑ l ∈ a.star i (a.band 1 H), f (i,l) := by
  rw [events,sum_filter,sum_product]
  exact sum_congr rfl fun _ _ => (sum_filter ..).symm

theorem event_cost (H : ℕ) :
    a.energy (a.band 1 H) = ∑ e ∈ a.events H, a.mult e * a.hits e := by
  rw [a.event_sum]
  rfl

theorem event_bounded (he : e ∈ a.events H) : a.hits e ≤ q :=
  a.cap e.1 (a.event.mp he).1 (a.change e.2)

theorem events_tail (ht : 0 < T) (ht' : T^2 ≤ I.card) (H : ℕ) :
    T^2*(a.events H |>.filter fun e => T ≤ a.mult e).card ≤ 290*I.card^2 := by
  have he : (a.events H |>.filter fun e => T ≤ a.mult e).card =
      ST.inc a.points (a.band T H) := by
    rw [←a.stars]
    have hh : (∑ e ∈ a.events H, if T ≤ a.mult e then 1 else 0) =
        ∑ i ∈ I, (a.star i (a.band T H)).card := by
      rw [a.event_sum]
      apply sum_congr rfl
      intro i _
      rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
      apply congrArg Finset.card
      apply Finset.ext
      intro l
      rw [mem_filter,star,mem_filter,star,mem_filter,band,mem_filter,band,mem_filter]
      unfold mult
      exact ⟨fun h => ⟨⟨h.1.1.1,h.2,h.1.1.2.2⟩,h.1.2⟩,
        fun h => ⟨⟨⟨h.1.1,(show 1 ≤ T from ht).trans h.1.2.1,h.1.2.2⟩,h.2⟩,h.1.2.1⟩⟩
    rwa [←sum_filter,sum_const,smul_eq_mul,mul_one] at hh
  rw [he]
  exact a.restricted ht ht' (filter_subset ..) (fun _ hl => (mem_filter.mp hl).2.1)

def fiber (E : Finset (ℕ × ℂ)) (i : ℕ) := E.filter fun e => e.1 = i

theorem rowsum {g : ℕ × ℂ → ℕ} (he : ∀ e ∈ E, e.1 ∈ I) :
    (∑ e ∈ E, g e) = ∑ i ∈ I, ∑ e ∈ fiber E i, g e :=
  (sum_fiberwise_of_maps_to (g := Prod.fst) he g).symm

theorem row_others (he : e ∈ a.events H) :
    ∃ j ∈ I, j ≠ e.1 ∧ ST.Hit e.2 (a.pos j) := by
  obtain ⟨i,hi,j,hj,hij,hu,hv⟩ := a.two _ (a.event.mp he).2.1
  by_cases h : i = e.1
  · exact ⟨j,hj,h ▸ hij.symm,hv⟩
  exact ⟨i,hi,h,hu⟩

theorem row_fixed (he : e ∈ fiber (a.events H) i) (hf : f ∈ fiber (a.events H) i)
    (hj : j ∈ I) (hn : j ≠ i) (h₁ : ST.Hit e.2 (a.pos j)) (h₂ : ST.Hit f.2 (a.pos j)) : e = f := by
  obtain ⟨he,hi⟩ := mem_filter.mp he
  obtain ⟨hf,hu⟩ := mem_filter.mp hf
  have ht := (a.event.mp he).2.2.1
  have hv := (a.event.mp hf).2.2.1
  have hm := (a.event.mp he).1
  rw [hi] at ht hm
  rw [hu] at hv
  exact Prod.ext (hi.trans hu.symm) (ST.line_unique h₁ ht h₂ hv (fun h => hn (a.pos_inj hj hm h)))

end Table

end Views

end Directions
