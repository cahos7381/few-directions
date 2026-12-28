module

public import Directions.NearMinimum.SpreadTrace

/-!
# Counting equal traces by ordered pairs of triangle rows
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

namespace Spread

variable {I : Finset ℕ} {R : ℕ → Finset Key} {P S O X Y : Finset ℂ}
    {D : Finset ℝ} {i j n r k b q c m N H J K L T W s α β : ℕ}
    {A B : Shape} {z u : Coeff} {p l x y : ℂ} {w μ t : ℝ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {Q : ℕ × ℂ → Coeff}

    {U V : ℕ → Finset ℂ} {d : Tri} {G : ℕ × ℂ → Finset ℂ}

def support (a : Diagram P I) (X : Finset ℂ) := I.filter fun i => (a.d i).pts ⊆ X

theorem shared (a : Diagram P I) (hx : Rich.trace P X) (hy : Rich.trace P Y)
    (hi : i ∈ support a X) (hj : j ∈ support a X)
    (hi' : i ∈ support a Y) (hj' : j ∈ support a Y) (hn : i ≠ j) : X = Y := by
  obtain ⟨hi,h₁⟩ := mem_filter.mp hi
  obtain ⟨hj,h₂⟩ := mem_filter.mp hj
  apply hx.five hy
  apply (a.many i hi j hj hn).trans
  exact card_le_card (subset_inter (union_subset h₁ h₂)
    (union_subset (mem_filter.mp hi').2 (mem_filter.mp hj').2))
namespace Traces

open Rich
variable {a : Diagram P I} {d₀ : Table I R n q} (h : Traces a d₀ F O G H)
include h

theorem first (he : e ∈ F) : e.1 ∈ support a (G e) :=
  mem_filter.mpr ⟨(d₀.event.mp (h.events he)).1,h.core e he⟩

theorem cost (e : ℕ × ℂ) : rate G F e ≤ (support a (G e)).card := by
  apply card_le_card_of_injOn Prod.fst
  · intro f hf
    obtain ⟨hf,heq⟩ := mem_filter.mp hf
    rw [←heq]
    exact h.first hf
  intro f hf g hg hij
  obtain ⟨hf,h₁⟩ := mem_filter.mp hf
  obtain ⟨hg,h₂⟩ := mem_filter.mp hg
  exact h.rigid f hf g hg hij (h₁.trans h₂.symm)

theorem diagonal (j : ℕ) :
    (F.filter (fun e => j ∈ (support a (G e)).erase e.1)).card ≤ I.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro e he
    exact (d₀.event.mp (h.events (mem_filter.mp he).1)).1
  intro e he f hf hij
  obtain ⟨he,hj⟩ := mem_filter.mp he
  obtain ⟨hf,hj'⟩ := mem_filter.mp hf
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  have hh := h.first hf
  change e.1 = f.1 at hij
  rw [←hij] at hh
  exact h.rigid e he f hf hij (shared a (h.kind _ he) (h.kind _ hf)
    (h.first he) hj hh (mem_erase.mp hj').2 hne.symm)

theorem sum_cost : ∑ e ∈ F, rate G F e ≤ 2*I.card^2 := by
  have hc (e) (he : e ∈ F) : rate G F e ≤
      (∑ j ∈ I, if j ∈ (support a (G e)).erase e.1 then 1 else 0) + 1 := by
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
    have hs : (support a (G e)).erase e.1 ⊆ I := (erase_subset ..).trans (filter_subset ..)
    rw [filter_mem_eq_inter,inter_eq_right.mpr hs,card_erase_add_one (h.first he)]
    exact h.cost e
  apply le_trans (sum_le_sum hc)
  rw [sum_add_distrib,sum_comm,sum_const,smul_eq_mul,mul_one,two_mul]
  refine Nat.add_le_add ?_ (d₀.total_count h.events)
  rw [sq,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro j _
  rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
  exact h.diagonal j

end Traces

end Spread

end Views

end Directions
