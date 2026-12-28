module

public import Directions.Occupancy.TenthAnchors

/-!
# Charging repeated occurrences of one conic to pairs of rows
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

variable {D : Finset ℝ} {P S O X : Finset ℂ} {z u : Coeff}
    {B : ℕ → Finset ℂ} {Q : ℕ × ℂ → Coeff} {A : ℕ × ℂ → Finset ℂ}

namespace Scene

variable {a : Scene S P D} {b : Table I R n q}

namespace Pull

open Table
variable (p : Pull a b E O Q A H)

include p

theorem index (he : e ∈ E) : e.1 ∈ I := (b.event.mp (p.events he)).1

theorem distinct (he : e ∈ E) (hf : f ∈ E) (heq : e.1 = f.1)
    (hg : General X) (hc : 5 ≤ X.card)
    (hu : ∀ x ∈ X, eval x (Q e) = 0) (hv : ∀ x ∈ X, eval x (Q f) = 0) : e = f :=
  p.identify _ he _ hf heq _ (Subset.refl _) (p.many _ he)
    (fun x hx => extends_zero (p.nz _ he) hg hc hv hu (p.zero _ he x hx))

theorem away (hi : i ∈ I) (hj : j ∈ I) (hd : i+2 ≤ j ∨ j+2 ≤ i) :
    ((fiber E i).filter (fun e => j ∈ a.support I (Q e))).card ≤ 1 := by
  let F := (fiber E i).filter (fun e => j ∈ a.support I (Q e))
  have h (e) (he : e ∈ F) : e ∈ E ∧ e.1 = i ∧ ∀ x ∈ a.tri i ∪ a.tri j, eval x (Q e) = 0 := by
    obtain ⟨he,hj⟩ := mem_filter.mp he
    obtain ⟨he,hi⟩ := mem_filter.mp he
    refine ⟨he,hi,fun x hx => ?_⟩
    rcases mem_union.mp hx with hx|hx
    · exact p.vertex _ he _ (by rwa [hi])
    exact (mem_filter.mp hj).2 _ hx
  apply card_le_one.mpr
  intro e he f hf
  obtain ⟨he,hei,he'⟩ := h _ he
  obtain ⟨hf,hfi,hf'⟩ := h _ hf
  have hs := union_subset (a.tri_sub (p.rows _ hi)) (a.tri_sub (p.rows _ hj))
  exact p.distinct he hf (hei.trans hfi.symm) (a.g.gen.mono hs)
    (a.distinct_triples (p.rows _ hi) (p.rows _ hj) hd) he' hf'

theorem support_row (hi : i ∈ I) :
    ∑ e ∈ fiber E i, (a.support I (Q e)).card ≤ 4*I.card := by
  let W := Icc (i-1) (i+1)
  have hw : W.card ≤ 3 := by rw [show W = Icc _ _ from rfl,Nat.card_Icc];omega
  have hb (j) (hj : j ∈ I) : ((fiber E i).filter (fun e => j ∈ a.support I (Q e))).card ≤
      1+(if j ∈ W then I.card else 0) := by
    split_ifs with h
    · exact ((card_filter_le ..).trans (b.fiber_count p.events i)).trans (Nat.le_add_left ..)
    simp only [W,mem_Icc,not_and] at h
    rw [add_zero]
    exact p.away hi hj (by omega)
  have hs : (I.filter (· ∈ W)).card ≤ 3 := (card_le_card (show I.filter (· ∈ W) ⊆ W from
    fun _ h => (mem_filter.mp h).2)).trans hw
  have he (e : ℕ × ℂ) (_ : e ∈ fiber E i) : (a.support I (Q e)).card =
      ∑ j ∈ I, if j ∈ a.support I (Q e) then 1 else 0 := by
    rw [←sum_filter,show I.filter (· ∈ a.support I (Q e)) = a.support I (Q e) by
      ext j;simp [support],sum_const,smul_eq_mul,mul_one]
  have hh := sum_le_sum hb
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hh
  rw [sum_congr rfl he,sum_comm]
  simp_rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
  exact hh.trans (by linarith only [Nat.mul_le_mul_right I.card hs])

theorem support_total :
    (∑ e ∈ E, (a.support I (Q e)).card) ≤ 4*I.card^2 := by
  rw [rowsum (fun _ he => p.index he)]
  apply (sum_le_card_nsmul _ _ _ (fun _ hi => p.support_row hi)).trans
  rw [smul_eq_mul]
  exact le_of_eq (by ring)

end Pull

end Scene

end Views

end Directions
