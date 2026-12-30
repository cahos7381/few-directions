/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ElekesParallel
public import Lift30.Incidence.ElekesSix
/-!
# Six points on a conic, allowing only a parallel pair in the degenerate alternative
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open Literal

variable {P X : Finset ℂ} {D : ℕ}

def QuadraticTrace (P : Finset ℂ) : Prop :=
  ∃ a b c d e f : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
    ∀ z ∈ P, a*z.re^2+b*z.re*z.im+c*z.im^2+d*z.re+e*z.im+f = 0

def ParallelPair (P : Finset ℂ) : Prop :=
  ∃ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ c ≠ d ∧
    ∀ z ∈ P, a*z.re+b*z.im = c ∨ a*z.re+b*z.im = d

theorem quadratic_of_general (hg : General P) (hn : 3 ≤ P.card)
    (he : OnConic P) : QuadraticTrace P := by
  obtain ⟨a,b,c,d,e,f,h,h'⟩ := he
  refine ⟨a,b,c,d,e,f,?_,h'⟩
  by_contra! hz
  obtain ⟨rfl,rfl,rfl⟩ := hz
  simp only [zero_mul,zero_add,ne_eq,not_true_eq_false,false_or] at h h'
  have hd : d ≠ 0 ∨ e ≠ 0 := by
    by_contra! hh
    obtain ⟨rfl,rfl⟩ := hh
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < P.card by omega)
    simp at h
    exact h (by simpa using h' x hx)
  have := hg.line_card hd h'
  omega

theorem ParallelPair.quadratic (h : ParallelPair P) : QuadraticTrace P := by
  obtain ⟨a,b,c,d,hn,_,h⟩ := h
  refine ⟨a^2,2*a*b,b^2,-a*(c+d),-b*(c+d),c*d,?_,?_⟩
  · rcases hn with ha|hb
    · exact Or.inl (pow_ne_zero _ ha)
    exact Or.inr (Or.inr (pow_ne_zero _ hb))
  intro z hz
  have hz' : (a*z.re+b*z.im-c)*(a*z.re+b*z.im-d)=0 :=
    mul_eq_zero.mpr ((h z hz).imp sub_eq_zero.mpr sub_eq_zero.mpr)
  linear_combination hz'

theorem ParallelRich.six (h : ParallelRich P 1 5) :
    ∃ X ⊆ P, X.card = 6 ∧ ParallelPair X := by
  obtain ⟨a,b,hb,h⟩ := h
  rcases h with ⟨c,hc⟩|⟨C,hc,he⟩
  · obtain ⟨X,hX,hx⟩ := exists_subset_card_eq (show 6 ≤ _ from hc)
    refine ⟨X,hX.trans (filter_subset _ _),hx,a,b,c,c+1,hb,by linarith,?_⟩
    exact fun z hz => Or.inl (mem_filter.mp (hX hz)).2
  obtain ⟨c,hc,d,hd,hcd⟩ := one_lt_card.mp hc
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq (he c hc)
  obtain ⟨B,hB,hb'⟩ := exists_subset_card_eq (he d hd)
  have hdis : Disjoint A B := disjoint_left.mpr fun z hx hy =>
    hcd ((mem_filter.mp (hA hx)).2.symm.trans (mem_filter.mp (hB hy)).2)
  refine ⟨A ∪ B,union_subset (hA.trans (filter_subset _ _)) (hB.trans (filter_subset _ _)),
    by rw [card_union_of_disjoint hdis,ha,hb'],a,b,c,d,hb,hcd,?_⟩
  intro z hz
  exact (mem_union.mp hz).imp (fun hx => (mem_filter.mp (hA hx)).2)
    (fun hy => (mem_filter.mp (hB hy)).2)

theorem LinearChief.six_strong (h : LinearChief) {C : ℝ} (hc : 0 < C) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card →
      ((slopes P).card : ℝ) ≤ C*P.card →
      ∃ X ⊆ P, X.card = 6 ∧ QuadraticTrace X ∧ (NoThreeCollinear X ∨ ParallelPair X) := by
  obtain ⟨D,hD⟩ := exists_nat_gt (C+2)
  have hd : 2 ≤ D := by exact_mod_cast (show (2:ℝ) ≤ D by linarith)
  obtain ⟨N,hN⟩ := h.parallel hd 1 5
  refine ⟨N+2*D+6,?_⟩
  intro P hn hm
  rw [card_slopes] at hm
  have hm' : (lines P).card ≤ D*P.card := by
    exact_mod_cast hm.trans (mul_le_mul_of_nonneg_right (show C ≤ D by linarith)
      (Nat.cast_nonneg P.card))
  rcases hN P (by omega) hm' with ⟨A,hA,hg,he,ha,_⟩|ht
  · obtain ⟨X,hX,hx⟩ := exists_subset_card_eq (show 6 ≤ A.card by omega)
    exact ⟨X,hX.trans hA,hx,quadratic_of_general (hg.mono hX) (by omega) (conic_subset hX he),
      Or.inl (no_three_iff.mpr (hg.mono hX))⟩
  obtain ⟨X,hX,hx,hp⟩ := ht.six
  exact ⟨X,hX,hx,hp.quadratic,Or.inr hp⟩

end Directions.BandGap.Lift

