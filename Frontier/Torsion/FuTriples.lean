/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTripleLink
public import Frontier.Torsion.FuSixSum

/-!
# Two cells of three yield simultaneous antipodes
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
open _root_.Directions.Torsion
open scoped ComplexConjugate

variable {U V A : Finset ℂ} {z w s t : ℂ} {F G : Form} {m : ℕ}

theorem fourth_torsion (hm : Odd m) (q : Fourth F G 1 t U z)
    (p : Fourth F G (-1) t V w) (hne : z≠w) (hu : ∀ x∈U,x^m=1)
    (hv : ∀ x∈V,x^m= -1) : w^(2*m)=1 ∧ z^m=w^m := by
  obtain ⟨hs,hp⟩ := q.opposite p
  have hw := p.unit
  have h (x) (hx : x∈V) : (-x)^m=1 := by rw [hm.neg_pow,hv _ hx,neg_neg]
  obtain ⟨a,b,c,h₁,h₂,h₃,rfl⟩ := card_eq_three.mp q.card
  obtain ⟨d,e,f,h₄,h₅,h₆,rfl⟩ := card_eq_three.mp p.card
  simp [h₁,h₂,h₃,h₄,h₅,h₆] at hs hp
  exact six_quotient hm (hu a (by simp)) (hu b (by simp)) (hu c (by simp))
    (h d (by simp)) (h e (by simp)) (h f (by simp)) hw hne
    (by linear_combination hp) (by linear_combination hs)

theorem Chart.extra_antipode (d : Chart A id (value F) m F G) (hs : Sign s) (ht : Sign t)
    (q : Fourth F G s t (cell A id (value F) m s t) z)
    (p : Fourth F G (-s) t (cell A id (value F) m (-s) t) w)
    (hz : z^m=s) (hw : w^m=s) : ∃ x∈A,F.Holds (-x) (-value F x) := by
  have hm : 0<2*m := by obtain ⟨a,ha⟩ := d.odd;omega
  have hu : cell A id (value F) m s t⊆A := fun _ h => (mem_cell.mp h).1
  have hv : cell A id (value F) m (-s) t⊆A := fun _ h => (mem_cell.mp h).1
  have ha : 2<A.card := by have := card_le_card hu; have := q.card;omega
  have hn := d.fourth_distinct ha hs q p
  have hf := d.toSample.defined hm ha p.unit
  have hg := p.transformed d.proper hf
  have hw' := unit_ne p.unit
  rcases seven_extra d.odd hs hz hw hn (fun _ h => (mem_cell.mp h).2.1)
      (fun _ h => (mem_cell.mp h).2.1) q.card p.card (q.opposite p).1 with h|h
  · have h' := d.transformed h
    rw [Form.scale_iff] at hg h'
    exact (sign_distinct hs (mul_right_cancel₀ (pow_ne_zero _ hw') (d.moved.inject hg h'))).elim
  have h' := d.transformed h
  have he : value F (-w)^2=value F w^2 := by
    rw [Form.scale_iff,id_eq,neg_sq] at h'
    rw [Form.scale_iff] at hg
    exact mul_left_cancel₀ ht.ne (d.moved.unique h' hg)
  have he' : value F (-w) = -value F w := by
    apply (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left
    intro e
    have H : F.Holds (-w) (value F w) := e ▸ d.holds _ (hv h)
    exact hw' (neg_eq_self.mp (d.proper.inject H hf))
  exact ⟨-w,hv h,by rw [he',neg_neg,neg_neg];exact hf⟩

theorem Chart.triples (d : Chart A id (value F) m F G) (ht : Sign t)
    (h₁ : (cell A id (value F) m 1 t).card=3)
    (h₂ : (cell A id (value F) m (-1) t).card=3) :
    ∃ x∈A,F.Holds (-x) (-value F x) := by
  obtain ⟨z,q⟩ := d.fourth (Or.inl rfl) ht h₁
  obtain ⟨w,p⟩ := d.fourth (Or.inr rfl) ht h₂
  have hu : cell A id (value F) m 1 t⊆A := fun _ h => (mem_cell.mp h).1
  have ha : 2<A.card := by have := card_le_card hu;omega
  obtain ⟨hw,hz⟩ := fourth_torsion d.odd q p (d.fourth_distinct ha (Or.inl rfl) q p)
    (fun _ h => (mem_cell.mp h).2.1) (fun _ h => (mem_cell.mp h).2.1)
  rw [mul_comm,pow_mul,←one_pow (M:=ℂ) 2] at hw
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw with h|h
  · exact d.extra_antipode (Or.inl rfl) ht q p (hz.trans h) h
  exact d.extra_antipode (Or.inr rfl) ht p (by rw [neg_neg]; exact q) h (hz.trans h)

end Fu

end Directions.BandGap.Lift
