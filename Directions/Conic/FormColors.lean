module

public import Directions.Conic.FormRail

/-!
# The product labels must alternate
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


structure Alternating (W : ℕ → ℂ) (n : ℕ) (s t : ℂ) : Prop where
  one : W 0=1
  nz : ∀ j, j<n → W j≠0
  init : W 0*W 1=s
  next : ∀ j, j+2<n → (W j*W (j+1)=s ∧ W (j+1)*W (j+2)=t) ∨
    (W j*W (j+1)=t ∧ W (j+1)*W (j+2)=s)

theorem Alternating.initial (h : Alternating W n s t) (hn : 3≤n) :
    W 1=s ∧ W 2=t/s := by
  have hi := h.init
  rw [h.one,one_mul] at hi
  refine ⟨hi,?_⟩
  have ht : W 1*W 2=t := by
    rcases h.next 0 (by omega) with hh|hh
    · exact hh.2
    have he : s=t := h.init.symm.trans hh.1
    exact hh.2.trans he
  rw [←hi,←ht,mul_div_cancel_left₀ _ (h.nz _ (by omega))]

theorem Rail.alternating (o : Rail P i M F) (ha : At P i a) (hb : At P (i+1) b) :
    Alternating (F ∘ M) P.card (label F a) (label F b) ∨
    Alternating (F ∘ M) P.card (label F b) (label F a) := by
  have h (j : ℕ) (hj : j+2<P.card) :
      (F (M j)*F (M (j+1))=(label F a : ℂ) ∧ F (M (j+1))*F (M (j+2))=(label F b : ℂ)) ∨
      (F (M j)*F (M (j+1))=(label F b : ℂ) ∧ F (M (j+1))*F (M (j+2))=(label F a : ℂ)) := by
    have hn : F (M j)*F (M (j+1))≠F (M (j+1))*F (M (j+2)) := by
      intro he
      rw [mul_comm] at he
      have he' := F.injective (mul_left_cancel₀ (o.nz (by omega)) he)
      have := o.inj (by omega) hj he'
      omega
    rcases o.product ha hb (j:=j) (by omega) with hl|hl <;>
      rcases o.product ha hb (j:=j+1) hj with hr|hr
    · exact (hn (hl.trans hr.symm)).elim
    · exact .inl ⟨hl,hr⟩
    · exact .inr ⟨hl,hr⟩
    exact (hn (hl.trans hr.symm)).elim
  have := o.big
  rcases o.product ha hb (j:=0) (by omega) with he|he
  · exact .inl ⟨o.start,fun _ hj => o.nz hj,he,h⟩
  exact .inr ⟨o.start,fun _ hj => o.nz hj,he,fun _ hj => (h _ hj).symm⟩

end Turn.Shapes

end Directions
