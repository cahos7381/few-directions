module

public import Directions.Conic.JamisonSpectrum

/-!
# Numbering the vertices along a two-direction path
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


structure Row (P : Finset ℂ) (i : ℕ) (M : ℕ → ℂ) : Prop where
  reg : Regular P
  two : vacancies P i=2
  mem : ∀ j, j<P.card → M j∈P
  pos : ∀ j, j<P.card → slot P i (M j)=j

theorem number (hP : Regular P) (hv : vacancies P i=2) : ∃ M, Row P i M := by
  have he (j : ℕ) : ∃ x, j<P.card → x∈P ∧ slot P i x=j := by
    by_cases hj : j<P.card
    · obtain ⟨x,hx,hl⟩ := mem_image.mp ((slot_range hP i).symm.subset (mem_range.mpr hj))
      exact ⟨x,fun _ => ⟨hx,hl⟩⟩
    exact ⟨0,fun h => False.elim (hj h)⟩
  choose M hM using he
  exact ⟨M,hP,hv,fun j hj => (hM j hj).1,fun j hj => (hM j hj).2⟩

namespace Row
variable (o : Row P i M)
include o

theorem recover (hx : x∈P) : M (slot P i x)=x := by
  have h := mem_range.mp ((slot_range o.reg i).subset (mem_image_of_mem _ hx))
  exact slot_inj o.reg i (o.mem _ h) hx (o.pos _ h)

theorem inj (hj : j<P.card) (hk : k<P.card) (he : M j=M k) : j=k := by
  rw [←o.pos _ hj,he,o.pos _ hk]

theorem link (hj : j+1<P.card) : (M j,M (j+1))∈chain P i := by
  have he : j∈gaps P i (slot P i) := by
    rw [gap_all o.reg o.two,slot_range o.reg,consecutive_range,mem_range]
    omega
  obtain ⟨x,y,hx,he,he'⟩ := mem_gaps.mp he
  obtain ⟨hu,hv⟩ := chain_vertices o.reg hx
  rwa [←show M j=x from he ▸ o.recover hu,←show M (j+1)=y from he' ▸ o.recover hv] at hx

end Row

end Turn.Shapes

end Directions
