module

public import Directions.Conic.FormWalk

/-!
# An explicit parametrization by two disjoint runs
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


def twinSet (g c : ℂ) (p q : ℕ) :=
  arc g p ∪ (arc g q).image (c*·)

theorem mem_twinSet : x∈twinSet g c p q ↔
    (∃ j<p, g^j=x) ∨ (∃ j<q, c*g^j=x) := by
  simp [twinSet,Phase.arc,image_image,Function.comp_def]

theorem Rail.split (o : Rail P i M F) (hw : Alternating (F ∘ M) P.card s t)
    (hs : s≠0) (ht : t≠0) (hn : P.card=p+q) (hr : q≤p) (hl : p≤q+1) :
    P.image F=twinSet (t/s) (F (M (2*(q-1)+1))) p q := by
  have hb := o.big
  ext x
  rw [mem_twinSet]
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have hj := mem_range.mp ((slot_range o.reg i).subset (mem_image_of_mem _ hy))
    let j := slot P i y
    have h : j<P.card := hj
    rw [←o.recover hy]
    change (∃ k<p, (t/s)^k=F (M j)) ∨ (∃ k<q, F (M (2*(q-1)+1))*(t/s)^k=F (M j))
    by_cases he : j%2=0
    · left
      refine ⟨j/2,by omega,?_⟩
      have hv := hw.forward (i:=j/2) (by omega)
      rw [show 2*(j/2)=j by omega] at hv
      exact hv.symm
    right
    refine ⟨q-1-j/2,by omega,?_⟩
    have hv := hw.reversed hs ht (q:=q) (i:=q-1-j/2) (by omega) (by omega)
    rw [show 2*(q-1-(q-1-j/2))+1=j by omega] at hv
    exact hv.symm
  rintro (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)
  · exact mem_image.mpr ⟨M (2*j),o.mem _ (by omega),hw.forward (by omega)⟩
  exact mem_image.mpr ⟨M (2*(q-1-j)+1),o.mem _ (by omega),hw.reversed hs ht (by omega) hj⟩

end Turn.Shapes

end Directions
