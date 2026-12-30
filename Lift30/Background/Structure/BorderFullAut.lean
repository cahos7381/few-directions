module

public import Lift30.Background.Structure.BorderFullMotion

/-!
# A reflection survives exactly for equal-length rows
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Margin

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)


theorem Short.mirror (o : Short g p q r N) :
    (block g p q r).image (Symmetry.reflection (g^(p+q+r-1)))=block g p q r ↔ p=q := by
  have hp := o.long
  have hq := o.short
  have hl := o.lower
  have hu := o.upper
  have ha := o.bounds
  have hg := o.prim.norm'_eq_one o.positive.ne'
  have hd := large_step o.prim le_rfl
  constructor
  · intro h
    have h₁ : g^(p-1)∈block g p q r := mem_block.mpr (.inl ⟨_,by omega,rfl⟩)
    have ht := mem_image_of_mem (Symmetry.reflection (g^(p+q+r-1))) h₁
    rw [h,Shapes.flip hg (by omega),show p+q+r-1-(p-1)=q+r by omega] at ht
    rcases mem_block.mp ht with ⟨i,hi,he⟩|⟨i,hi,he⟩ <;>
      have := hd.inj (unit_ne hg) (by omega) (by omega) he <;> omega
  intro h
  apply fixes_of_into
  intro x hx
  rcases mem_block.mp hx with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · exact mem_block.mpr (.inr ⟨q-1-i,by omega,by
      rw [Shapes.flip hg (by omega),show p+r+(q-1-i)=p+q+r-1-i by omega]⟩)
  exact mem_block.mpr (.inl ⟨q-1-i,by omega,by
    rw [Shapes.flip hg (by omega),show p+q+r-1-(p+r+i)=q-1-i by omega]⟩)

theorem Short.aut (o : Short g p q r N) :
    (automorphisms (block g p q r)).ncard=if p=q then 2 else 1 := by
  by_cases h : p=q
  · have ha : automorphisms (block g p q r)=
        {AffineEquiv.refl ℝ ℂ,Symmetry.reflection (g^(p+q+r-1))} := by
      ext L
      simp only [automorphisms,Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
      refine ⟨fun h' => (o.rigid o h').2,?_⟩
      rintro (rfl|rfl)
      · exact image_id
      exact o.mirror.mpr h
    rw [ha,ite_eq_left h]
    have ht := distinct_motion one_ne_zero (pow_ne_zero (p+q+r-1) (o.prim.ne_zero o.positive.ne'))
    rw [Symmetry.rotation_one] at ht
    exact Set.ncard_pair ht
  have ha : automorphisms (block g p q r)={AffineEquiv.refl ℝ ℂ} := by
    ext L
    simp only [automorphisms,Set.mem_ofPred_eq,Set.mem_singleton_iff]
    constructor
    · intro he
      rcases (o.rigid o he).2 with hf|hf
      · exact hf
      subst L
      exact (h (o.mirror.mp he)).elim
    rintro rfl
    exact image_id
  rw [ha,Set.ncard_singleton,ite_eq_right h]

end Turn.Margin

end Directions
