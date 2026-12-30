module

public import Lift30.Background.Rigidity.CloseSharpMirror

/-!
# All broken steps land at the same terminal fibre
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v α β δ : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J d : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

variable {U B C : Finset ℂ}
open Turn.Margin

open Turn.Neck Turn.Run


theorem Pair.shadow_arc (f : Pair S r d δ) (hw : IsPrimitiveRoot w (2*r))
    (hc : choices S d=forward w r) : shadow S d=arc w (r+1) := by
  have hr := f.width
  apply eq_of_subset_of_card_le _ (by rw [f.shadow_size,size_arc hw (by omega)])
  intro x hx
  by_cases he : x^2=1
  · rcases sq_eq_one_iff.mp he with rfl|rfl
    · exact mem_arc.mpr ⟨0,by omega,pow_zero _⟩
    exact mem_arc.mpr ⟨r,by omega,half_neg hw hr⟩
  have hm : x∈choices S d := choices_mem.mpr ⟨mem_image.mp hx,he⟩
  rw [hc,forward_mem hw] at hm
  obtain ⟨i,hi,rfl⟩ := hm
  exact mem_arc.mpr ⟨i,by have := mem_Ico.mp hi;omega,rfl⟩

theorem Pair.finish (f : Pair S r d δ) (hw : IsPrimitiveRoot (g^d) (2*r))
    (hc : choices S d=forward (g^d) r) (hb : x∈breaks S g) :
    x^d= -1 ∨ (x*g)^d= -1 := by
  obtain ⟨hx,he⟩ := mem_breaks.mp hb
  have ha : x^d∈shadow S d := mem_image_of_mem _ hx
  rw [f.shadow_arc hw hc] at ha
  obtain ⟨i,hi,hi'⟩ := mem_arc.mp ha
  have hj : (x*g)^d=(g^d)^(i+1) := by rw [mul_pow,←hi',pow_succ]
  by_cases hi₀ : i=r
  · exact .inl (hi'.symm.trans (hi₀ ▸ half_neg hw f.width))
  by_cases h' : i+1=r
  · exact .inr (hj.trans (h' ▸ half_neg hw f.width))
  have hk : (x*g)^d∈choices S d := by
    rw [hc,hj];exact positive hw (mem_Ico.mpr ⟨by omega,by omega⟩)
  exact (he ((f.recovered (choices_mem.mp hk).2).mpr hk)).elim

theorem Pair.at_most (f : Pair S r d δ) (hg : IsPrimitiveRoot g (2*r*d))
    (hc : choices S d=forward (g^d) r) : (breaks S g).card≤d := by
  have hw := primitive_step hg f.width f.pos
  have hn := hg.ne_zero f.hp.ne'
  have hb : (-1:ℂ)∈roots (2*r) := signs f.width (by simp)
  refine le_trans ?_ (lift_fibre f.width f.pos hb).le
  apply card_le_card_of_injOn (fun x => if x^d= -1 then x else x*g)
  · intro x hx
    have ha := f.sub (mem_breaks.mp hx).1
    dsimp only
    split
    · exact mem_filter.mpr ⟨ha,by assumption⟩
    rename_i h
    exact mem_filter.mpr ⟨mul_mem_roots f.hp ha ((mem_roots f.hp).mpr hg.pow_eq_one),
      (f.finish hw hc hx).resolve_left h⟩
  intro x hx y hy he
  obtain ⟨ha,hb⟩ := mem_breaks.mp hx
  obtain ⟨ha',hb'⟩ := mem_breaks.mp hy
  dsimp only at he
  split_ifs at he
  · exact he
  · exact (hb' (he ▸ ha)).elim
  · exact (hb (he.symm ▸ ha')).elim
  exact mul_right_cancel₀ hn he

end Turn.Rim

end Directions
