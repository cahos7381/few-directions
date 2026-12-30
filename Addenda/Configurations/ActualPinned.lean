module

public import Addenda.Configurations.ActualChart

/-!
# A finite set of normalized real configurations with algebraic coordinates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Actual

open scoped Classical
open Scale Transfer Gauge Atlas
variable {ι : Type} [Fintype ι] {f : ι → ℂ} {P Q : Finset ℂ} {a b c : ℂ} {n m : ℕ}

def fixed (n : ℕ) : Set (Finset ℂ) :=
  {P | P.card=n ∧ General P ∧ 2*(lines P).card+2<Tight.width n ∧ 0∈P ∧ 1∈P ∧ I∈P}

def readOff (p : ListPair ι) : Finset ℂ := univ.image fun i => ⟨(p.1 i).re,(p.2 i).re⟩

theorem read_real (f : ι → ℂ) : readOff (xs f,ys f)=univ.image f := by
  unfold readOff
  apply image_congr
  intro i _
  exact Complex.ext (ofReal_re _) (ofReal_re _)

theorem pins (h : P∈fixed n) : 2<n := by
  obtain ⟨rfl,_,_,h₀,h₁,hI⟩ := h
  exact two_lt_card.mpr ⟨0,h₀,1,h₁,I,hI,zero_ne_one,I_ne_zero.symm,fun h => by simpa using congrArg Complex.im h⟩

theorem as_sample (h : P∈fixed n) : ∃ f : Fin n → ℂ,
    univ.image f=P ∧ (xs f,ys f)∈allModels (Fin n) := by
  have hn := pins h
  obtain ⟨hc,hg,hm,h₀,h₁,hI⟩ := h
  obtain ⟨f,hf,rfl⟩ := list_of_card hc
  obtain ⟨o,_,ho⟩ := mem_image.mp h₀
  obtain ⟨i,_,hi⟩ := mem_image.mp h₁
  obtain ⟨j,_,hj⟩ := mem_image.mp hI
  have ht := real_sample hf hg (by simpa using hn) (by simpa using hm)
  refine ⟨f,rfl,?_⟩
  simp only [allModels,Set.mem_iUnion]
  exact ⟨o,i,j,ht,by simp [anchored,xs,ys,ho,hi,hj]⟩

theorem fixed_finite (n : ℕ) : (fixed n).Finite := by
  apply ((all_finite (Fin n)).image readOff).subset
  intro P hp
  obtain ⟨f,rfl,hf⟩ := as_sample hp
  exact ⟨_,hf,read_real f⟩

def algebraic (P : Finset ℂ) :=
  ∀ z∈P, IsAlgebraic ℚ z.re ∧ IsAlgebraic ℚ z.im

theorem reflect {r : ℝ} (h : IsAlgebraic ℚ (r:ℂ)) : IsAlgebraic ℚ r :=
  (isAlgebraic_algebraMap_iff (R:=ℚ) (A:=ℂ) (S:=ℝ) ofReal_injective).mp h

theorem fixed_algebraic (h : P∈fixed n) : algebraic P := by
  obtain ⟨f,rfl,hf⟩ := as_sample h
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  obtain ⟨h₁,h₂⟩ := all_algebraic hf i
  exact ⟨reflect h₁,reflect h₂⟩

end Actual

end Directions
