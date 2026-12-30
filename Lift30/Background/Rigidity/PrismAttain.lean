module

public import Lift30.Background.Rigidity.PrismAssemble

/-!
# Realizing the longest run in every missing-ratio class of orders
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}

def forward (w : ℂ) (r : ℕ) := (arc w r).erase 1

theorem open_choice (hw : IsPrimitiveRoot w (2*r)) (hr : 0<r) :
    Slice (forward w r) r := by
  have hp : 0<2*r := by omega
  refine ⟨hr,?_,?_,?_⟩
  · intro x hx
    obtain ⟨hn,ha⟩ := mem_erase.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp ha
    refine sides_mem.mpr ⟨power_root hp hw.pow_eq_one _,?_⟩
    rw [Ne,sq_eq_one_iff]
    exact not_or.mpr ⟨hn,by simpa using power_separate hw hi hr⟩
  · intro x hx hy
    obtain ⟨hn,ha⟩ := mem_erase.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp ha
    obtain ⟨j,hj,h⟩ := mem_arc.mp (mem_erase.mp hy).2
    have h₀ : i≠0 := by rintro rfl;exact hn (pow_zero _)
    exact hw.pow_ne_one_of_pos_of_lt (show i+j≠0 by omega) (by omega)
      (by rw [pow_add,h,mul_inv_cancel₀ (pow_ne_zero i (hw.ne_zero hp.ne'))])
  rw [forward,card_erase_of_mem (mem_arc.mpr ⟨0,hr,pow_zero _⟩),size_arc hw (by omega)]

def exampleSet (g : ℂ) (r d : ℕ) := assemble r d (g^r) (forward (g^d) r)

theorem step_core (hg : IsPrimitiveRoot g (2*r*d)) (hr : 0<r) (hd : 0<d) :
    IsPrimitiveRoot (g^r) (2*d) := hg.pow (by positivity) (by ring)

theorem example_pair (hg : IsPrimitiveRoot g (2*r*d)) (hr : 0<r) (hd : 1<d)
    (ho : Odd d) : Pair (exampleSet g r d) r d ((g^r)^(d-1)) :=
  assemble_pair (open_choice (primitive_step hg hr (by omega)) hr) hd ho
    (step_core hg hr (by omega))

theorem attained (hg : IsPrimitiveRoot g (2*r*d)) (hr : 0<r) (hd : 1<d)
    (ho : Odd d) : arc g (cap r d)⊆exampleSet g r d := by
  have f := example_pair hg hr hd ho
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_arc.mp hx
  unfold cap at hi
  split at hi
  · rename_i he
    exact mem_union_left _ (mem_paired.mpr ⟨i,hi,.inl (by rw [he,pow_one])⟩)
  by_cases hi₀ : i=0
  · rw [hi₀,pow_zero];exact f.one
  by_cases hi' : i=r
  · exact mem_union_left _ (mem_paired.mpr ⟨1,by have := Nat.odd_iff.mp ho;omega,
      .inl (by rw [pow_one,hi'])⟩)
  refine mem_union_right _ (lifted.mpr ⟨power_root f.hp hg.pow_eq_one i,?_⟩)
  rw [←pow_mul,mul_comm i d,pow_mul]
  exact mem_erase.mpr ⟨(primitive_step hg hr f.pos).pow_ne_one_of_pos_of_lt hi₀ (by omega),
    mem_arc.mpr ⟨_,by omega,rfl⟩⟩

end Turn.Rim

end Directions
