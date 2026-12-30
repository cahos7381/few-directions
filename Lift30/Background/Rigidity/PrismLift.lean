module

public import Lift30.Background.Rigidity.PrismLength

/-!
# Lifting one selected side of each quotient pair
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

def liftSides (r d : ℕ) (U : Finset ℂ) :=
  (roots (2*r*d)).filter fun x => x^d∈U

theorem lifted : x∈liftSides r d U ↔ x∈roots (2*r*d) ∧ x^d∈U := mem_filter

theorem in_core (hd : 0<d) : x∈roots (2*d) ↔ (x^d)^2=1 := by
  rw [mem_roots (by omega),pow_mul']

theorem lift_fibre (hr : 0<r) (hd : 0<d) (hx : x∈roots (2*r)) :
    ((roots (2*r*d)).filter fun z => z^d=x).card=d := by
  obtain ⟨y,hy,rfl⟩ := get_root hr hd hx
  have hn := unit_ne (roots_unit (by positivity) hy)
  have h : (roots (2*r*d)).filter (fun z => z^d=y^d)=layer d y := by
    ext z
    rw [mem_filter,mem_layer hd hn,up_down hr hd]
    exact and_iff_right_of_imp (fun he => by rwa [he])
  rw [h,card_layer hd hn]

theorem Slice.count (s : Slice U r) (hd : 0<d) :
    (liftSides r d U).card=(r-1)*d := by
  rw [liftSides,←sum_card_fiberwise_eq_card_filter]
  refine Eq.trans (sum_congr rfl (g:=fun _ => d) ?_) ?_
  · intro x hx
    exact lift_fibre s.width hd (sides_mem.mp (s.sub hx)).1
  simp [s.size]

theorem Slice.out (s : Slice U r) (hx : x∈liftSides r d U) : (x^d)^2≠1 :=
  (sides_mem.mp (s.sub (lifted.mp hx).2)).2

theorem Slice.disjoint (s : Slice U r) (hd : 0<d) :
    Disjoint (liftSides r d U) (roots (2*d)) :=
  disjoint_left.mpr fun _ hx hy => s.out hx ((in_core hd).mp hy)

theorem Slice.excludes (s : Slice U r) (hx : x∈liftSides r d U)
    (hy : y∈roots (2*d) ∨ y∈liftSides r d U) (hd : 0<d)
    (he : (x*y)^d=1) : False := by
  rw [mul_pow] at he
  have h := inv_eq_of_mul_eq_one_right he
  rcases hy with hy|hy
  · have hh := (in_core hd).mp hy
    rw [←h,inv_pow,inv_eq_one] at hh
    exact s.out hx hh
  exact s.avoid _ (lifted.mp hx).2 (h.symm ▸ (lifted.mp hy).2)

def assemble (r d : ℕ) (v : ℂ) (U : Finset ℂ) :=
  pairedArc v ((d+1)/2) ∪ liftSides r d U

theorem choices_assemble (s : Slice U r) (hd : 0<d) (hv : IsPrimitiveRoot v (2*d)) :
    choices (assemble r d v U) d=U := by
  ext z
  rw [choices_mem]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,he⟩
    rcases mem_union.mp hx with h|h
    · exact (he ((in_core hd).mp (Turn.paired_unit hv hd _ h))).elim
    exact (lifted.mp h).2
  intro hz
  obtain ⟨hz',ht⟩ := sides_mem.mp (s.sub hz)
  obtain ⟨x,hx,he⟩ := get_root s.width hd hz'
  exact ⟨⟨_,mem_union_right _ (lifted.mpr ⟨hx,by rwa [he]⟩),he⟩,ht⟩

end Turn.Rim

end Directions
