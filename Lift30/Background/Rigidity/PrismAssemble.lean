module

public import Lift30.Background.Rigidity.PrismPrimitive

/-!
# A bijection between normalized extremizers and independent inverse-pair choices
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

theorem assemble_pair (s : Slice U r) (hd : 1<d) (ho : Odd d)
    (hv : IsPrimitiveRoot v (2*d)) :
    Pair (assemble r d v U) r d (v^(d-1)) := by
  have hr := s.width
  have hp : 0<d := by omega
  have hN : 0<2*r*d := by positivity
  have ht := step_primitive hp ho hv
  have hk : 2*((d+1)/2)=d+1 := by rw [Nat.odd_iff] at ho;omega
  have hl := Turn.paired_unit hv hp ((d+1)/2)
  have ha : pairedArc v ((d+1)/2)⊆roots (2*r*d) := by
    refine hl.trans (sub_roots (by omega) hN ?_)
    rw [mul_right_comm]
    exact dvd_mul_right ..
  refine ⟨⟨union_subset ha (filter_subset ..),?_,
    mem_union_left _ (mem_paired.mpr ⟨0,by omega,.inl (pow_zero _)⟩),
    sub_roots hp hN (dvd_mul_left ..) ((mem_roots hp).mpr ht.pow_eq_one),ht.ne_one hd,?_⟩,
    hr,hd,ho,ht⟩
  · rw [assemble,card_union_of_disjoint ((s.disjoint hp).symm.mono_left hl),
      Turn.paired_size hv (by omega),s.count hp,Nat.sub_mul,one_mul,mul_assoc]
    have := Nat.le_mul_of_pos_left d hr
    omega
  intro a ha' b hb' he
  have he' : (a*b)^d=1 := he.elim (fun h => by rw [h,one_pow])
    (fun h => by rw [h,ht.pow_eq_one])
  have ha₀ := (mem_union.mp ha').resolve_right (fun h =>
    s.excludes h ((mem_union.mp hb').imp_left (fun h => hl h)) hp he')
  have hb₀ := (mem_union.mp hb').resolve_right (fun h =>
    s.excludes h (.inl (hl ha₀)) hp (by rwa [mul_comm]))
  exact short_avoids hv hd hk ha₀ hb₀ he

def make (r d : ℕ) (δ : ℂ) (U : Finset ℂ) := assemble r d (-δ⁻¹) U

theorem make_pair (s : Slice U r) (hd : 1<d) (ho : Odd d) (hg : IsPrimitiveRoot δ d) :
    Pair (make r d δ U) r d δ := by
  have hp : 0<d := by omega
  have ht := assemble_pair s hd ho (unstep hp ho hg)
  rwa [unstep_value hp ho hg] at ht

theorem Pair.reconstruct (f : Pair S r d δ) : make r d δ (choices S d)=S := by
  apply (make_pair f.slice f.depth f.odd f.step).unique f
  exact choices_assemble f.slice f.pos (unstep f.pos f.odd f.step)

theorem classify (hd : 1<d) (ho : Odd d) (hg : IsPrimitiveRoot δ d) :
    Pair S r d δ ↔ ∃! U, Slice U r ∧ make r d δ U=S := by
  constructor
  · intro f
    refine ⟨choices S d,⟨f.slice,f.reconstruct⟩,?_⟩
    rintro U ⟨s,h⟩
    rw [←h]
    exact (choices_assemble s f.pos (unstep f.pos ho hg)).symm
  rintro ⟨U,⟨s,rfl⟩,-⟩
  exact make_pair s hd ho hg

end Turn.Rim

end Directions
