module

public import Lift30.Background.Structure.BorderOrderMinimum

/-!
# Integer parameter sets for the finite affine classes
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


def shiftKeys (q N : ℕ) : Finset ℕ :=
  (range N).filter (fun i => Even N ∧ 0< i ∧ 2*i<N ∧ i.Coprime (N/2) ∧ 2*q*i<N)

def holeKeys (q N : ℕ) : Finset ℕ :=
  (range N).filter (fun i => 0< i ∧ 2*i<N ∧ i.Coprime N ∧ (2*q+1)*(N-2*i)<N)

theorem shift_key : i∈shiftKeys q N ↔
    Even N ∧ 0< i ∧ 2*i<N ∧ i.Coprime (N/2) ∧ 2*q*i<N := by
  rw [shiftKeys,mem_filter,mem_range]
  exact ⟨And.right,fun h => ⟨by omega,h⟩⟩

theorem hole_key : i∈holeKeys q N ↔
    0< i ∧ 2*i<N ∧ i.Coprime N ∧ (2*q+1)*(N-2*i)<N := by
  rw [holeKeys,mem_filter,mem_range]
  exact ⟨And.right,fun h => ⟨by omega,h⟩⟩

def classes (n N : ℕ) : Set (Set (Finset ℂ)) :=
  {C | ∃ P, P.card=n ∧ Boundary P ∧ ExactOrder P N ∧ affineClass P=C}

theorem half_index (hN : 0<N) (h : w^N=1) (hs : w^2≠1) :
    ∃ i, 0< i ∧ 2*i<N ∧ (w=base N^i ∨ w=(base N^i)⁻¹) := by
  obtain ⟨i,hi,he⟩ := base_repr hN h
  have hf : (base N^i)^2≠1 := by
    rcases he with rfl|rfl
    · exact hs
    rwa [inv_pow,Ne,inv_eq_one] at hs
  have ha : i≠0 := by rintro rfl;apply hf;simp
  have hb : 2*i≠N := by
    intro ht
    apply hf
    rw [←pow_mul,mul_comm i,ht,(base_prim hN).pow_eq_one]
  exact ⟨i,by omega,by omega,he⟩

theorem shift_get (hq : 3≤q) (hN : 4*q-2<N) (he : Even N)
    (h : IsPrimitiveRoot (g^2) (N/2)) (hw : (q:ℝ)*angle g<pi) :
    ∃ i∈shiftKeys q N, g=base N^i ∨ g=(base N^i)⁻¹ := by
  have hn : 0<N := by omega
  have hf : g^N=1 := by
    have he' : 2*(N/2)=N := by obtain ⟨_,_⟩ := he;omega
    have := h.pow_eq_one
    rwa [←pow_mul,he'] at this
  have hh := h.ne_one (by omega)
  obtain ⟨i,hi,hl,ha⟩ := half_index hn hf hh
  refine ⟨i,shift_key.mpr ⟨he,hi,hl,(square_base hn he).mp ?_,
    (integer_even hn hl.le).mp ?_⟩,ha⟩
  · rcases ha with rfl|rfl
    · exact h
    rwa [inv_pow,IsPrimitiveRoot.inv_iff] at h
  rcases ha with rfl|rfl
  · exact hw
  rwa [angle,abs_arg_inv] at hw

theorem hole_get (hq : 3≤q) (hN : 4*q<N) (h : IsPrimitiveRoot w N)
    (hw : ((2*q+1:ℕ):ℝ)*(pi-angle w)<pi) :
    ∃ i∈holeKeys q N, w=base N^i ∨ w=(base N^i)⁻¹ := by
  have hn : 0<N := by omega
  obtain ⟨i,hi,hl,ha⟩ := half_index hn h.pow_eq_one (h.pow_ne_one_of_pos_of_lt (by decide) (by omega))
  refine ⟨i,hole_key.mpr ⟨hi,hl,((base_prim hn).pow_iff_coprime hn i).mp ?_,
    (integer_odd hn hl.le).mp ?_⟩,ha⟩
  · rcases ha with rfl|rfl
    · exact h
    rwa [IsPrimitiveRoot.inv_iff] at h
  rcases ha with rfl|rfl
  · exact hw
  rwa [angle,abs_arg_inv] at hw

end Turn.Margin

end Directions
