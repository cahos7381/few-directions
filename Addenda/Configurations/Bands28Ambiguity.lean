module

public import Addenda.Counting.Critical28Scale

/-!
# Sharp extremal ambiguity for dense samples, up to arbitrary affine equivalence
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}

def standard (k : ℕ) := hole k (Phase.target k)

theorem standard_info (hk : 0<k) :
    UnitSet (standard k) ∧ RigidChoice (standard k) ∧ 2*k=(standard k).card+1 := by
  have hd := double_root hk (Phase.target_pow hk)
  exact ⟨hole_unit hk _,hole_rigid hk hd,(hole_size hk hd).symm⟩

theorem Punctured.fibre (s : Punctured T k) (hh : 0<h) (n) :
    Bands.fibre T h n=Bands.fibre (standard k) h n := by
  obtain ⟨a,ha,rfl⟩ := s
  exact fibre_rotate hh ha

theorem standard_many (hh : 0<h) (hk : 0<k) (hn : large n (2*k-1))
    (hw : (2*k-1)*h+7≤2*n) :
    (primitiveWords k).card*turns (k*h) h n ≤ (fibre (standard k) h n).ncard*4 := by
  obtain ⟨ht,hr,hs⟩ := standard_info hk
  rw [show 2*k-1=(standard k).card by omega] at hw hn
  rw [←decoded_count hk (Phase.target_pow hk)]
  exact Critical.lower ht hr hh hs hn hw

theorem turns_positive (hh : 0<h) (hk : 0<k) (hl : n≤k*h) :
    0<turns (k*h) h n := by
  have hu : UnitSet (roots k) := fun _ hz => roots_unit hk hz
  have ht := turns_pos (n:=n) hh hu (by rwa [card_roots hk])
  rwa [card_roots hk] at ht

/-- An exponential gap in the number of realizations, uniform in the
number of deletions and in the order h of the rotations. -/
theorem ambiguity_gap (ht : UnitSet T) (hr : RigidChoice T) (hh : 0<h)
    (hk : 2*k=T.card+1) (hk' : 3≤k) (hn : large n (2*k-1))
    (hw : (2*k-1)*h+7≤2*n) (hl : n≤k*h) (hs : ¬Punctured T k) :
    (fibre T h n).ncard * 2^(k-k/3-9) < (fibre (standard k) h n).ncard := by
  have h₁ := standard_many hh (by omega : 0<k) hn hw
  rw [show 2*k-1=T.card by omega] at hn hw
  have h₂ := Critical.upper ht hr hh hk hn hw hs
  have h₃ := Critical.strength ht hr hk hk' hs
  have hp := turns_positive hh (by omega) hl
  apply Nat.lt_of_mul_lt_mul_right
  refine lt_of_lt_of_le ?_ h₁
  refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right h₃ hp)
  calc
    _ = 2*((fibre T h n).ncard*2)*2^(k-k/3-9) := by ring
    _ ≤ 2*((catalogue T).card*turns (k*h) h n)*2^(k-k/3-9) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₂)
    _ = _ := by ring

/-- Among all supports with fixed maximal rotation order and size, the
one-hole polygon uniquely maximizes the number of affine classes. -/
theorem ambiguity (ht : UnitSet T) (hr : RigidChoice T) (hh : 0<h)
    (hk : 2*k=T.card+1) (hk' : 3≤k) (hn : large n (2*k-1))
    (hw : (2*k-1)*h+7≤2*n) (hl : n≤k*h) :
    (fibre T h n).ncard≤(fibre (standard k) h n).ncard ∧
    ((fibre T h n).ncard=(fibre (standard k) h n).ncard ↔ Punctured T k) := by
  by_cases hs : Punctured T k
  · rw [hs.fibre hh]
    exact ⟨le_rfl,iff_of_true rfl hs⟩
  have hv := ambiguity_gap ht hr hh hk hk' hn hw hl hs
  have he := (Nat.le_mul_of_pos_right _ (by positivity : 0<(2:ℕ)^(k-k/3-9))).trans_lt hv
  exact ⟨he.le,iff_of_false he.ne hs⟩

end Bands
end Directions
