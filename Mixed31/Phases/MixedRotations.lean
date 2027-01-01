/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Geometry.MixedCore
public import Mixed31.Geometry.MixedColumnsUpper

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Mixed

open Real Label
open scoped Pointwise Topology
variable {d r b k e C L : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}
  {B : Finset (Grid (d+1))} {A : Finset ℂ} {a κ ρ : ℝ}

open Two
variable {u x : ℂ} {S : Finset Chart} {W : Finset ℂ} {w : ℕ}

open Fibres Levels IntermediateField
variable {T : Finset Point} {p z : Point}

variable {K : IntermediateField ℚ ℂ}

variable {f s : ℕ} {τ ζ : ℂ} {X : Finset ℂ}


open Toric (ratios rank generated_height)

theorem rotations (h : Base T p z) (hc : Coordinates (ratios T p) u q f B)
    (hv : ∀ i, v i∈samples T p z) (hz : ζ^f=1) (s : ℕ) :
    ∃ C : ℕ, ∀ A : Finset ℂ, 2≤A.card →
      ∀ i j, Step A (C*excess A T) (rotate (core v ζ s) f i j) := by
  let I := ↥(Shape.phases f) × Fin (r*s)
  have hh (a : I) : ∃ M : ℕ, ∀ A : Finset ℂ, 2≤A.card →
      Step A (M*excess A T) (rotate (core v ζ s) f a.1 a.2) := by
    let j : Fin r × Fin s := finProdFinEquiv.symm a.2
    have ht : (a.1.val * ζ^j.2.val)^f=1 := by
      rw [mul_pow,(Shape.phase_iff hc.pos).mp a.1.property,pow_right_comm,hz,one_pow,one_mul]
    have hm := generated_height h.first (hc.roots _ ht)
    obtain ⟨M,hM⟩ := MixedRank.action h.ext hm
    refine ⟨4+2*M,fun A ha => ?_⟩
    have hs := (h.samples_move ha).2 _ (hv j.1)
    have hw := (hM A ha).scale hs
    rw [mul_assoc] at hw
    exact hw.mono (by apply le_of_eq;ring)
  choose m hm using hh
  refine ⟨∑ i, m i,fun A ha i j => ?_⟩
  have he : m (i,j) ≤ ∑ a, m a :=
    single_le_sum (f:=m) (fun _ _ => Nat.zero_le _) (mem_univ _)
  exact (hm (i,j) A ha).mono (Nat.mul_le_mul_right _ he)

theorem cheap (h : Base T p z) (hc : Coordinates (ratios T p) u q f B) :
    ∃ M : ℕ, ∀ A : Finset ℂ, 2≤A.card →
      ∀ i, Action A (M*excess A T) (Neigh.factors u q i) := by
  obtain ⟨M,_,hm⟩ := MixedRank.uniform h.ext (fun i => generated_height h.first (hc.free i))
    ((heightGroup T).one_mem)
  exact ⟨M,fun A ha => (hm A ha).1⟩


end Mixed

end ComplexGap

end Directions.Critical
