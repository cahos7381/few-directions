module

public import Lift30.Background.Results.JamisonTriple

/-!
# The maximizers with three extra vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Parts

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Flank Turn.Three
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}
def peak (g : ℂ) (N t : ℕ) := (powersetCard (t+3) (roots N)).filter fun S =>
  arc g t⊆S ∧ (lines S).card=5*t

theorem peak_mem : S∈peak g N t ↔ S⊆roots N ∧ arc g t⊆S ∧ S.card=t+3 ∧ (lines S).card=5*t := by
  rw [peak,mem_filter,mem_powersetCard]
  tauto

structure Best (N t a b c : ℕ) : Prop where
  length : 3≤t
  first : 2*t-2≤a
  next : a+t≤b
  last : b+t≤c
  bound : c+t≤N+1
  ab : First N t a b c
  ac : Second N t a c
  bc : Third N t a b c

namespace Best
variable (f : Best N t a b c)
include f

theorem frame : Three.Frame N t a b c := by
  obtain ⟨ht,ha,hb,hc,hN,-⟩ := f
  constructor <;> omega

theorem zero : Three.defect N t a b c=0 := by
  have he : Three.overlap N t a b c=0 := by
    obtain ⟨ht,ha,hb,hc,hN,-⟩ := f
    unfold Three.overlap
    omega
  simp [Three.defect,penalty,he,f.ab,f.ac,f.bc]

theorem lower : 7*t-2≤N := top_needed f.length f.zero

theorem peak (hg : IsPrimitiveRoot g N) : sample g t a b c∈Parts.peak g N t := by
  obtain ⟨hs,ha,hc⟩ := f.frame.data hg
  have := f.frame.score hg
  rw [f.zero] at this
  exact peak_mem.mpr ⟨hs,ha,hc,by omega⟩

end Best

theorem peak_iff (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N) :
    S∈peak g N t ↔ ∃ a b c, Best N t a b c ∧ S=sample g t a b c := by
  constructor
  · intro h
    obtain ⟨hs,ha,hc,hm⟩ := peak_mem.mp h
    have hv := (plain_fit hs).count hp
    obtain ⟨a,b,c,f,rfl⟩ := Three.extract ht (by omega) hg hs ha hc
    have he := f.score hg
    rw [hm] at he
    obtain ⟨ha',hb',hc',hN,h₁,h₂,h₃⟩ :=
      hit_zero (show Three.defect N t a b c=0 by omega)
    exact ⟨_,_,_,⟨ht,ha',hb',hc',hN,h₁,h₂,h₃⟩,rfl⟩
  rintro ⟨a,b,c,f,rfl⟩
  exact f.peak hg

end Turn.Parts

end Directions
