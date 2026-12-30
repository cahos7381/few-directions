module

public import Addenda.Configurations.AxisAbsolute

/-!
# An absolute remainder around a short list of triangular numbers
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

def triangles (n f : ℕ) : Prop :=
  ∃ s r : ℕ, 2*s+2 ≤ n ∧ n ≤ 2*s+11 ∧ r ≤ 10^63 ∧ f = s.choose 2 + r

theorem near (p : Hidden.Pair O A u h) (hm : (lines O).card ≤ 2*O.card)
    (ha : 7 ≤ A.card) (hp : code u ∉ roots h) : triangles O.card (count O 6) := by
  obtain ⟨hs,_,ht,hb,hi⟩ := budget p hm
  rw [ite_eq_right hp] at hi
  have q := as_pair p
  have := p.card
  exact ⟨(diameters A).card,(remainder A u).card,by omega,by omega,
    (Atoms.absolute q ha p.pos p.even p.poly.sub hp).2,
    q.new_axis ha (out_pair p) p.pos p.even p.poly.sub hp⟩

theorem gap (he : twoAway O) (hg : General O) (hs : A ⊆ O) (hq : OnConic A)
    (hA : O.card ≤ A.card+2) (hn : 55002 ≤ O.card) (hm : (lines O).card ≤ 2*O.card) :
    (lowBand (O.card-2) (count O 6) ∧ triangles O.card (count O 6)) ∨
      highBand (O.card-2) (count O 6) := by
  obtain ⟨F,B,u,h,p⟩ := normalize he hg hs hq hA hn (by omega)
  have hB := p.card
  have hn' := card_image_of_injective O F.injective
  have hf : (lines (O.image F)).card ≤ 2*(O.image F).card := by
    rwa [card_lines_affine,card_image_of_injective _ F.injective]
  rw [show O.card-2=B.card by omega,←count_affine (F := F)]
  by_cases hp : code u ∈ roots h
  · exact Or.inr (high p hf (by omega) hp)
  exact Or.inl ⟨low p hf (by omega) hp,hn' ▸ near p hf (by omega) hp⟩

theorem disjoint_bands {a f : ℕ} (ha : 8*10^26+50 < a) (hl : lowBand a f) (hh : highBand a f) :
    False := by
  have ht := Nat.mul_lt_mul_of_pos_right ha (show 0 < a by omega)
  rw [←pow_two] at ht
  have := hl.2
  have := hh.1
  omega

end Trace

end Directions
