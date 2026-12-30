module

public import Addenda.Incidence.TripleFull

/-!
# At most 2n minus 5 directions force the complete polygon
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

namespace Triple

open Atoms Frequency

variable {K : ℕ} {i j : Mark} {S T : Finset Mark}

theorem rigid (p : Hidden.Pair O A u h) (hm : (lines O).card+5 ≤ 2*O.card) :
    A = roots h ∧ Twin.Valid h u := by
  have hl : (codes O).card+1 ≤ 2*A.card := by rw [card_lines,p.card] at hm;omega
  have hs : ∀ x ∈ A, -x ∈ A := by
    intro x hx
    by_contra hn
    have := Filling.asym_bound p.gen p.plus p.minus p.nz p.off p.sub p.pos p.even p.poly ⟨x,hx,hn⟩
    omega
  obtain ⟨he,hc⟩ := Chord.paired_full p.gen p.sub p.plus p.minus p.nz p.off p.pos p.even p.poly hl hs
  rw [he] at hc
  have hg := p.gen
  rw [p.eq,he] at hg
  exact ⟨he,by exact ⟨by have := p.large;omega,p.even,p.off,hg,hc⟩⟩

theorem extremal (he : twoAway O) (hg : General O) (hs : A ⊆ O) (hq : OnConic A)
    (hA : O.card ≤ A.card+2) (hn : 55002 ≤ O.card) (hm : (lines O).card+5 ≤ 2*O.card) :
    ∃ (F : PlaneMap) (u : ℂ),
      let h := O.card - 2
      Twin.Valid h u ∧ O.image F = Twin.config h u ∧ Grid (O.image F) (roots h) u h ∧
      O.image F \ roots h = {u,-u} ∧ (lines O).card+6 = 2*O.card := by
  obtain ⟨F,B,u,h,p⟩ := normalize he hg hs hq hA hn (by omega)
  have hf : (lines (O.image F)).card+5 ≤ 2*(O.image F).card := by
    rwa [card_lines_affine,card_image_of_injective _ F.injective]
  obtain ⟨hb,hv⟩ := rigid p hf
  subst B
  have ho : O.image F = Twin.config h u := p.eq
  have ht := hv.direction_count
  rw [←ho,card_lines_affine,card_image_of_injective _ F.injective] at ht
  have hh := p.card
  rw [card_roots p.pos,card_image_of_injective _ F.injective] at hh
  refine ⟨F,u,?_⟩
  dsimp only
  rw [show O.card-2=h by omega]
  exact ⟨hv,ho,⟨as_pair p,by rw [card_roots p.pos];omega,p.pos,p.even,Subset.refl _,hv.axis⟩,
    out_pair p,ht⟩

end Triple

end Trace

end Directions
