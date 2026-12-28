module

public import Directions.Occupancy.HullQuarter

/-!
# Starting the concentration argument in a convex subset
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Corners

variable {P V S : Finset ℂ} {n : ℕ}

theorem extract (hg : General P) (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x)
    (hn : 1 < V.card) :
    ∃ S : Finset ℂ, ∃ F : PlaneMap, S ⊆ P.image F ∧ S.card+1 = V.card ∧
      (slopeSet S).card ≤ (lines P).card ∧ Nonempty (Polygon S) := by
  obtain ⟨F,hF⟩ := shear_separates V
  have hv' : ∀ x ∈ V.image F, Vertex (V.image F) x := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (hv y hy).image_affine F
  have hc := card_image_of_injective V F.injective
  obtain ⟨S,hS,he,ha⟩ := polygon ((hg.mono hs).image_affine F) hv' hF (by omega)
  have ht := hS.trans (image_mono F hs)
  refine ⟨S,F,ht,he.trans hc,?_,ha⟩
  calc
    _ ≤ (codes S).card := card_image_le
    _ ≤ (codes (P.image F)).card := card_le_card (codes_mono ht)
    _ = _ := by rw [card_codes_affine,card_lines]

namespace Polygon

variable (a : Polygon S)

include a in
theorem start {c u v R M L : ℕ} (hs : S.card = n-2)
    (hn : 0 < n) (hu : u*n ≤ 10000*(n-2-1))
    (hv : v*n ≤ 10000*((n-2-2)*L+2*(n-2)-(3*L+2*((slopeSet S).card+3))))
    (hm : 10000*(slopeSet S).card ≤ M*n) (hc : 10000*c ≤ R*n)
    (hp : 3 ≤ n)
    (he : 10000*M*(L*(L+1)^2*(L+2))*10000*(R*n+20000) < 12*(u*v)^2*n) :
    ∃ q : Coeff, q ≠ 0 ∧ c < (locus S q).card := by
  by_contra! h
  have hf := a.first (by omega) h L
  rw [hs] at hf
  have hq : 10000*((n-2-2)*c) ≤ R*n*n := by
    calc
      _ = (n-2-2)*(10000*c) := by ring
      _ ≤ n*(R*n) := Nat.mul_le_mul (by omega) hc
      _ = _ := by ring
  have hh := estimate (T := 10000) (R := R*n+20000) hn hu hv hm (by omega)
    (by rw [mul_add,add_mul]; omega) hf
  apply he.not_ge
  calc
    _ = 12*((u*v)^2*n) := by ring
    _ ≤ 12*(10000*M*norm2 L*10000*(R*n+20000)) := Nat.mul_le_mul_left _ hh
    _ = 10000*M*(12*norm2 L)*10000*(R*n+20000) := by ring
    _ = _ := by rw [norm2_formula]

end Polygon

end Corners

end Directions
