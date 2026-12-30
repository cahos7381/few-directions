module

public import Lift30.Background.Orders.SightSurplus

/-!
# Equivalence with positive rational-angle density in some affine chart
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sight

open scoped Classical Pointwise
open Jet
variable {P A B S T U V W : Finset ℂ} {x y z a b c d e p q u v w : ℂ}
  {h m n k j l r s t L K : ℕ} {F : PlaneMap}

theorem roots_all (hh : 0<h) (hp : P⊆roots h) : rationalCodes P = codes P := by
  refine Subset.antisymm (filter_subset ..) (fun d hd => mem_filter.mpr ⟨hd,?_⟩)
  obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_codes.mp hd
  refine ⟨2*h,by omega,?_⟩
  rw [code_chord (roots_unit hh (hp hx)) (roots_unit hh (hp hy)) hxy,
    (even_two_mul h).neg_pow,mul_comm 2,pow_mul,
    (mem_roots hh).mp (mul_mem_roots hh (hp hx) (hp hy)),one_pow]

theorem dense_chart (hf : fits P) (hn : 2 ≤ P.card) :
    ∃ F : PlaneMap, countPairs (P.image F) = P.card*(P.card-1) := by
  obtain ⟨G,hG⟩ := hf
  exact ⟨G,by rw [all_count (roots_all (enough_directions hn) hG),
    card_image_of_injective _ G.injective]⟩

theorem criterion (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card)
    (hc : 8*constant < P.card) :
    fits P ↔ ∃ F : PlaneMap, P.card^5*constant < (countPairs (P.image F))^3 := by
  constructor
  · intro hf
    obtain ⟨F,hF⟩ := dense_chart hf (by omega)
    refine ⟨F,positive_density (n:=P.card) (s:=countPairs (P.image F)) (k:=2)
      (by omega) (by rw [show (2:ℕ)^3=8 by decide];exact hc) ?_⟩
    rw [hF,sq,←mul_assoc,mul_comm 2 P.card,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  rintro ⟨F,hF⟩
  exact affine_jump hg hn hm hF

theorem many_in_chart (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card)
    (hk : (3*k)^3*constant < P.card)
    (hr : (k+1)*(lines P).card ≤ 3*k*(rationalCodes (P.image F)).card) : fits P := by
  have hv := card_image_of_injective P F.injective
  have hl := card_lines_affine F P
  apply Ray.map_fits F
  exact (third (hg.image_affine F) (by omega) (by omega) (k:=k) (by rwa [hv]) (by rwa [hl])).1.fits

end Sight

end Directions
