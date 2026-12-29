module

public import Directions.Arithmetic.CoronaShell

/-!
# A missing square determines the entire reflection pairing
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Critical

open scoped Classical Pointwise
open Wiring Turn Phase Signed Turn.Petals Turn.Shapes
variable {P Q S V R : Finset ℂ} {F L : PlaneMap}
    {A B C X Y H U W T : Finset ℂˣ} {x y z p q a b c d w v t u : ℂˣ}
    {g α β : ℂ} {i j k l h n m N r : ℕ}


theorem reflected_layer (hh : IsFiniteSubgroup H) (hu : u∈translate x H) :
    x*x/u∈translate x H := by
  obtain ⟨v,hv,rfl⟩ := mem_translate_iff.mp hu
  exact mem_translate_iff.mpr ⟨_,hh.inv_mem hv,by rw [mul_div_mul_left_eq_div,div_eq_mul_inv]⟩

theorem reflection_cover (hh : IsFiniteSubgroup H) (hm : x*x∈missing A)
    (hc : 2*(fibre A H x).card = H.card+2) :
    fibre A H x ∪ (fibre A H x).image (fun t => x*x/t) = translate x H := by
  let U := fibre A H x
  let V := U.image (fun t => x*x/t)
  have hi : U∩V ⊆ {x,-x} := by
    intro u hu
    obtain ⟨hu,hv⟩ := mem_inter.mp hu
    obtain ⟨v,hv,he⟩ := mem_image.mp hv
    have hp := (div_eq_iff_eq_mul.mp he).symm
    have hq := eq_of_missing (mem_inter.mp hu).1 (mem_inter.mp hv).1 (hp.symm ▸ hm)
    rw [mem_insert,mem_singleton]
    exact sq_choice (by rwa [←hq] at hp)
  have hc' : V.card=U.card :=
    card_image_of_injective _ (fun t u he => by simpa using he)
  have hs : U∪V⊆translate x H := union_subset inter_subset_right
    (image_subset_iff.mpr (fun _ h => reflected_layer hh (mem_inter.mp h).2))
  refine eq_of_subset_of_card_le hs ?_
  rw [card_translate]
  change H.card≤(U∪V).card
  have := (card_le_card hi).trans card_le_two
  have := card_inter_add_card_union U V
  change 2*U.card=H.card+2 at hc
  omega

namespace Shell
variable (s : Shell A H X)
include s

theorem reflect (hx : x∈A) (hm : x*x∈missing A) (hu : u∈translate x H)
    (hn : u∉A) : x*x/u∈A := by
  rw [←reflection_cover s.group hm (s.narrow hx hm)] at hu
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ((mem_union.mp hu).resolve_left
    (fun h => hn (mem_inter.mp h).1))
  simpa using (mem_inter.mp hv).1

theorem quotient_mem (hh : 2<H.card) (hx : x∈A) (hm : x*x∈missing A)
    (hy : y∈A) (hn : y*y∈missing A) : y*y/(x*x)∈H := by
  obtain ⟨v,hv,rfl⟩ := mem_translate_iff.mp (s.common hh hx hm hy hn)
  rw [mul_mul_mul_comm,mul_div_cancel_left]
  exact s.group.mul_mem hv hv

end Shell

theorem period_pow (hh : IsFiniteSubgroup H) (hz : z∈H) : z^H.card=1 := by
  have h := mem_coords.mpr hz
  rw [hh.coords_eq_roots,mem_roots (card_pos.mpr hh.nonempty)] at h
  exact Units.ext (by simpa using h)

theorem closed_pow (hh : IsFiniteSubgroup H) (hz : z∈H) (i : ℕ) : z^i∈H := by
  induction i with
  | zero => rw [pow_zero];exact hh.one_mem
  | succ j ih => rw [pow_succ];exact hh.mul_mem ih hz

end Turn.Critical

end Directions
