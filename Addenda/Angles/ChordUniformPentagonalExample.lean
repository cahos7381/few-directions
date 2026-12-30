module

public import Addenda.Angles.ChordUniformPins

/-!
# Sharp four-point circle intersections in every order divisible by five
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}


def stretched (h : ℕ) := (roots h).image stretch

theorem stretch_properties (hn : 5 ≤ h) :
    (stretched h).card = h ∧ (lines (stretched h)).card = h ∧
    General (stretched h) ∧ ¬OnRound (stretched h) := by
  have hh : 0 < h := by omega
  have hu : Phase.UnitSet (roots h) := fun _ hx => roots_unit hh hx
  have hr := OneLayer.of_dense hh (Subset.refl (roots h)) (by rw [card_roots hh]; omega)
  unfold stretched
  rw [card_image_of_injective _ stretch.injective,card_roots hh,card_lines_affine,
    card_lines,hr.dirs,card_layer hh (neg_ne_zero.mpr one_ne_zero)]
  refine ⟨rfl,rfl,hu.general.image_affine stretch,?_⟩
  rintro ⟨v,r,_,he⟩
  have hw := circle_four (P:=roots h) (r:=r) (v:=v) stretch_anisotropic
    hu (fun z hz => he (stretch z) (mem_image_of_mem _ hz))
  rw [card_roots hh] at hw
  omega

theorem fifth_pinned (hh : 0 < h) (hd : 5 ∣ h) :
    stretch 1 ∈ stretched h ∧
      (neighbours (stretched h) (stretch 1) (Real.sqrt 5)).card = 4 := by
  refine ⟨mem_image_of_mem _ (one_mem_roots hh),?_⟩
  apply le_antisymm (ellipse_neighbours stretch_anisotropic (fun _ hx => roots_unit hh hx) _ _)
  have hs : ((roots 5).erase 1).image stretch ⊆
      neighbours (stretched h) (stretch 1) (Real.sqrt 5) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hn,hx⟩ := mem_erase.mp hx
    apply mem_filter.mpr
    refine ⟨mem_image_of_mem _ ?_,fifth_distance hx hn⟩
    rw [mem_roots hh]
    obtain ⟨k,hk⟩ := hd
    rw [hk,pow_mul,(mem_roots (by decide : 0 < 5)).mp hx,one_pow]
  have hc := card_le_card hs
  rw [card_image_of_injective _ stretch.injective,card_erase_of_mem (one_mem_roots (by decide)),
    card_roots (by decide)] at hc
  exact hc

theorem star_count (hv : v ∈ P) (hr : 0 < r) :
    2*(neighbours P v r).card ≤ (edges P r).card := by
  let N := neighbours P v r
  have hnv : v ∉ N := by
    intro h
    exact hr.ne' (by simpa using (mem_filter.mp h).2.symm)
  have hd : Disjoint (N ×ˢ {v}) ({v} ×ˢ N) := by
    apply disjoint_left.mpr
    intro p hp hq
    exact hnv ((mem_singleton.mp (mem_product.mp hq).1) ▸ (mem_product.mp hp).1)
  have hs : (N ×ˢ {v}) ∪ ({v} ×ˢ N) ⊆ edges P r := by
    rintro ⟨x,y⟩ h
    apply mem_edges.mpr
    rcases mem_union.mp h with h|h
    · obtain ⟨hx,hy⟩ := mem_product.mp h
      change y ∈ _ at hy
      obtain rfl := mem_singleton.mp hy
      exact ⟨(mem_filter.mp hx).1,hv,ne_of_mem_of_not_mem hx hnv,(mem_filter.mp hx).2⟩
    obtain ⟨hx,hy⟩ := mem_product.mp h
    change x ∈ _ at hx
    obtain rfl := mem_singleton.mp hx
    exact ⟨hv,(mem_filter.mp hy).1,(ne_of_mem_of_not_mem hy hnv).symm,
      (norm_sub_rev ..).trans (mem_filter.mp hy).2⟩
  have hc := card_le_card hs
  rw [card_union_of_disjoint hd] at hc
  simpa [N,two_mul] using hc

theorem fifth_example (hh : 0 < h) (hd : 5 ∣ h) :
    ∃ P : Finset ℂ, P.card = h ∧ (lines P).card = h ∧ General P ∧ ¬OnRound P ∧
      2*(lines P).card+3 < 3*P.card ∧
      ∃ v ∈ P, (neighbours P v (Real.sqrt 5)).card = 4 ∧
        8 ≤ (edges P (Real.sqrt 5)).card := by
  have hn := Nat.le_of_dvd hh hd
  obtain ⟨hc,hm,hg,hr⟩ := stretch_properties hn
  obtain ⟨hp,he⟩ := fifth_pinned hh hd
  refine ⟨stretched h,hc,hm,hg,hr,by omega,_,hp,he,?_⟩
  simpa [he] using star_count hp (show 0 < Real.sqrt 5 by positivity)

theorem odd_fifth_examples (N : ℕ) :
    ∃ P : Finset ℂ, N ≤ P.card ∧ (lines P).card = P.card ∧ Odd (lines P).card ∧
      General P ∧ ¬OnRound P ∧ 2*(lines P).card+3 < 3*P.card ∧
      ∃ v ∈ P, (neighbours P v (Real.sqrt 5)).card = 4 ∧
        8 ≤ (edges P (Real.sqrt 5)).card := by
  obtain ⟨P,hp,hm,hg,hc,hs,he⟩ :=
    fifth_example (h:=5*(2*N+1)) (by positivity) (dvd_mul_right ..)
  exact ⟨P,by omega,by omega,⟨5*N+2,by omega⟩,hg,hc,hs,he⟩

end Chord

end Directions
