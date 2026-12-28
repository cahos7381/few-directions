module

public import Directions.Occupancy.OddCosets

/-!
# Three products and a forbidden triangle

An absent same-colour product forces its two distinct endpoints to have
opposite colours. In a sufficiently dense set, each sequence of three
such products occurs along a walk. Its endpoint product is a mixed
product and hence a square of an occupied point. Applying this three
times gives a triangle whose edges all join different colours.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Phase

variable {k : ℕ} {V X Y A S W : Finset ℂˣ} {x y z u v w : ℂˣ}

def prepend (W : Finset ℂˣ) (u : ℂˣ) (S : Finset ℂˣ) :=
  (W ∩ translate u S⁻¹).filter (fun x => ¬x*x = u)

theorem prepend_sub (W : Finset ℂˣ) (u : ℂˣ) (S : Finset ℂˣ) :
    prepend W u S ⊆ W := (filter_subset ..).trans inter_subset_left

theorem prepend_step (hx : x ∈ prepend W u S) :
    x ∈ W ∧ ∃ y ∈ S, x ≠ y ∧ x*y = u := by
  obtain ⟨h,hn⟩ := mem_filter.mp hx
  obtain ⟨hx,ht⟩ := mem_inter.mp h
  obtain ⟨z,hz,rfl⟩ := mem_translate_iff.mp ht
  obtain ⟨y,hy,rfl⟩ := mem_inv.mp hz
  have he := inv_mul_cancel_right u y
  exact ⟨hx,_,hy,fun h' => hn ((congrArg (u*y⁻¹ * ·) h').trans he),he⟩

theorem Coloured.prepend_count (h : Coloured V X Y k) (hu : u ∈ V) (hs : S ⊆ V) :
    (X ∪ Y).card + S.card ≤ (prepend (X ∪ Y) u S).card + V.card + 1 := by
  let U := (X ∪ Y) ∩ translate u S⁻¹
  have hl : (X ∪ Y) ∪ translate u S⁻¹ ⊆ V := by
    refine union_subset h.sub ?_
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_translate_iff.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_inv.mp ht
    exact h.group.mul_mem hu (h.group.inv_mem (hs hy))
  have hv := card_le_card hl
  have hw : (U.filter (fun z => z*z = u)).card ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => ?_
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    obtain ⟨hb,he'⟩ := mem_filter.mp hb
    exact h.inj (h.sub (mem_inter.mp ha).1) (h.sub (mem_inter.mp hb).1) (he.trans he'.symm)
  have hc := card_filter_add_card_filter_not (s := U) (fun z => z*z = u)
  have ht := card_inter_add_card_union (X ∪ Y) (translate u S⁻¹)
  rw [card_translate,card_inv] at ht
  unfold prepend
  unfold U at *
  omega

theorem Coloured.walk (h : Coloured V X Y k) (hu : u ∈ V) (hw : w ∈ V) (hv : v ∈ V)
    (hd : 4*V.card+3 < 4*(X ∪ Y).card+V.card) :
    ∃ a ∈ X ∪ Y, ∃ b ∈ X ∪ Y, ∃ c ∈ X ∪ Y, ∃ d ∈ X ∪ Y,
      a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ a*b = u ∧ b*c = w ∧ c*d = v := by
  let D := X ∪ Y
  let C := prepend D v D
  let B := prepend D w C
  let A := prepend D u B
  have hc : D.card+D.card ≤ C.card+V.card+1 := h.prepend_count hv h.sub
  have hb : D.card+C.card ≤ B.card+V.card+1 := h.prepend_count hw
    ((prepend_sub ..).trans h.sub)
  have ha : D.card+B.card ≤ A.card+V.card+1 := h.prepend_count hu
    ((prepend_sub ..).trans h.sub)
  obtain ⟨a,ha'⟩ := card_pos.mp (show 0 < A.card by unfold D at hc hb ha; omega)
  obtain ⟨ha',b,hb',ab,e⟩ := prepend_step ha'
  obtain ⟨hb',c,hc',bc,f⟩ := prepend_step hb'
  obtain ⟨hc',d,hd',cd,g⟩ := prepend_step hc'
  exact ⟨a,ha',b,hb',c,hc',d,hd',ab,bc,cd,e,f,g⟩

theorem opposite (hx : x ∈ X ∪ Y) (hy : y ∈ X ∪ Y)
    (hn : x ≠ y) (hm : x*y ∉ samePairs X Y) : (x ∈ X ↔ y ∉ X) := by
  constructor
  · exact fun ha hb => hm (mem_union_left _ (mul_mem_restricted ha hb hn))
  intro hy'
  exact (mem_union.mp hx).resolve_right (fun ht => hm (mem_union_right _
    (mul_mem_restricted ht ((mem_union.mp hy).resolve_left hy') hn)))

theorem Coloured.path_mixed (h : Coloured V X Y k)
    (hd : 4*V.card+3 < 4*(X ∪ Y).card+V.card)
    (hu : u ∈ V \ samePairs X Y) (hv : v ∈ V \ samePairs X Y) (hw : w ∈ V \ samePairs X Y) :
    u*v/w ∈ X*Y := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd',ab,bc,cd,rfl,rfl,rfl⟩ := h.walk
    (mem_sdiff.mp hu).1 (mem_sdiff.mp hw).1 (mem_sdiff.mp hv).1 hd
  have he : a*b*(c*d)/(b*c) = a*d :=
    (div_eq_iff_eq_mul).mpr (by ac_rfl)
  rw [he]
  have h₁ := opposite ha hb ab (mem_sdiff.mp hu).2
  have h₂ := opposite hb hc bc (mem_sdiff.mp hw).2
  have h₃ := opposite hc hd' cd (mem_sdiff.mp hv).2
  by_cases h' : a ∈ X
  · exact mul_mem_mul h' ((mem_union.mp hd').resolve_left (by tauto))
  rw [mul_comm a d]
  exact mul_mem_mul (by tauto) ((mem_union.mp ha).resolve_left h')

theorem Coloured.solve_edge (h : Coloured V X Y k) (hu : u ∈ V)
    (hx : x ∈ X ∪ Y) (he : x*x = u*v/w) (hs : u*w/v ∈ Signed.diagonal (X ∪ Y)) :
    ∃ y ∈ X ∪ Y, x*y = u := by
  have hx' := h.sub hx
  obtain ⟨y,hy,hy'⟩ := mem_image.mp hs
  have heq : x*y = u := by
    apply h.inj (h.group.mul_mem hx' (h.sub hy)) hu
    rw [mul_mul_mul_comm,he,hy',div_mul_div_comm]
    exact (div_eq_iff_eq_mul).mpr (by ac_rfl)
  exact ⟨y,hy,heq⟩

theorem Coloured.no_triangle (h : Coloured V X Y k)
    (hu : u ∈ V \ samePairs X Y) (hv : v ∈ V \ samePairs X Y) (hw : w ∈ V \ samePairs X Y)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (he : u*v/w ∈ Signed.diagonal (X ∪ Y)) (hf : u*w/v ∈ Signed.diagonal (X ∪ Y))
    (hg : v*w/u ∈ Signed.diagonal (X ∪ Y)) : False := by
  obtain ⟨x,hx,hxx⟩ := mem_image.mp he
  obtain ⟨y,hy',hxy⟩ := h.solve_edge (mem_sdiff.mp hu).1 hx hxx hf
  have hxx' : x*x = v*u/w := by rw [mul_comm v u]; exact hxx
  obtain ⟨z,hz,hxz⟩ := h.solve_edge (mem_sdiff.mp hv).1 hx hxx' hg
  have hyz : y*z = w := by
    have he : x*x*w=u*v := by rw [hxx,div_mul_cancel]
    rw [← hxy,← hxz,mul_mul_mul_comm x y x z] at he
    exact (mul_left_cancel he).symm
  have xn : x ≠ y := fun he => vw (hxz.symm.trans ((congrArg (· * z) he).trans hyz))
  have yn : y ≠ z := fun he => uv (hxy.symm.trans ((congrArg (x * ·) he).trans hxz))
  have zn : x ≠ z := fun he => uw (hxy.symm.trans
    ((congrArg (· * y) he).trans ((mul_comm _ _).trans hyz)))
  have h₁ := opposite hx hy' xn (hxy ▸ (mem_sdiff.mp hu).2)
  have h₂ := opposite hy' hz yn (hyz ▸ (mem_sdiff.mp hw).2)
  have h₃ := opposite hx hz zn (hxz ▸ (mem_sdiff.mp hv).2)
  tauto

theorem Coloured.path_square (h : Coloured V X Y) (hy : Y.card ≤ X.card)
    (hd : 4*V.card+3 < 4*(X ∪ Y).card+V.card)
    (hu : u ∈ V \ samePairs X Y) (hv : v ∈ V \ samePairs X Y) (hw : w ∈ V \ samePairs X Y) :
    u*v/w ∈ Signed.diagonal (X ∪ Y) := by
  exact h.cross_in hy (h.path_mixed hd hu hv hw)

theorem Coloured.impossible (h : Coloured V X Y) (hy : Y.card ≤ X.card)
    (hd : 4*V.card+3 < 4*(X ∪ Y).card+V.card) : False := by
  have hl : 2 < (V \ samePairs X Y).card := by
    have := card_le_card h.sub
    have := h.cap
    have ht := card_sdiff_add_card_inter V (samePairs X Y)
    have hi : (V ∩ samePairs X Y).card ≤ (samePairs X Y).card := card_le_card inter_subset_right
    omega
  obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw⟩ := two_lt_card.mp hl
  exact h.no_triangle hu hv hw uv uw vw (h.path_square hy hd hu hv hw)
    (h.path_square hy hd hu hw hv) (h.path_square hy hd hv hw hu)

/-- The signed direction set has no missing squares whenever the number
of missing squares is at most one third of the point count. -/
theorem complete_if_sparse (ha : AntipodeFree (coords A)) (h1 : 1 ∈ A)
    (hm : (total A).card+3 ≤ 2*A.card) (hk : 3*(missing A).card ≤ A.card) :
    A*A = restricted A := by
  refine Subset.antisymm ?_ (restricted_subset A)
  intro x hx
  by_contra hn
  obtain ⟨V,X,Y,h,hy,hd⟩ := reduce_colours ha h1 hm ⟨x,mem_sdiff.mpr ⟨hx,hn⟩⟩ hk
  exact h.impossible hy hd

end Phase

end Directions
