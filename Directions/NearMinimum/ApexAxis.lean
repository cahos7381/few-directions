module

public import Directions.Occupancy.ApexCount

/-!
# Recovering the pole and its axis

Every point of the visible open arc, when present, is nonextreme. The
only possible hole is on the axis of the two tangencies. Reflecting the
interior point therefore forces it to lie on the same axis.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Apex

open Chord

variable {A : Finset ℂ} {p z t u : ℂ} {j : ℕ}

structure Visible (A : Finset ℂ) (p z : ℂ) : Prop where
  mem : z ∈ A
  high : 1 < (z*conj p).re
  unique : ∀ x ∈ A, x ≠ z → (x*conj p).re ≤ 1

theorem visible (h : Saturated A p j) (hg : General (insert p A))
    (hi : SingleInterior (insert p A) z) : Visible A p z := by
  obtain ⟨t,ht,u,hu,hne,ht',hu'⟩ := h.contacts
  have ht₁ := roots_unit h.pos (h.sub ht)
  have hu₁ := roots_unit h.pos (h.sub hu)
  have hl := ht'.outside ht₁ h.off
  have hp : p ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hl)
  have hz : z ∈ A := by
    refine (mem_insert.mp hi.1).resolve_left ?_
    rintro rfl
    apply hi.not_vertex (furthest hg hi.1 hp ?_)
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact le_rfl
    rw [roots_unit h.pos (h.sub hx)]
    exact hl.le
  have hz₁ := roots_unit h.pos (h.sub hz)
  refine ⟨hz,?_,?_⟩
  · by_contra! hlow
    apply hi.not_vertex
    apply vertex_axis hg hi.1 (unit_ne hz₁)
    intro y hy
    rw [unit_conj hz₁,one_re,proj_swap]
    rcases mem_insert.mp hy with rfl|hy
    · exact hlow
    have := (abs_le.mp (projection_le hz₁ (conj y))).2
    rwa [norm_conj,roots_unit h.pos (h.sub hy)] at this
  intro x hx hn
  by_contra! hhigh
  exact behind ht' hu' hne ht₁ hu₁ (roots_unit h.pos (h.sub hx)) h.off hhigh
    (mem_insert_self ..) (mem_insert_of_mem ht) (mem_insert_of_mem hu)
    (hi.vertex (mem_insert_of_mem hx) hn)

theorem Visible.axis (hz : Visible A p z) (h : Saturated A p j)
    (hi : SingleInterior (insert p A) z) (hj : 40 < j)
    (ht : t ∈ A) (hu : u ∈ A) (hne : t ≠ u) (ht' : Touch p t) (hu' : Touch p u) :
    z^2 = t*u := by
  have hs : A ⊆ insert p A := subset_insert ..
  have hm : (A \ insert p A).card ≤ 1 := by rw [sdiff_eq_empty_iff_subset.mpr hs]; simp
  have hr := h.sparse (mem_insert_self ..) hi (Or.inl hs) hm hj ht hu hne ht' hu'
  let y := t*u/z
  have hy : y ∈ roots j := by
    unfold y
    rw [div_eq_mul_inv]
    exact mul_mem_roots h.pos (mul_mem_roots h.pos (h.sub ht) (h.sub hu))
      (inv_mem_roots h.pos (h.sub hz.mem))
  have hz₁ := roots_unit h.pos (h.sub hz.mem)
  have heq : y*z = t*u := div_mul_cancel₀ _ (unit_ne hz₁)
  have hzy : z = y := by
    by_cases hy' : y ∈ A
    · have he' : y*conj p = p*conj z := by
        unfold y
        rw [div_eq_mul_inv,mul_right_comm,ht'.axis_eq hu' hne,
          inv_eq_of_mul_eq_one_right (unit_conj hz₁)]
      by_contra hn
      have := hz.unique y hy' (Ne.symm hn)
      rw [he',proj_swap] at this
      exact hz.high.not_ge this
    have hh := (h.only_axis ht hu hne ht' hu' hr hy hy').2
    exact mul_left_cancel₀ (unit_ne (roots_unit h.pos hy)) (heq.trans ((pow_two y).symm.trans hh).symm)
  rw [pow_two]
  exact (congrArg (· * z) hzy).trans heq

theorem base_forced (h : Saturated A p j) (hg : General (insert p A))
    (hi : SingleInterior (insert p A) z) (hj : 40 < j) :
    A = (roots j).erase (-z) ∧ z^2 * conj p = p := by
  obtain ⟨t,ht,u,hu,hne,ht',hu'⟩ := h.contacts
  have hz := visible h hg hi
  have hz₁ := roots_unit h.pos (h.sub hz.mem)
  have e := hz.axis h hi hj ht hu hne ht' hu'
  have hax : z^2*conj p = p := by rw [e,ht'.axis_eq hu' hne]
  have hp0 := norm_pos_iff.mp (zero_lt_one.trans (ht'.outside (roots_unit h.pos (h.sub ht)) h.off))
  have hs : A ⊆ insert p A := subset_insert ..
  have hm : (A \ insert p A).card ≤ 1 := by rw [sdiff_eq_empty_iff_subset.mpr hs]; simp
  have hr := h.sparse (mem_insert_self ..) hi (Or.inl hs) hm hj ht hu hne ht' hu'
  refine ⟨Subset.antisymm ?_ ?_,hax⟩
  · intro x hx
    refine mem_erase.mpr ⟨fun he => ?_,h.sub hx⟩
    exact axis_forbidden hg (mem_insert_self ..) h.off hi.1 hz₁
      (Or.inl (mem_insert_of_mem (he ▸ hx))) hp0 hax
  intro x hx
  obtain ⟨hne',hx⟩ := mem_erase.mp hx
  by_contra hm'
  have he := (h.only_axis ht hu hne ht' hu' hr hx hm').2
  exact hm' (((sq_eq_sq_iff_eq_or_eq_neg.mp (e.trans he.symm)).resolve_right
    (fun hh => hne' (by rw [hh,neg_neg]))) ▸ hz.mem)


theorem real_axis (hz : ‖z‖ = 1) (he : z^2*conj p = p) : ∃ r : ℝ, z*conj p = r := by
  rw [← conj_eq_iff_real,map_mul,starRingEnd_self_apply]
  apply mul_left_cancel₀ (unit_ne hz)
  rw [← mul_assoc,unit_conj hz,one_mul,← mul_assoc,← pow_two,he]

theorem base_rotation (hj : 0 < j) (hz : z ∈ roots j) (h0 : z⁻¹ ≠ 0) :
    ((roots j).erase (-z)).image (multiplyBy _ h0) = base j := by
  have h := unit_ne (roots_unit hj hz)
  ext t
  constructor
  · intro ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨hne,hu⟩ := mem_erase.mp hu
    rw [multiplyBy_apply]
    refine mem_erase.mpr ⟨?_,mul_mem_roots hj (inv_mem_roots hj hz) hu⟩
    intro he
    apply hne
    rw [← mul_inv_cancel_left₀ h u,he,mul_neg_one]
  intro ht
  obtain ⟨hne,ht⟩ := mem_erase.mp ht
  refine mem_image.mpr ⟨z*t,mem_erase.mpr ⟨?_,mul_mem_roots hj hz ht⟩,inv_mul_cancel_left₀ h _⟩
  exact fun he => hne (mul_left_cancel₀ h (by rw [he,mul_neg_one]))

theorem point_forced (h : Saturated A p j) (hg : General (insert p A))
    (hi : SingleInterior (insert p A) z) (hj : 40 < j) :
    z⁻¹ * p = point j := by
  have hz := visible h hg hi
  have hz' := h.sub hz.mem
  have hz1 := roots_unit h.pos hz'
  have hz0 := unit_ne hz1
  obtain ⟨hb,he⟩ := base_forced h hg hi hj
  obtain ⟨r,hr⟩ := real_axis hz1 he
  have hr' : 1 < r := by simpa only [hr,ofReal_re] using hz.high
  have hr0 : 0 < r := zero_lt_one.trans hr'
  have hproj (x : ℂ) : (x*conj p).re = (z⁻¹*x).re * r := by
    have he : x*conj p = z⁻¹*x*(r : ℂ) := by
      rw [← hr,mul_assoc,← mul_assoc x,mul_comm x z,mul_assoc z,inv_mul_cancel_left₀ hz0]
    rw [he,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  have ha : height j * r = 1 := by
    apply le_antisymm
    · have he' : edge j ∈ roots j := (mem_roots h.pos).mpr (edge_root h.pos).pow_eq_one
      have ht : edge j ≠ 1 := by
        intro e
        exact (height_bounds (by omega : 8 < j)).2.1.ne
          (by rw [← edge_re,e,one_re])
      have ht' : edge j ≠ -1 := by
        intro e
        have := (height_bounds (by omega : 8 < j)).1
        rw [← edge_re,e,neg_re,one_re] at this
        linarith
      have hx : z*edge j ∈ A := by
        rw [hb]
        exact mem_erase.mpr ⟨fun e => ht' (mul_left_cancel₀ hz0 (by rw [e,mul_neg_one])),
          mul_mem_roots h.pos hz' he'⟩
      have hx' := hz.unique _ hx (fun e => ht (mul_left_cancel₀ hz0 (by rw [e,mul_one])))
      rwa [hproj,inv_mul_cancel_left₀ hz0,edge_re] at hx'
    obtain ⟨t,ht,_,_,_,ht',_⟩ := h.contacts
    have he' := (contact (roots_unit h.pos (h.sub ht))).mp ht'
    have ht0 : z⁻¹*t ≠ 1 := by
      intro e
      have e' : t = z := by rw [← mul_inv_cancel_left₀ hz0 t,e,mul_one]
      rw [e'] at he'
      exact hz.high.ne he'.symm
    rw [hproj] at he'
    exact he' ▸ mul_le_mul_of_nonneg_right
      (max_re (by omega) (mul_mem_roots h.pos (inv_mem_roots h.pos hz') (h.sub ht)) ht0) hr0.le
  have hx : p = z * r := by rw [← hr,← mul_assoc,← pow_two,he]
  rw [hx,inv_mul_cancel_left₀ hz0,← inv_eq_of_mul_eq_one_right ha,point_real]

theorem forced (h : Saturated A p j) (hg : General (insert p A))
    (hi : SingleInterior (insert p A) z) (hj : 40 < j) :
    ∃ F : PlaneMap, F z = 1 ∧ (insert p A).image F = config j := by
  have hz := h.sub (visible h hg hi).mem
  have h0 := unit_ne (roots_unit h.pos hz)
  let F := multiplyBy _ (inv_ne_zero h0)
  refine ⟨F,inv_mul_cancel₀ h0,?_⟩
  have hF : F p = point j := point_forced h hg hi hj
  rw [image_insert,hF,(base_forced h hg hi hj).1,base_rotation h.pos hz]
  rfl

end Apex

end Directions
