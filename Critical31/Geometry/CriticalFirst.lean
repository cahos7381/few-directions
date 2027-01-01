/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalSaturation

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The first ray is a singleton whenever a second off-axis pair is present. -/

variable {A B E F G U V W D : Finset ℝ} {a b c x y z u v w : ℝ}
  {i j k n m r : ℕ} {f g : ℝ → ℝ}

namespace Chart

variable (C : Chart)

theorem first_single (hr : 1 < C.r) : C.d 0 = 1 := by
  have hf := C.fresh C.some
  by_contra hn
  have hh : 1 < (C.U 0).card := by change 1 < C.d 0;omega
  have hh' : 1 < (C.V 0).card := by rw [C.balance _ C.some]; exact hh
  have hk : 1 < C.a.card := by have := C.large;omega
  obtain ⟨q,ga,_,gv⟩ := C.first_sat.geometric hk hh
  have hq := C.first_sat'.grow_den (by rw [C.count];exact hk)
  have hg := C.inside_sat (i:=0) hr
  have gw := hg.grow_all (hg.grow_num hh' hq) hq
  obtain ⟨u,hu⟩ := C.up _ hr
  have hp := C.hU _ hr _ hu
  apply impossible_split (u:=u) C.large (C.bpos (by decide) hr) ga gv gw
  · have := C.first_sat.full
    have := C.bound _ C.some
    omega
  · have he := hg.full
    rw [C.balance _ C.some,show 0+1=1 by decide] at he
    have := C.bound _ C.some
    have := C.bound _ hr
    norm_num
    omega
  · intro x hx he
    have ht : C.b 1 - x/u < 0 := sub_neg.mpr ((lt_div_iff₀ hp).mpr he)
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨C.plus _ hr _ hx _ hu,ht⟩,neg_sub ..⟩
  intro x hx he
  have hx' := C.positive _ hx
  have hl : C.b 0 < C.b 1 - x/u := by
    rw [C.base]
    exact sub_pos.mpr ((div_lt_iff₀ hp).mpr he)
  have ht := sub_lt_self (C.b 1) (div_pos hx' hp)
  refine mem_image.mpr ⟨_,mem_filter.mpr ⟨C.plus _ hr _ hx _ hu,hl,ht⟩,?_⟩
  rw [C.base,sub_zero,sub_sub_cancel,div_div_eq_mul_div]
  field_simp

theorem up_eq (he : C.d i = 1) (hx : x ∈ C.U i) (hy : y ∈ C.U i) : x = y := by
  by_contra h
  have ht : 1 < (C.U i).card := one_lt_card.mpr ⟨x,hx,y,hy,h⟩
  exact (lt_irrefl _ (he ▸ (show 1 < C.d i from ht)))

theorem down_eq (hi : i < C.r) (he : C.d i = 1) (hx : x ∈ C.V i) (hy : y ∈ C.V i) :
    x = y := by
  by_contra h
  have ht : 1 < (C.V i).card := one_lt_card.mpr ⟨x,hx,y,hy,h⟩
  rw [C.balance _ hi] at ht
  exact (lt_irrefl _ (he ▸ (show 1 < C.d i from ht)))

theorem negative_mem (hr : 1 < C.r) (hz : z ∈ C.D) (hn : z < 0) : -z ∈ C.a := by
  have h : -z ∈ leftWing C.D := mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,hn⟩,rfl⟩
  obtain ⟨x,hx,u,hu,he⟩ := C.first_sat.repr h
  rw [C.up_eq (C.first_single hr) hu C.unit,div_one] at he
  exact he.symm ▸ hx

theorem opposite_mem (hr : 1 < C.r) (hv : v ∈ C.V 0) (hx : x ∈ C.a) : x*v ∈ C.a' := by
  obtain ⟨y,hy,u,hu,he⟩ := C.first_sat'.repr (C.left.hit _ hx _ C.unit)
  rw [C.down_eq C.some (C.first_single hr) hu hv,div_one,
    eq_div_iff (C.hV _ C.some _ hv).ne'] at he
  exact he.symm ▸ hy

end Chart

end Directions.Critical
