module

public import Directions.Margin.JamisonDistanceDichotomy

/-!
# Regular polygons in ordinary Euclidean coordinates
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

def polygon (a b : ℂ) (m : ℕ) : Finset ℂ :=
  (roots m).image (fun x => a*x+b)

def Extremal (P : Finset ℂ) : Prop :=
  (∃ a b : ℂ, a ≠ 0 ∧ P = polygon a b P.card) ∨
  (Even P.card ∧ ∃ a b : ℂ, a ≠ 0 ∧ ∃ x ∈ polygon a b (P.card+1),
    P = (polygon a b (P.card+1)).erase x)

theorem polygon_card (ha : a ≠ 0) (b : ℂ) (m : ℕ) : (polygon a b m).card = m := by
  rw [polygon,card_image_of_injective,roots_size]
  exact fun _ _ he => mul_left_cancel₀ ha (add_right_cancel he)

theorem conjugate_root (hm : 0 < m) (hx : x ∈ roots m) : conj x ∈ roots m := by
  rw [mem_roots hm,← map_pow,(mem_roots hm).mp hx,map_one]

theorem round_in_polygon (hr : round F) (hm : 0 < m) (hs : P ⊆ roots m) :
    ∃ a b : ℂ, a ≠ 0 ∧ P.image F ⊆ polygon a b m := by
  have hv : ¬ (hol F = 0 ∧ anti F = 0) := by
    rintro ⟨ha,hb⟩
    exact F.injective.ne one_ne_zero (by rw [map_formula F 1,ha,hb];simp)
  rcases hr with ha | hb
  · refine ⟨anti F,F 0,fun h => hv ⟨ha,h⟩,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨_,conjugate_root hm (hs hx),by rw [map_formula F x,ha,zero_mul,zero_add]⟩
  refine ⟨hol F,F 0,fun h => hv ⟨h,hb⟩,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨_,hs hx,by rw [map_formula F x,hb,zero_mul,add_zero]⟩

theorem lengths_polygon_le (hm : 2000 ≤ m) (hs : P ⊆ polygon a b m) :
    (lengths P).card ≤ m/2 := by
  have ht : lengths P ⊆ (lengths (roots m)).image (‖a‖ * ·) := by
    intro r hr
    obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_lengths.mp hr
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (hs hx)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (hs hy)
    have hn : u ≠ v := by rintro rfl; exact hne rfl
    exact mem_image.mpr ⟨_,mem_lengths.mpr ⟨u,hu,v,hv,hn,rfl⟩,
      by rw [add_sub_add_right_eq_sub,← mul_sub,Complex.norm_mul]⟩
  exact ((card_le_card ht).trans card_image_le).trans
    (lengths_roots (m:=m) (P:=roots m) Subset.rfl (by rw [roots_size];omega)
      (by rw [roots_size];omega)).le

end Chord

end Directions
