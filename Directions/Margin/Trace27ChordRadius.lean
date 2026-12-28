module

public import Directions.Margin.Trace27ChordRatio
public import Directions.Occupancy.Roots

/-!
# The extra radius in the two rotated odd polygons
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical Pointwise ComplexConjugate

namespace Directions.Chord

variable {P : Finset ℂ} {h : ℕ} {x y z : ℂ}

theorem lengths_insert_center (hu : ∀ z ∈ P, ‖z‖ = 1) (hn : P.Nonempty) :
    lengths (insert 0 P) = insert 1 (lengths P) := by
  ext r
  constructor
  · intro hr
    obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_lengths.mp hr
    rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
    · exact False.elim (hxy rfl)
    · simp [hu y hy]
    · simp [hu x hx]
    exact mem_insert_of_mem (mem_lengths.mpr ⟨x,hx,y,hy,hxy,rfl⟩)
  intro hr
  rcases mem_insert.mp hr with rfl|hr
  · obtain ⟨x,hx⟩ := hn
    exact mem_lengths.mpr ⟨x,mem_insert_of_mem hx,0,mem_insert_self ..,unit_ne (hu _ hx),
      by rw [sub_zero,hu x hx]⟩
  obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_lengths.mp hr
  exact mem_lengths.mpr ⟨x,mem_insert_of_mem hx,y,mem_insert_of_mem hy,hxy,rfl⟩

private theorem radius_cube (hz : ‖z‖ = 1) (h₁ : ‖z - 1‖ = 1) : z^3 = -1 := by
  have he := unit_conj h₁
  rw [map_sub,map_one] at he
  have ht : z^2-z+1 = 0 := by
    linear_combination (z-1)*unit_conj hz - z*he
  linear_combination (z+1)*ht

private theorem fourth_rim (hh : 0 < h) (ho : Odd h) (hx : x ∈ rim h) :
    (x^h)^4 = 1 := by
  rcases (mem_rim hh).mp hx with hx|hx
  · rw [hx,one_pow]
  rw [hx,show 4 = 2*2 from rfl,pow_mul,rot_sq ho]
  norm_num

theorem rim_length_ne_one (hh : 0 < h) (ho : Odd h) (hx : x ∈ rim h) (hy : y ∈ rim h) :
    ‖x-y‖ ≠ 1 := by
  intro he
  have hy' := rim_unit hh hy
  have hc : (x/y)^3 = -1 := radius_cube
    (by rw [norm_div,rim_unit hh hx,hy',div_one]) ((length_div_one x y hy').trans he)
  have h₄ : ((x/y)^h)^4 = 1 := by
    rw [div_pow,div_pow,fourth_rim hh ho hx,fourth_rim hh ho hy,div_one]
  have h₃ : ((x/y)^h)^3 = -1 := by
    rw [←pow_mul,mul_comm h,pow_mul,hc,ho.neg_one_pow]
  rw [show 4 = 3+1 from rfl,pow_succ,h₃,neg_one_mul,div_pow] at h₄
  have hr : x^h = -1 * y^h :=
    (div_eq_iff (pow_ne_zero h (unit_ne hy'))).mp (neg_eq_iff_eq_neg.mp h₄)
  have hn : (-y)^h = x^h := by rw [ho.neg_pow,hr,neg_one_mul]
  apply rim_no_opposite hh ho hy
  rw [mem_rim hh,hn]
  exact (mem_rim hh).mp hx

theorem lengths_center_rim (hh : 0 < h) (ho : Odd h) (hs : P ⊆ rim h) (hn : P.Nonempty) :
    (lengths (insert 0 P)).card = (lengths P).card + 1 := by
  rw [lengths_insert_center (fun z hz => rim_unit hh (hs hz)) hn,card_insert_of_notMem]
  intro ht
  obtain ⟨x,hx,y,hy,_,hd⟩ := mem_lengths.mp ht
  exact rim_length_ne_one hh ho (hs hx) (hs hy) hd

end Directions.Chord
