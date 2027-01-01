/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderRowMap

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

open Directions.Critical.System

namespace Rows

open Complex

variable {P Q : Finset ℂ} {f : ℂ → ℂ} {r s m n i j : ℕ} {x y z : ℂ} {u : ℝ}

def trace (P : Finset ℂ) (x y : ℂ) := P.filter fun z => turn x y z = 0

def level (P : Finset ℂ) (u : ℝ) := P.filter fun z => z.im=u

theorem level_card (hu : u=1 ∨ u= -1) (r m n : ℕ) :
    (level (rowModel r m n) u).card = r := by
  rcases hu with rfl|rfl
  · have he : level (rowModel r m n) 1 = row r := by
      ext x
      rw [level,mem_filter]
      constructor
      · rintro ⟨hx,h⟩
        obtain ⟨l,hl,rfl⟩ := top hx h
        exact mem_image.mpr ⟨l,mem_range.mpr hl,rfl⟩
      intro hx
      refine ⟨outer_mem _ hx,?_⟩
      obtain ⟨l,_,rfl⟩ := mem_image.mp hx
      rfl
    rw [he,row_card]
  have he : level (rowModel r m n) (-1) = (row r).image Neg.neg := by
    ext x
    rw [level,mem_filter,mem_image]
    constructor
    · rintro ⟨hx,h⟩
      obtain ⟨l,hl,rfl⟩ := bottom hx h
      exact ⟨_,mem_image.mpr ⟨l,mem_range.mpr hl,rfl⟩,rfl⟩
    rintro ⟨v,hv,rfl⟩
    refine ⟨neg_doubled (outer_mem _ hv),?_⟩
    obtain ⟨l,_,rfl⟩ := mem_image.mp hv
    rfl
  rw [he,card_image_of_injective _ neg_injective,row_card]

theorem tilted (r m n : ℕ) (h : x.im ≠ y.im) : (trace (rowModel r m n) x y).card ≤ 3 := by
  let T := trace (rowModel r m n) x y
  have hi : Set.InjOn Complex.im (↑T : Set ℂ) := by
    intro a ha b hb he
    obtain ⟨_,ha⟩ := mem_filter.mp ha
    obtain ⟨_,hb⟩ := mem_filter.mp hb
    apply Complex.ext _ he
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    simp only [turn,det,sub_re,sub_im,he] at ha hb
    linarith
  have hh : T.image Complex.im ⊆ ({0,1,-1} : Finset ℝ) := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    simpa only [mem_insert,mem_singleton] using row_y (mem_filter.mp hz).1
  have hu := card_le_card hh
  rw [card_image_of_injOn hi] at hu
  exact hu.trans (by norm_num)

theorem trace_level (P : Finset ℂ) (he : x.im = y.im) (hn : x ≠ y) :
    trace P x y = level P x.im := filter_congr (fun _ _ => level_iff he hn)

theorem trace_card (h : Centered P Q f) (hx : x ∈ P) (hy : y ∈ P) :
    (trace P x y).card = (trace Q (f x) (f y)).card :=
  h.orient.filtered (fun z => turn x y z = 0) (fun z => turn (f x) (f y) z = 0)
    (fun _ => h.orient.zero hx hy)

theorem heavy_line (h : Centered (rowModel r m n) (rowModel s i j) f)
    (hx : x ∈ rowModel r m n) (he : x.im=0) (hn : x≠0) (hk : 2≤m+n) :
    (f x).im=0 := by
  by_contra hu
  have ht := tilted s i j (show (0:ℂ).im ≠ (f x).im by exact Ne.symm hu)
  have hs := h.radial_card hx
  have hv : trace (rowModel s i j) 0 (f x) = radialTrace (rowModel s i j) (f x) := by
    simp [trace,radialTrace,turn]
  rw [hv,←hs,rowModel,middle_card (Pos.halves m n) (positive_row r) he hn,halves_card] at ht
  omega

theorem top0 (m n : ℕ) (hr : 2 ≤ r) : spoke 0 ∈ rowModel r m n := by
  simpa only [Nat.cast_zero] using FamilyKey.rows_member m n (show 0<r by omega)

theorem top1 (m n : ℕ) (hr : 2 ≤ r) : spoke 1 ∈ rowModel r m n := by
  simpa only [Nat.cast_one] using FamilyKey.rows_member m n (show 1<r by omega)

theorem top_ne : spoke 0 ≠ spoke 1 := by simp [spoke,Complex.ext_iff]

theorem same_height (h : Centered (rowModel r m n) (rowModel s i j) f)
    (hr : 2≤r) (hk : 4≤r ∨ 2≤m+n) : (f (spoke 0)).im = (f (spoke 1)).im := by
  have hx := top0 m n hr
  have hy := top1 m n hr
  rcases hk with hk|hk
  · by_contra hn
    have ht := tilted s i j hn
    rw [←trace_card h hx hy,trace_level _ (x:=spoke 0) (y:=spoke 1) rfl top_ne,
      level_card (u:=(spoke 0).im) (Or.inl rfl)] at ht
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (halves m n).card by rw [halves_card];omega)
  have hp := Pos.halves m n _ ha
  have hu := arm_mem (row r) ha
  have hh := heavy_line h hu (by simp) (smul_ne_zero hp.ne' one_ne_zero) hk
  have he := h.orient.product h.origin hu hx hy
  have hl : 0 < turn 0 (a • (1:ℂ)) (spoke 0) * turn 0 (a • (1:ℂ)) (spoke 1) := by
    simpa [turn,spoke,det] using mul_pos hp hp
  have hw := signReal_pos.mp (he.symm.trans (signReal_pos.mpr hl))
  simp only [turn,h.fixed,sub_zero,det,hh,zero_mul,sub_zero] at hw
  have hs : 0 < (f (spoke 0)).im * (f (spoke 1)).im := by
    rw [mul_mul_mul_comm,←sq] at hw
    exact pos_of_mul_pos_right hw (sq_nonneg _)
  rcases row_y (h.orient.maps hx) with h₁|h₁|h₁ <;>
    rcases row_y (h.orient.maps hy) with h₂|h₂|h₂ <;>
      first | exact h₁.trans h₂.symm | norm_num [h₁,h₂] at hs

theorem outside_height (h : Centered (rowModel r m n) (rowModel s i j) f)
    (hr : 2≤r) (he : (f (spoke 0)).im=(f (spoke 1)).im) :
    (f (spoke 0)).im=1 ∨ (f (spoke 0)).im= -1 := by
  have hx := top0 m n hr
  have hy := top1 m n hr
  apply (row_y (h.orient.maps hx)).resolve_left
  intro hn
  have ht := (h.radial hx hy).not.mp (by norm_num [spoke,det])
  exact ht (by simp [det,←he,hn])

theorem dimension (h : Centered (rowModel r m n) (rowModel s i j) f)
    (hr : 2≤r) (he : (f (spoke 0)).im=(f (spoke 1)).im) :
    r=s ∧ m+n=i+j := by
  have hx := top0 m n hr
  have hy := top1 m n hr
  have ht := trace_card h hx hy
  have hn := (h.pair hx hy).not.mpr top_ne
  rw [trace_level _ (x:=spoke 0) (y:=spoke 1) rfl top_ne,
    trace_level _ he hn,level_card (u:=(spoke 0).im) (Or.inl rfl),
    level_card (outside_height h hr he)] at ht
  have hu := h.orient.card
  rw [rows_card,rows_card] at hu
  omega

end Rows

end OrderTypes

end Directions.Critical
