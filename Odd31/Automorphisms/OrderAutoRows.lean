/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Automorphisms.OrderAutoPolygon
public import Odd31.Automorphisms.OrderAutoCorners

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Symmetry

open Atlas Directions.Critical.System OrderTypes

open Complex OrderTypes.Rows

/-! The large row cases. A symmetry of positive sign sends the left
endpoint of the top line to itself or to its opposite. -/

variable {r m n : ℕ} {f : ℂ → ℂ}

theorem row_reflection (r m n : ℕ) :
    ∃ F : PlaneMap, Signed (rowModel r m n) (rowModel r m n) F (-1) := by
  let F := changeAxes (-1) (r-1 : ℝ) 0 1 0 0 (by norm_num)
  have hz : F 0 = 0 := by apply Complex.ext <;> simp [F]
  have he (x : ℝ) : F (x • (1:ℂ)) = x • (-1:ℂ) := by apply Complex.ext <;> simp [F]
  have hh (z : ℂ) (hz' : z ∈ row r) : F z ∈ row r := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz'
    rw [mem_range] at hi
    refine mem_image.mpr ⟨r-1-i,mem_range.mpr (by omega),?_⟩
    apply Complex.ext <;>
      simp [F,spoke,Nat.cast_sub (show i≤r-1 by omega),Nat.cast_sub (show 1≤r by omega)]
    ring
  refine ⟨F,matrix hz (by norm_num [F,det,signReal]) ?_⟩
  intro z hm
  rcases mem_model.mp hm with rfl|⟨a,ha,rfl⟩|⟨a,ha,rfl⟩|h|h
  · rw [hz]; exact origin_model ..
  · rw [he,smul_neg]; exact neg_doubled (arm_mem _ ha)
  · rw [smul_neg,neg_image hz,he,smul_neg,neg_neg]; exact arm_mem _ ha
  · exact outer_mem _ (hh _ h)
  have ht := hh _ h
  rw [neg_image hz] at ht
  exact mem_model.mpr (Or.inr (Or.inr (Or.inr (Or.inr ht))))

theorem endpoint (hr : 2≤r) (hk : 4≤r ∨ 2≤m+n)
    (hf : Signed (rowModel r m n) (rowModel r m n) f 1) :
    f (spoke 0)=spoke 0 ∨ f (spoke 0)= -spoke 0 := by
  have hb := row_center r m n
  have hz := hf.oriented.center (row_critical hr m n) hb hb
  have h : Centered (rowModel r m n) (rowModel r m n) f := ⟨hf.oriented,hb.mem,hz⟩
  have j : Frame r m n m n f := ⟨h,hr,same_height h hr hk⟩
  obtain ⟨d,hd,ht⟩ := j.affine_top
  have ha := hf.triple 0 hb.mem _ (top0 m n hr) _ (top1 m n hr)
  have hl : det (f (spoke 0)) (f (spoke 1)) < 0 := by
    rw [one_mul,turn,turn,hz,sub_zero,sub_zero,sub_zero,sub_zero] at ha
    exact signReal_neg.mp (ha.symm.trans (signReal_neg.mpr (by norm_num [spoke,det])))
  have h1 := ht 1 hr
  rw [Nat.cast_one,mul_one] at h1
  rw [det,←j.flat,h1] at hl
  have he : d = (f (spoke 0)).im := by
    rcases j.height with hy|hy <;> rcases hd with h'|h' <;> rw [hy,h'] at hl ⊢ <;> linarith
  have ha := ht (r-1) (by omega)
  obtain ⟨a,_,ea⟩ := j.index 0 (by omega)
  obtain ⟨b,hb,eb⟩ := j.index (r-1) (by omega)
  rw [Nat.cast_zero] at ea
  rw [he,ea,eb,←mul_add] at ha
  have hin : (f (spoke 0)).im ≠ 0 := by rcases j.height with h|h <;> norm_num [h]
  have hv : b = a+(r-1) := by exact_mod_cast (mul_left_cancel₀ hin ha)
  have hp : a=0 := by omega
  rw [hp,Nat.cast_zero,mul_zero] at ea
  rcases j.height with hh|hh
  · exact Or.inl (Complex.ext ea hh)
  exact Or.inr (Complex.ext (by simpa [spoke] using ea) hh)

theorem long_rows (hr : 2≤r) (hk : 4≤r ∨ 2≤m+n) : Profile (rowModel r m n) 2 2 := by
  have ht : Answer (rowModel r m n) (spoke 0) 1 {spoke 0,-spoke 0} := by
    constructor
    · intro f hf
      simpa only [mem_insert,mem_singleton] using endpoint hr hk hf
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact ⟨_,first _,rfl⟩
    obtain ⟨F,hF,he⟩ := central (arm (halves m n) ∪ row r)
    exact ⟨F,hF,(he _).trans (mem_singleton.mp hy).symm⟩
  obtain ⟨F,hF⟩ := row_reflection r m n
  have hh := ht.profile hF (row_critical hr m n) (row_center ..) (top0 m n hr)
    (by simp [spoke,Complex.ext_iff])
  rwa [card_pair (by norm_num [spoke,Complex.ext_iff] : spoke 0 ≠ -spoke 0)] at hh

theorem rows (hr : 2≤r) (hb : 3≤r ∨ 2≤m+n) :
    let a := if r=3 ∧ m=1 ∧ n=0 then 4 else 2
    Profile (rowModel r m n) a a := by
  by_cases hk : 4≤r ∨ 2≤m+n
  · simpa only [ite_eq_right (show ¬(r=3 ∧ m=1 ∧ n=0) by omega)] using long_rows hr hk
  obtain rfl : r=3 := by omega
  have hw : (m=0 ∧ n=0) ∨ (m=1 ∧ n=0) ∨ (m=0 ∧ n=1) := by omega
  rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact corner0
  · exact corner1
  exact corner2

end Symmetry

end Directions.Critical
