module

public import Addenda.Configurations.AxisSupport

/-!
# A finite list of ratios after raising to a common power
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

namespace Atoms

variable {S T : Finset Mark} {i j f g : Mark} {K : ℕ}


open Frequency

def shifts (K : ℕ) (Y : Finset ℂ) (v : ℂ) :=
  insert (1 : ℂ) (((marks Y) ×ˢ (marks Y)).image fun z => (factor v z.1 / factor v z.2)^K)

theorem shift_size (K : ℕ) (Y : Finset ℂ) (v : ℂ) :
    (shifts K Y v).card ≤ 4*Y.card^2 + 1 := by
  refine (card_insert_le ..).trans ((Nat.add_le_add_right card_image_le 1).trans ?_)
  rw [card_product,mark_size];exact le_of_eq (by ring)

theorem quotient (g : Ref h K p Y v) (q : Regular X p) (hr : X ⊆ roots h)
    (hs : S ⊆ marks X) (hn : 0 < S.card) (ht : S.card < 8) :
    ∃ i ∈ S, ∃ j ∈ marks X \ S,
      (mon (productOf X) j/mon (productOf X) i)^K ∈ shifts K Y v := by
  obtain ⟨⟨i,x⟩,hi,⟨j,y⟩,hj,hv⟩ := crossing g q hr hs hn ht
  obtain ⟨hi,hx⟩ := mem_product.mp hi
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  obtain ⟨hj,hy⟩ := mem_product.mp hj
  have h₁ : (x,i.2) ∈ marks Y := mem_marks.mpr hx
  have h₂ : (y,j.2) ∈ marks Y := mem_marks.mpr hy
  refine ⟨i,hi,j,mem_sdiff.mpr ⟨hj,fun h => hj' (mem_product.mpr ⟨h,hy⟩)⟩,
    mem_insert_of_mem (mem_image.mpr ⟨((x,i.2),(y,j.2)),mem_product.mpr ⟨h₁,h₂⟩,?_⟩)⟩
  have h₃ := unit_ne (roots_unit g.pos (factor_mem g.pos g.sub g.base h₁))
  have h₄ := unit_ne (roots_unit g.pos (factor_mem g.pos g.sub g.base h₂))
  have h₅ := unit_ne (roots_unit g.pos (mon_mem g.pos hr (products g.pos hr) (hs hi)))
  dsimp only [freq] at hv
  dsimp only
  conv_lhs => rw [←one_mul ((_)^K),←hv,←mul_pow]
  congr 1
  field_simp

def reach (D : Finset ℂ) : ℕ → Finset ℂ
  | 0 => {1}
  | n+1 => ((reach D n) ×ˢ D).image (fun z => z.1*z.2)

theorem reach_size (D : Finset ℂ) (n : ℕ) : (reach D n).card ≤ D.card^n := by
  induction n with
  | zero => simp [reach]
  | succ n ih =>
    rw [reach,pow_succ]
    exact card_image_le.trans (by rw [card_product];exact Nat.mul_le_mul_right _ ih)

theorem reach_more (ha : a ∈ reach B n) (hb : b ∈ B) : a*b ∈ reach B (n+1) :=
  mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩

theorem reach_mono (hb : 1 ∈ B) (n : ℕ) : reach B n ⊆ reach B (n+1) := by
  intro a ha
  simpa using reach_more ha hb

end Atoms

end Trace

end Directions
