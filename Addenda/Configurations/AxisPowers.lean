module

public import Addenda.Configurations.AxisReach

/-!
# Two ratios determine the square of a vertex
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

def targets (D : Finset ℂ) := (D ×ˢ D).image (fun z => z.1*z.2)

theorem vertex (g : Ref h K p Y v) (q : Regular X p) (hr : X ⊆ roots h)
    (hx : x ∈ X) : x^(2*K) ∈ targets (reach (shifts K Y v) 7) := by
  have hc : (X.erase x).card = 3 := by rw [card_erase_of_mem hx,q.size]
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := card_eq_three.mp hc
  have ha : a ∈ X := erase_subset x X (by rw [he];simp)
  have hb : b ∈ X := erase_subset x X (by rw [he];simp)
  have ht : c ∈ X := erase_subset x X (by rw [he];simp)
  have h₁ := ratios (i := (b,true)) (j := (c,false)) g q hr (mem_marks.mpr hb) (mem_marks.mpr ht)
  have h₂ := ratios (i := (a,true)) (j := (x,true)) g q hr (mem_marks.mpr ha) (mem_marks.mpr hx)
  refine mem_image.mpr ⟨(_, _),mem_product.mpr ⟨h₁,h₂⟩,?_⟩
  have h₃ := unit_ne (roots_unit g.pos (hr ha))
  have h₄ := unit_ne (roots_unit g.pos (hr hb))
  have h₅ := unit_ne (roots_unit g.pos (hr ht))
  have hu : productOf X = x*(a*(b*c)) := by
    rw [productOf,←mul_prod_erase _ _ hx,he]
    simp [hab,hac,hbc]
  simp only [mon,hu,Bool.false_eq_true,ite_true,ite_false]
  rw [←mul_pow,pow_mul]
  congr 1
  field_simp

theorem fibres (hk : 0 < K) (ha : 0 ∉ A) (z : ℂ) :
    (A.filter fun x => x^K = z).card ≤ K := by
  rcases (A.filter fun x => x^K = z).eq_empty_or_nonempty with e|⟨y,hy⟩
  · simp [e]
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  have hn : y ≠ 0 := fun e => ha (e ▸ hy)
  refine le_trans ?_ (card_roots hk).le
  apply card_le_card_of_injOn (· / y)
  · intro x hx
    rw [mem_coe,mem_roots hk,div_pow,(mem_filter.mp hx).2,←he,div_self (pow_ne_zero _ hn)]
  intro a _ b _ e
  exact (div_left_inj₀ hn).mp e

theorem targets_size (D : Finset ℂ) : (targets D).card ≤ D.card^2 := by
  rw [pow_two,←card_product]
  exact card_image_le

def vertices (A : Finset ℂ) (u : ℂ) := (remainder A u).biUnion id

theorem vertices_sub (A : Finset ℂ) (u : ℂ) : vertices A u ⊆ A := by
  intro x hx
  obtain ⟨X,hX,h⟩ := mem_biUnion.mp hx
  exact (mem_rem.mp hX).1 h

end Atoms

end Trace

end Directions
