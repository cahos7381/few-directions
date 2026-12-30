module

public import Addenda.Configurations.AxisEquation

/-!
# The two ways to split a four-set into cancelling pairs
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

def parallel (X : Finset ℂ) (p : ℂ) : Prop :=
  ∃ a b c d : ℂ, X = {a,b,c,d} ∧ a*b = -p ∧ c*d = -p

def splitQuad (X : Finset ℂ) (p : ℂ) : Prop := SymmetricAtZero X ∨ parallel X p

theorem Pair.axis_ne (q : Pair O A u (-u)) (hx : x ∈ A) : x^2 ≠ code u := by
  intro e
  have hn : u ≠ 0 := fun h => q.diff (by simp [h])
  have he : code x = code u := (code_unit (q.unit x hx)).trans e
  have hd := (code_eq_iff_det (unit_ne (q.unit x hx)) hn).mp he
  apply q.gen.turn_ne q.left q.right (q.sub hx) q.diff (q.ul hx).symm (q.vr hx).symm
  simp only [turn,det,neg_re,neg_im,sub_re,sub_im] at *
  linear_combination 2*hd

theorem split_of_pair (hX : X = {a,b,c,d}) (ha : a^2 ≠ p) (hc : c^2 ≠ p)
    (hv : vertexSum a b c d p = 0) (hf : (a+b)*(p+c*d) = 0) :
    splitQuad X p := by
  have hg : (c+d)*(p+a*b) = 0 := by unfold vertexSum at hv;linear_combination hv-hf
  rcases mul_eq_zero.mp hf with h|h
  · have hb := eq_neg_of_add_eq_zero_right h
    have hn : p+a*b ≠ 0 := fun he => ha (by rw [hb] at he;linear_combination -he)
    have hd := eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hg).resolve_right hn)
    left
    subst b d X
    intro x hx
    simp only [mem_insert,mem_singleton] at hx ⊢
    rcases hx with rfl|rfl|rfl|rfl <;> simp
  have hn : c+d ≠ 0 := by
    intro he
    have hd := eq_neg_of_add_eq_zero_right he
    apply hc
    rw [hd] at h
    linear_combination -h
  right
  exact ⟨a,b,c,d,hX,by linear_combination (mul_eq_zero.mp hg).resolve_left hn,
    by linear_combination h⟩

theorem parallel_sum (h₁ : a*b = -p) (h₂ : c*d = -p) : vertexSum a b c d p = 0 := by
  unfold vertexSum
  linear_combination (c+d)*h₁ + (a+b)*h₂

theorem Pair.from_split (q : Pair O A u (-u)) (ha : 5 ≤ A.card)
    (hs : X ⊆ A) (hx : X.card = 4) (ht : splitQuad X (code u)) :
    OnConic (insert (-u) (insert u X)) := by
  rcases ht with ht|⟨a,b,c,d,hX,ht,hu⟩
  · rw [q.direction ha hs hx,(axis_zero (fun _ h => q.unit _ (hs h)) hx).mpr ht]
    simp [det]
  have hB : a ≠ b := by
    intro he
    rw [hX,he,insert_idem] at hx
    have := card_le_three (a := b) (b := c) (c := d)
    omega
  have hD : c ≠ d := by
    intro he
    rw [hX,he,pair_eq_singleton] at hx
    have := card_le_three (a := a) (b := b) (c := d)
    omega
  exact (q.vertex_sum ha hs hx hX hB hD).mpr (parallel_sum ht hu)

end Trace

end Directions
