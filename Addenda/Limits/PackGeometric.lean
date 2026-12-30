module

public import Addenda.Limits.PackDetect

/-!
# Removing diameters and pairs of parallel chords
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical
open Trim LinearBound

namespace Triple
namespace Packing

variable {h i j k l n m a b c d t : ℕ} {z x y p : ℂ}
variable {L R W : List ℕ} {A X : Finset ℂ}

def apart (x y p : ℂ) : Prop := x+y ≠ 0 ∧ x*y ≠ -p

variable {u v w : ℂ}

theorem no_pair (hu : Phase.UnitSet X) (hc : X.card = 4) (he : X = {x,y,u,v})
    (ha : ∀ w ∈ X, w^2 ≠ p) (hv : moment X p (productOf X) = 0)
    (hs : ¬splitQuad X p) : apart x y p := by
  have hx := ha x (by rw [he];simp)
  have hy := ha u (by rw [he];simp)
  rw [moment_four hu hc he] at hv
  constructor
  · intro ht
    exact hs (split_of_pair he hx hy hv (by rw [ht,zero_mul]))
  intro ht
  have hr : vertexSum u v x y p = 0 := by
    unfold vertexSum at hv ⊢
    linear_combination hv
  exact hs (split_of_pair (a := u) (b := v) (c := x) (d := y) (by rw [he];ext;simp;tauto)
    hy hx hr (by rw [ht,add_neg_cancel,mul_zero]))

theorem nonsplit (hu : Phase.UnitSet X) (hc : X.card = 4) (he : X = {x,y,u,v})
    (ha : ∀ w ∈ X, w^2 ≠ p) (hv : moment X p (productOf X) = 0) :
    ¬splitQuad X p ↔ apart x y p ∧ apart x u p ∧ apart x v p := by
  constructor
  · intro hs
    refine ⟨no_pair hu hc he ha hv hs,no_pair (u := y) (v := v) hu hc ?_ ha hv hs,
      no_pair (u := y) (v := u) hu hc ?_ ha hv hs⟩
    · exact show X = {x,u,y,v} by rw [he];ext;simp;tauto
    exact show X = {x,v,y,u} by rw [he];ext;simp;tauto
  rintro ⟨h₁,h₂,h₃⟩ hs
  have hx : x ∈ X := by rw [he];simp
  have hn := unit_ne (hu _ hx)
  have h (w) (hw : w ∈ X) (hd : x ≠ w) : apart x w p := by
    rw [he] at hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact (hd rfl).elim
    · exact h₁
    · exact h₂
    exact h₃
  rcases hs with hs|hs
  · exact (h _ (hs x hx) (fun e => hn (neg_eq_self.mp e.symm))).1 (add_neg_cancel _)
  have hm : X ∈ paired X p := mem_paired.mpr ⟨Subset.refl _,hc,hs⟩
  obtain ⟨hw,hd⟩ := paired_at (fun hz => unit_ne (hu _ hz) rfl) hm hx
  exact (h _ hw hd).2 ((mate_eq hn).mp rfl)

end Packing
end Triple

end Trace

end Directions
