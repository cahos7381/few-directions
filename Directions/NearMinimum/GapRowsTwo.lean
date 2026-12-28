module

public import Directions.NearMinimum.GapRowsSingle

/-!
# Two missing points cannot support five starts
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}
namespace Board
variable {e₀ : G × G} {w₀ : Color}
open scoped Pointwise
variable {A' B' Y' X' W' S' : Finset G} {a' b' x' y' z' : G}

variable {U' V' H' M' Q' R' : Finset G} {u' v' m' q' : G}

theorem double_hole (hg : IsFiniteSubgroup H') (ha : A' ⊆ H')
    (hm : M'.card=2) (he : Disjoint A' M') (hv : V'.card=3) (ho : 1∈V')
    (hq : 5 ≤ Q'.card)
    (hw : ∀ x ∈ A', Q' ⊆ translate x M' ∪ translate (x*x) V') :
    A'.card ≤ 4 := by
  by_contra! hl
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<A'.card by omega)
  have ht := vacancy hv ⟨x,hx⟩ hw
  obtain ⟨m,h₁,n,h₂,hne⟩ := one_lt_card.mp (show 1<M'.card by omega)
  have h (t) (ht' : t∈M') := fitted_card hv ht' (by omega : M'.card+3≤Q'.card) hw
  have hc := card_le_card (h m h₁)
  rw [card_translate] at hc
  have hk (t) (ht' : t∈M') : translate t A'=Q' :=
    eq_of_subset_of_card_le (h t ht') (by rw [card_translate];omega)
  have hp : Nat.Prime A'.card := by
    rw [show A'.card=5 by omega]
    decide
  have hper := (prime_cycle hg ha hp hne ((hk m h₁).trans (hk n h₂).symm)).2
  have hs : x*x ∈ translate m A' := by
    rw [hk m h₁, fitted hv (by omega) (hw x hx)]
    exact mem_union_right _ (by simpa only [mul_one] using
      (mem_translate ho : (x*x)*1 ∈ translate (x*x) V'))
  obtain ⟨y,hy,hey⟩ := mem_translate_iff.mp hs
  have hu : y*m ∈ translate y A' := by
    rw [mul_comm y m,hey,←hper x hx y hy]
    exact mem_translate hx
  exact disjoint_left.mp he (mem_translate_self.mp hu) h₁

theorem ordinary_bound (hk : 1 ≤ k) (hl : k ≤ 3) : 4-k ≤ ordinary n k := by
  have hw : 1≤ways n := by unfold ways;split <;> decide
  have hs : 4-k ≤ slots n k := by unfold slots;split <;> omega
  exact hs.trans (Nat.le_mul_of_pos_left _ hw)

theorem extra_bound (hk : 1 ≤ k) (hl : k ≤ 3) : 4-k ≤ extra n D k := by
  unfold extra
  split
  · omega
  exact ordinary_bound hk hl

theorem extra_ordinary : ordinary n k ≤ extra n D k := by
  unfold extra
  split
  next h =>
    have hp : ¬ Even n := by rw [Nat.even_iff];omega
    have hd : ¬3∣n := by omega
    simp [ordinary,ways,slots,hp,hd]
  exact le_rfl

end Board

end CompleteViews

end Directions
