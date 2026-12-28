module

public import Directions.NearMinimum.CompleteObsOrbits

/-!
# From a positive fraction of complete rows to a sharp exceptional set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound Third
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}

def extremes (Q D : ℕ) := max 6 (max (6*Q+1) (minimum Q D (accuracy Q D)))

def outside (P X : Finset ℂ) := ((P \ X).erase 0).image symmetry

theorem orbit_size (hp : General P) (hs : X ⊆ P) (ho : (outside P X).card ≤ m) :
    P.card ≤ X.card + max 1 (2*m) ∧ (0 ∈ P → P.card ≤ X.card + m+1) := by
  let E := P \ X
  let B := E.erase 0
  have hb : B ⊆ P := (erase_subset ..).trans sdiff_subset
  have h₀ : 0 ∉ B := notMem_erase _ _
  have he : E.card + X.card = P.card := card_sdiff_add_card_eq_card hs
  have he' : E.card ≤ B.card+1 := by unfold B;rw [card_erase_eq_ite];split <;> omega
  have hc := pairs_card B
  change (B.image symmetry).card ≤ m at ho
  by_cases hz : 0 ∈ P
  · have hi : Set.InjOn symmetry ↑B := by
      intro x hx y hy hxy
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxy with he|he
      · exact he
      exact hp.fan_injective hz hb h₀ hx hy (by simp only [fan,sub_zero,he,code_neg])
    rw [card_image_of_injOn hi] at ho
    exact ⟨by omega,fun _ => by omega⟩
  have hn : 0 ∉ E := fun h => hz (mem_sdiff.mp h).1
  have hB : B=E := erase_eq_of_notMem hn
  rw [hB] at hc ho
  exact ⟨by omega,fun h => (hz h).elim⟩

namespace Stage
variable (a₀ : Stage P X I T D Q)
include a₀

theorem coarse (hd : 0<D) (hn : extremes Q D ≤ P.card) :
    (P \ X).card ≤ 2*target Q D := by
  obtain ⟨h₁,h₂,h₃⟩ := (max_le_iff.trans (and_congr_right' max_le_iff)).mp hn
  have hu : (outside P X).card ≤ Q*D := by
    by_contra! h
    have hc := a₀.count h₁ hd h₃ (le_refl _) (show target Q D ≤ _ from h)
    unfold target at hc
    linarith only [hc,h₂,a₀.many,Nat.mul_le_mul_left (Q*D) a₀.many,Nat.zero_le (Q*X.card)]
  have ht := (orbit_size a₀.cfg.gen a₀.sub hu).1
  have he := card_sdiff_add_card_eq_card a₀.sub
  unfold target
  omega

theorem orbits (hD : 0<D) (hk : 0<k) (hd : d ≤ Q)
    (hr : k*P.card ≤ d*I.card+s) (hn : extremes Q D ≤ P.card)
    (hn' : margin Q d D s < P.card) :
    (outside P X).card ≤ bins d k D := by
  obtain ⟨h₁,_,h₃⟩ := (max_le_iff.trans (and_congr_right' max_le_iff)).mp hn
  have hq := Nat.pos_of_mul_pos_right ((Nat.zero_le _ |>.trans_lt hn').trans_le a₀.size_le)
  have hc := a₀.coarse hD hn
  have ha := card_sdiff_add_card_eq_card a₀.sub
  have hx : P.card ≤ X.card+2*target Q D := by omega
  have hj := (a₀.cfg.loss h₁ a₀.colors_le X).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right (6*D) hc) _)
  obtain ⟨ht,hb⟩ := gap hk (d:=d) (D:=D) hd
  by_contra! he
  exact stop hq hd hD hn' ht hb hx hr hj (a₀.count h₁ hD h₃ ht he)

end Stage

end CompleteViews

end Directions
