module

public import Directions.Margin.Mantle27TorusOffAxis

/-!
# Conclusions of the descent for an undeleted sample
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic.Quad

variable {Q : Quad} {S : Finset (ℂ × ℂ)} {h : ℕ} {x y z t u v g : ℂ}

theorem ordinary_card (hh : 0 < h)
    (hx : ∀ p ∈ S, p.1 ∈ Directions.roots h)
    (hy : ∀ p ∈ S, p.2 ∈ Directions.roots h)
    (he : ∀ p ∈ S, Q.Holds p.1 p.2) :
    S.card ≤ (ordinary S).card+4 := by
  have hm : (-1:ℂ) ≠ 0 := by norm_num
  obtain ⟨A,_,_,_,_,_,heq⟩ := rectangle_data hm hm Q.hd Q.hf hm
    (show (2:ℂ) ≠ 0 ∨ Q.e ≠ 0 from .inl (by norm_num))
  let U := S.filter (fun p => ¬ p.1^2 ≠ -1)
  have hu : U ⊆ S := filter_subset ..
  have hk := fibre_pair_count (S:=U) (F:=A.F)
    (fun p hp => (heq _ _).mpr ((Q.rect (P_root hh (hx p (hu hp))).2.2).mp (he p (hu hp))))
    (fun p hp => (P_root hh (hy p (hu hp))).2.2)
  have hi : U.image Prod.fst ⊆ {Complex.I,-Complex.I} := by
    intro x ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    simp only [mem_insert,mem_singleton]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp
      ((of_not_not (mem_filter.mp hp).2).trans Complex.I_sq.symm)
  have hi' := (card_le_card hi).trans (card_le_two ..)
  have ht : (ordinary S).card + U.card = S.card :=
    card_filter_add_card_filter_not (s:=S) (fun p => p.1^2 ≠ -1)
  omega

theorem strong_large (hh : 0 < h)
    (hx : ∀ p ∈ S, p.1 ∈ Directions.roots h)
    (hy : ∀ p ∈ S, p.2 ∈ Directions.roots h)
    (he : ∀ p ∈ S, Q.Holds p.1 p.2)
    (hg : Q.Strong S) (hc : 24 < S.card) :
    Q.Integral ∧ S.card ≤ 32 ∧ (Q.e/2 ∈ O → S.card ≤ 28) := by
  have ho := ordinary_card hh hx hy he
  have hsc : Scaled S Prod.fst Prod.snd h 1 1 :=
    fun p hp => by simpa only [one_mul] using And.intro (hx p hp) (hy p hp)
  obtain ⟨m,hm,v,hv,hu,hs⟩ := Q.terminal hh one_ne_zero O.one_mem hsc he hg hc
    (fun p hp => (P_root hh (hy p hp)).2.1)
  have ht : ordinary S ⊆ S := filter_subset ..
  obtain ⟨hi,h₅,h₆⟩ := Q.terminal_bound hm hv hu hs (fun p hp => (P_root hh (hy p (ht hp))).1)
    (fun p hp => he p (ht hp)) (by omega)
  have heq : ordinary S = S := by
    apply filter_true_of_mem
    intro p hp
    obtain ⟨h₇,h₈,h₉⟩ := P_root hh (hy p hp)
    exact Q.not_quarter hi h₉ h₇ h₈ (he p hp)
  rw [heq] at h₅ h₆
  exact ⟨hi,h₅,h₆⟩

end Dyadic.Quad

end Directions.Biquad
