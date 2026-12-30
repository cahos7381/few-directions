module

public import Lift30.Background.Structure.BorderAngleTip

/-!
# Disjoint cross-row matches and the two-vacancy certificate
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Margin

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)


theorem cross_tally (hg : g≠0) (hc : c≠0) (hd : Distinct g n)
    (hp : p≤n) (hq : q≤n) (ha : A=twinSet g c p q)
    (hs : ∀ i<p, ∀ j<q, g^i≠c*g^j) (hi : i+l≤p) (hj : j+l≤q)
    (hl : i+j+l=k+1) : 2*l≤tally A (c*g^k) := by
  let U := (Ico i (i+l)).image (fun a => g^a)
  let V := (Ico j (j+l)).image (fun b => c*g^b)
  have hu : U.card=l := by
    unfold U
    rw [card_image_of_injOn,Nat.card_Ico,Nat.add_sub_cancel_left]
    intro u hu v hv h
    have := mem_Ico.mp hu
    have := mem_Ico.mp hv
    exact hd.inj hg (by omega) (by omega) h
  have hv : V.card=l := by
    unfold V
    rw [card_image_of_injOn,Nat.card_Ico,Nat.add_sub_cancel_left]
    intro u hu v hv h
    have := mem_Ico.mp hu
    have := mem_Ico.mp hv
    exact hd.inj hg (by omega) (by omega) (mul_left_cancel₀ hc h)
  have he : Disjoint U V := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb',hh⟩ := mem_image.mp hy
    have := mem_Ico.mp ha'
    have := mem_Ico.mp hb'
    exact hs _ (by omega) _ (by omega) hh.symm
  have hA (a : ℕ) (h : a<p) : g^a∈A := ha.symm ▸ mem_twinSet.mpr (.inl ⟨_,h,rfl⟩)
  have hB (b : ℕ) (h : b<q) : c*g^b∈A := ha.symm ▸ mem_twinSet.mpr (.inr ⟨_,h,rfl⟩)
  have hf : U∪V⊆A.filter (pairedAt A (c*g^k)) := by
    intro x hx
    apply mem_filter.mpr
    rcases mem_union.mp hx with hx'|hx'
    · obtain ⟨a,h,rfl⟩ := mem_image.mp hx'
      have := mem_Ico.mp h
      exact ⟨hA _ (by omega),_,hB (k-a) (by omega),hs _ (by omega) _ (by omega),
        by rw [mul_left_comm,←pow_add,Nat.add_sub_of_le (by omega)]⟩
    obtain ⟨b,h,rfl⟩ := mem_image.mp hx'
    have := mem_Ico.mp h
    exact ⟨hB _ (by omega),_,hA (k-b) (by omega),(hs _ (by omega) _ (by omega)).symm,
      by rw [mul_assoc,←pow_add,Nat.add_sub_of_le (by omega)]⟩
  have hh := card_le_card hf
  rw [card_union_of_disjoint he,hu,hv,←two_mul] at hh
  exact hh

theorem cross_cut (hu : UnitSet A) (ha : 0<A.card) (hs : s∈products A)
    (ht : t∈products A) (h : Near (products A) s t)
    (hc : 2*A.card≤tally A s+tally A t+2) : Certificate A 2 := by
  obtain ⟨w,d,a,F,o⟩ := cut_exists hu hs ht h.1 h.2
  have hl := vacancies_lower o.reg (by rw [card_image_of_injective _ F.injective];exact ha) 0
  have he := o.vacancies_eq
  exact ⟨_,hs,_,ht,h.1,h.2,by omega⟩

end Turn.Margin

end Directions
