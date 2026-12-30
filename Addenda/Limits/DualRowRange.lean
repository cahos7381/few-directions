module

public import Addenda.Limits.DualRowMatched

/-!
# A common numerical rule for even cardinality or odd order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.DoubleArc

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Threshold Turn.Petals

open Turn.Rise

theorem even_order (hn : 5≤P.card) (he : OnEllipse P) (hx : Set.InjOn re ↑P)
    (hv : vacancies P i=2) (hp : Even P.card) (hm : Even (lines P).card)
    (hN : 0<N) (ho : FitsOrder P N) : Even N := by
  obtain ⟨F,g,c,o⟩ := extract_duo ⟨he.general,hx⟩ he hn hv
  rw [show (P.card+1)/2=P.card/2 by rw [Nat.even_iff] at hp;omega] at o
  have hu := o.unit
  rw [card_lines,←card_codes_affine F P,←prod_card] at hm
  apply o.parity hm hN
  obtain ⟨L,hL⟩ := ho
  refine ⟨F.symm.trans L,?_⟩
  change (P.image F).image (L ∘ F.symm)⊆_
  rw [←image_image,image_affine_symm];exact hL

def basic (n m N : ℕ) :=
  n≤m ∧ m≤N ∧ m+7≤3*n ∧ (m=N ∨ 2*n≤m+3 ∨ (2*n=m+4 ∧ Even n))
    ∧ (Even n → Even m → Even N)

theorem basic_needed (hn : 5≤P.card) (hx : Set.InjOn re ↑P)
    (hv : vacancies P i=2) (ho : ExactOrder P N) :
    basic P.card (lines P).card N := by
  have he := ho.fits.ellipse ho.1
  have hP : Regular P := ⟨he.general,hx⟩
  have h₀ := ho.fits.count ho.1
  have h₁ := n_lower hP (by omega)
  refine ⟨h₁,h₀,rail_limit hP he hn hv,?_,fun hp hm => even_order hn he hx hv hp hm ho.1 ho.fits⟩
  by_cases h : (lines P).card=N
  · exact .inl h
  by_cases hl : 2*P.card≤(lines P).card+3
  · exact .inr (.inl hl)
  have hf : ¬FitsOrder P (lines P).card :=
    fun hf => h (le_antisymm h₀ (ho.min (by omega) hf))
  have ha := (jamison_threshold_obstructions hn (m:=(lines P).card) (j:=2) (by omega)).mp
    ⟨P,i,rfl,he,hx,rfl,by
      unfold vacancies at hv
      obtain ⟨a,x,y,he,-⟩ := exists_at (P:=P) (i:=i+1) (by omega)
      rw [←slope_count hP];exact he.bound,hv,hf⟩
  rcases ha with ⟨-,-,h|⟨hm,he⟩⟩|⟨h,-⟩
  · omega
  · exact .inr (.inr ⟨hm.symm,he⟩)
  omega

theorem build_basic (hn : 5≤n) (h : basic n m N) (hv : Even n ∨ Odd N) :
    Realized n m 2 N := by
  obtain ⟨hm,hN,hu,hw,hp⟩ := h
  by_cases hl : 2*n≤m+2
  · rcases Nat.even_or_odd m with he|he
    · apply matched hn hl hu he hN
      rcases hv with ht|ht
      · have h' := hp ht he
        rw [Nat.even_iff] at ht h';omega
      rw [Nat.odd_iff] at ht
      by_contra ha
      have h' := hp (Nat.even_iff.mpr (by omega)) he
      rw [Nat.even_iff] at h';omega
    exact (jamison_two_holes_odd hn (by omega) he).mpr ⟨hN,hu⟩
  apply (jamison_neighbors_first hn (by omega)).mpr
  refine ⟨hm,⟨1,rfl⟩,le_rfl,?_⟩
  rcases hN.eq_or_lt with h|h
  · exact .inl ⟨h.symm,by omega⟩
  right
  rcases hw with h'|h'|⟨h',he⟩
  · omega
  · exact ⟨rfl,by omega,.inl (by omega)⟩
  have hc := hp he (Nat.even_iff.mpr (by omega))
  have hc' := Nat.even_iff.mp hc
  exact ⟨rfl,by omega,.inr ⟨by omega,he,hc⟩⟩

end Turn.DoubleArc

end Directions
