module

public import Addenda.Counting.Corona28ReflectionAsymmetric

/-!
# The fifth exponent outside the three-layer asymmetric family
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {P Q U V X Y C D T S A B : Finset ℂ} {h q k r n m e : ℕ} {a b c d g v z x y : ℂ}


theorem inner_under_fifth (f : Solution X T) (hr : RigidChoice T)
    (hs : ¬Punctured T X.card) (hk : 5≤k) (hh : 3*X.card≤k) :
    (catalogue T).card≤2^(k/5) := by
  have ht : UnitSet T := by rw [←f.labels];exact f.unit.prod f.unit
  by_cases hw : X.card=3
  · rw [hw] at hs
    have hc := (three_best ht hr (by have := f.width;omega) hs).1
    exact hc.trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤k/5))
  exact (third_bound ht hr f.width hs).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem asymmetric_cut (f : Solution A T) (hr : RigidChoice T) (ha : ¬Reflected T)
    (hk : 5≤A.card) :
    ThirdForm A T ∨ (catalogue T).card≤2^(A.card/5) := by
  have hs : ¬Punctured T A.card := fun s => ha (reflected_puncture (by omega) s)
  have ht : UnitSet T := by rw [←f.labels];exact f.unit.prod f.unit
  rcases Critical.canonical f hr (by omega) hs with hl|⟨h,hh,b,s,hu,hd⟩
  · exact (ha (reflected_support f (long_reflected hl))).elim
  have he := card_pos.mpr (in_fibre s.alone.1)
  have hm := s.low.many
  have hp : 0<(proj h A).card-1 := by omega
  have hq := s.size
  have hv := s.small
  have hj := Nat.mul_le_mul_right h (show 1≤(proj h A).card-1 from hp)
  rw [one_mul] at hj
  by_cases hf : proj h T=layer (proj h T).card (b^2)
  · right
    have hz := s.outer.labels.subset (mul_mem_mul s.alone.1 s.alone.1)
    have hi : ¬Reflected (slice h T (b*b)) := fun h' => ha
      (lift_inner_reflection s.low.pos ht hz (s.assembled_target f)
        (by rwa [←pow_two]) h')
    have hw := asymmetric_three s.inner hi
    rw [catalogue_full s f hr hh hu hf]
    apply le_trans (Nat.mul_le_mul_right _ (asymmetric_third s.inner s.rigid hi))
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (fifth_outer (full_gap s f hr hs hf) hp (by omega) hq)
  have hc := catalogue_nonfull s f hr hh hu (hd.resolve_left hf) hf
  by_cases h₁ : (slice h A b).card=1
  · right
    rw [hc,Critical.single s.inner s.rigid h₁]
    exact Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤A.card/5)
  by_cases h₂ : Punctured (slice h T (b*b)) (slice h A b).card
  · have hv := Critical.punctured_order h₂ (by omega) s.low.pos (slice_orbit h T (b*b))
    rw [h₂.card he] at hc
    rcases three_or_five hv s.low.pos hp hq with ⟨hh',hr',hk⟩|hw
    · left
      refine ⟨(slice h A b).card,b,by omega,hk,?_⟩
      have hd' : (proj h A).card=2 := by omega
      exact (by generalize heq : (slice h A b).card = e at hh' h₂ hc ⊢
                rw [←hh']; exact ⟨s,hd',by assumption,hf,h₂,hc⟩)
    right
    rw [hc]
    exact (words_cap he).trans (Nat.pow_le_pow_right (by decide) (by omega))
  right
  rw [hc]
  exact inner_under_fifth s.inner s.rigid h₂ hk (by omega)

/-- No reflection means either a true two-layer root, whose support has three
layers, or at most one binary choice per five points of a critical root. -/
theorem asymmetric_fifth (ht : UnitSet T) (hr : RigidChoice T) (hw : 2*k=T.card+1)
    (hk : 5≤k) (ha : ¬Reflected T) :
    (k%3=0 ∧ TripleForm T (k/3)) ∨ (catalogue T).card≤2^(k/5) := by
  rcases (catalogue T).eq_empty_or_nonempty with h|⟨A,hA⟩
  · right;rw [h,card_empty];exact Nat.zero_le _
  have f := (in_catalogue ht (by exact ⟨k-1,by omega⟩)).mp hA
  have he : A.card=k := by have := f.width;omega
  rcases asymmetric_cut f hr ha (by omega) with w|h
  · have hd : k%3=0 := by obtain ⟨e,_,_,hc,-⟩ := w;omega
    exact .inl ⟨hd,w.triple_form f (by omega)⟩
  exact .inr (he ▸ h)

end Directions.Corona
