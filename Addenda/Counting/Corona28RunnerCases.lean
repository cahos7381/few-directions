module

public import Addenda.Counting.Corona28RunnerDepth
public import Addenda.Counting.Critical28Recursion

/-!
# One step of the four-way classification
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {U V X Y C D T S A B : Finset ℂ} {h q k r : ℕ} {a b c d g z x y : ℂ}


variable {e : ℕ}

/-- The two-layer branch with an even ambient order exactly twice the
width of the exceptional fibre. -/
def ThirdForm (A T : Finset ℂ) :=
  ∃ (e : ℕ) (b : ℂ), 2≤e ∧ A.card=3*e ∧ Split A T (2*e) b ∧
    (proj (2*e) A).card=2 ∧ (slice (2*e) A b).card=e ∧
    proj (2*e) T≠layer (proj (2*e) T).card (b^2) ∧
    Punctured (slice (2*e) T (b*b)) e ∧ (catalogue T).card=(primitiveWords e).card

def FourCases (A T : Finset ℂ) :=
  ThirdForm A T ∨ FringeForm T A.card 3 ∨ FringeForm T A.card 4 ∨
    (catalogue T).card≤2^(A.card/5+1)

theorem FourCases.bound (w : FourCases A T) : (catalogue T).card≤2^(A.card/3+1) := by
  rcases w with ⟨e,b,he,hA,-,-,-,-,-,hc⟩|w|w|w
  · rw [hc]
    exact (words_cap (by omega : 0<e)).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · exact (w.value (by decide)).le
  · rw [w.value (by decide)]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact w.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem three_or_five (hd : 2*e∣h) (hh : 0<h) (hr : 0<r)
    (hk : k=r*h+e) : (h=2*e ∧ r=1 ∧ k=3*e) ∨ 5*e≤k := by
  by_cases ht : 2*e=h
  · by_cases hu : r=1
    · left;rw [hu,one_mul,←ht] at hk;omega
    have hv := Nat.mul_le_mul_right h (show 2≤r by omega)
    omega
  have hm := proper_factor hd hh ht
  have hv := Nat.mul_le_mul_right h (show 1≤r by omega)
  omega

theorem fifth_local (hh : 4*e≤h) (hr : 0<r) (he : 2≤e) (hk : k=r*h+e) :
    e+r≤k/5+1 := by
  have hp : 5*(e+r)≤k+5 := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hr
    have hm := Nat.mul_le_mul_left r hh
    rw [hu] at hm
    nlinarith [Nat.mul_le_mul_left u he]
  omega

theorem fifth_outer (hh : 2*e<h) (hr : 0<r) (he : 2≤e) (hk : k=r*h+e) :
    e/3+r≤k/5 := by
  have hp : 5*r+h≤r*h+5 := by
    have hm := Nat.mul_le_mul_left (r-1) (show 5≤h by omega)
    rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul] at hm
    have hv : h≤r*h := by simpa using Nat.mul_le_mul_right h hr
    omega
  by_cases ht : e=2
  · omega
  omega

theorem fifth_inner (s : Split A T h b) :
    (slice h A b).card/3≤A.card/5 := by
  have ht := s.low.many
  have hh := s.small
  have hk := s.size
  have hv := Nat.mul_le_mul_right h (show 1≤(proj h A).card-1 by omega)
  rw [one_mul] at hv
  omega

theorem four_nonfull (s : Split A T h b) (f : Solution A T) (hr : RigidChoice T)
    (hh : 2≤h) (hl : ∀ B, Solution B T → Low B h) (hd : Reduced (proj h A))
    (hn : proj h T≠layer (proj h T).card (b^2))
    (ih : ¬Punctured (slice h T (b*b)) (slice h A b).card →
      (catalogue (slice h T (b*b))).card≤2^((slice h A b).card/3+1)) :
    ThirdForm A T ∨ (catalogue T).card≤2^(A.card/5+1) := by
  have hc := catalogue_nonfull s f hr hh hl hd hn
  have he := card_pos.mpr (in_fibre s.alone.1)
  have hm := s.low.many
  by_cases hs : (slice h A b).card=1
  · right
    rw [hc,Critical.single s.inner s.rigid hs]
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤A.card/5+1 by omega)
  by_cases hp : Punctured (slice h T (b*b)) (slice h A b).card
  · have ht : UnitSet T := by rw [←f.labels];exact f.unit.prod f.unit
    have hv := puncture_divides hp (by omega) (slice_orbit h T (b*b)) (slice_unit ht _ _) s.inner.width
    rw [hp.card he] at hc
    rcases three_or_five hv s.low.pos (by omega : 0<(proj h A).card-1) s.size with
      ⟨hh',hr',hk⟩|hw
    · left
      refine ⟨(slice h A b).card,b,by omega,hk,?_⟩
      have hd' : (proj h A).card=2 := by omega
      exact (by generalize heq : (slice h A b).card = e at hh' hp hc ⊢
                rw [←hh']; exact ⟨s,hd',by assumption,hn,hp,hc⟩)
    right
    rw [hc]
    exact (words_cap he).trans (Nat.pow_le_pow_right (by decide) (by omega))
  right
  rw [hc]
  exact (ih hp).trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (fifth_inner s) 1))

theorem four_full (s : Split A T h b) (f : Solution A T) (hr : RigidChoice T)
    (hh : 2≤h) (hl : ∀ B, Solution B T → Low B h) (hn : ¬Punctured T A.card)
    (hf : proj h T=layer (proj h T).card (b^2))
    (ih : ¬Punctured (slice h T (b*b)) (slice h A b).card →
      (catalogue (slice h T (b*b))).card≤2^((slice h A b).card/3+1)) :
    FringeForm T A.card 3 ∨ FringeForm T A.card 4 ∨ (catalogue T).card≤2^(A.card/5+1) := by
  have hc := catalogue_full s f hr hh hl hf
  have hj := full_gap s f hr hn hf
  have he := card_pos.mpr (in_fibre s.alone.1)
  have hm := s.low.many
  have hq : 0<(proj h A).card-1 := by omega
  by_cases hs : (slice h A b).card=1
  · have hp := fringe_form s f hf hs
    by_cases hh' : h=3
    · exact .inl (hh' ▸ hp)
    by_cases hh'' : h=4
    · exact .inr (.inl (hh'' ▸ hp))
    right;right
    rw [hp.value (by omega)]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by decide : 0<5)) 1)
  right;right
  by_cases hp : Punctured (slice h T (b*b)) (slice h A b).card
  · have ht : UnitSet T := by rw [←f.labels];exact f.unit.prod f.unit
    have hv := puncture_divides hp (by omega) (slice_orbit h T (b*b)) (slice_unit ht _ _) s.inner.width
    have hw := proper_factor hv s.low.pos hj.ne
    rw [hc,hp.card he]
    apply le_trans (Nat.mul_le_mul_right _ (words_cap he))
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (fifth_local (by omega) hq (by omega) s.size)
  rw [hc]
  apply le_trans (Nat.mul_le_mul_right _ (ih hp))
  rw [←pow_add]
  have := fifth_outer hj hq (by omega) s.size
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Directions.Corona
