module

public import Addenda.Counting.Corona28RunnerCases

/-!
# Sharp global exponent and its first exceptional families
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {U V X Y C D T S A B : Finset ℂ} {h q k r : ℕ} {a b c d g z x y : ℂ}


theorem four_cases (f : Solution A T) (hr : RigidChoice T) (hn : ¬Punctured T A.card) :
    FourCases A T := by
  suffices hall : ∀ k:ℕ, ∀ {X S : Finset ℂ}, X.card=k →
      Solution X S → RigidChoice S → ¬Punctured S X.card → FourCases X S from
    hall A.card rfl f hr hn
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro X S hX g hu hp
    have low (hc : (catalogue S).card=2) : FourCases X S := by
      right;right;right
      rw [hc]
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
        (show 1≤X.card/5+1 by omega)
    by_cases hk : 2≤X.card
    · rcases Critical.canonical g hu hk hp with hl|⟨h,hh,b,s,ha,hs⟩
      · exact low (hl.pair g hu hk)
      have hl : ¬Punctured (slice h S (b*b)) (slice h X b).card →
          (catalogue (slice h S (b*b))).card≤2^((slice h X b).card/3+1) :=
        fun hn => (ih _ (s.smaller.trans_eq hX) rfl s.inner s.rigid hn).bound
      by_cases he : proj h S=layer (proj h S).card (b^2)
      · exact .inr (four_full s g hu hh ha hp he hl)
      rcases four_nonfull s g hu hh ha (hs.resolve_left he) he hl with h|h
      · exact .inl h
      exact .inr (.inr (.inr h))
    exact low (Critical.single g hu (by have := g.width;omega))

/-- The sharp uniform bound for the entire non-punctured family. -/
theorem third_bound (ht : UnitSet T) (hr : RigidChoice T) (hw : 2*k=T.card+1)
    (hn : ¬Punctured T k) : (catalogue T).card≤2^(k/3+1) := by
  rcases (catalogue T).eq_empty_or_nonempty with h|⟨A,hA⟩
  · rw [h,card_empty];exact Nat.zero_le _
  have f := (in_catalogue ht (by exact ⟨k-1,by omega⟩)).mp hA
  have he : A.card=k := by have := f.width;omega
  have hh := (four_cases f hr (by rwa [he])).bound
  rwa [he] at hh

theorem residue_two (ht : UnitSet T) (hr : RigidChoice T) (hw : 2*k=T.card+1)
    (hn : ¬Punctured T k) (hm : k%3=2) :
    FringeForm T k 4 ∨ (catalogue T).card≤2^(k/5+1) := by
  rcases (catalogue T).eq_empty_or_nonempty with h|⟨A,hA⟩
  · right;rw [h,card_empty];exact Nat.zero_le _
  have f := (in_catalogue ht (by exact ⟨k-1,by omega⟩)).mp hA
  have he : A.card=k := by have := f.width;omega
  rcases four_cases f hr (by rwa [he]) with ⟨e,b,_,hc,-⟩|⟨r,_,hc,-⟩|h|h
  · omega
  · omega
  · exact .inl (he ▸ h)
  exact .inr (he ▸ h)

theorem fifth_bound (ht : UnitSet T) (hr : RigidChoice T) (hw : 2*k=T.card+1)
    (hn : ¬Punctured T k) (hm : k%3=2) (hv : k%4≠1) :
    (catalogue T).card≤2^(k/5+1) := by
  rcases residue_two ht hr hw hn hm with ⟨r,_,he,-⟩|h
  · omega
  exact h

theorem quarter_bound (ht : UnitSet T) (hr : RigidChoice T) (hw : 2*k=T.card+1)
    (hn : ¬Punctured T k) (hm : k%3=2) :
    (catalogue T).card≤2^(k/4+1) := by
  rcases residue_two ht hr hw hn hm with h|h
  · exact (h.value (by decide)).le
  exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem quarter_five (f : Solution A T) (hr : RigidChoice T) (hn : ¬Punctured T A.card)
    (hk : A.card=5) (hc : 2<(catalogue T).card) : FringeForm T A.card 4 := by
  rcases Critical.canonical f hr (by omega) hn with hl|⟨h,hh,b,s,ha,hs⟩
  · have := hl.pair f hr (by omega);omega
  have he := card_pos.mpr (in_fibre s.alone.1)
  have hv := s.low.many
  have hi := Nat.mul_le_mul_right h (show 1≤(proj h A).card-1 by omega)
  rw [one_mul] at hi
  have hw := s.size
  have hg := s.small
  have he' : (slice h A b).card=1 := by omega
  by_cases hf : proj h T=layer (proj h T).card (b^2)
  · have hj := full_gap s f hr hn hf
    have hh' : h=4 := by
      by_contra h₀
      have hm : 2≤(proj h A).card-1 := by
        by_contra! hx
        rw [show (proj h A).card-1=1 by omega,one_mul] at hw
        omega
      have := Nat.mul_le_mul_right h hm
      omega
    exact hh' ▸ fringe_form s f hf he'
  have hm := catalogue_nonfull s f hr hh ha (hs.resolve_left hf) hf
  rw [Critical.single s.inner s.rigid he'] at hm
  omega

theorem quarter_iff (ht : UnitSet T) (hr : RigidChoice T) (hw : 2*k=T.card+1)
    (hn : ¬Punctured T k) (hm : k%3=2) (hv : k%4=1) :
    (catalogue T).card=2^(k/4+1) ↔ FringeForm T k 4 := by
  refine ⟨fun hc => ?_,fun w => w.value (by decide)⟩
  by_cases hk : k=5
  · have hh : 2<(catalogue T).card := by rw [hc,hk];decide
    obtain ⟨A,hA⟩ := card_pos.mp (show 0<(catalogue T).card by omega)
    have f := (in_catalogue ht (by exact ⟨k-1,by omega⟩)).mp hA
    have he : A.card=k := by have := f.width;omega
    exact he ▸ quarter_five f hr (by rwa [he]) (he.trans hk) hh
  rcases residue_two ht hr hw hn hm with h|h
  · exact h
  rw [hc] at h
  exact ((Nat.pow_lt_pow_right (by decide : 1<2) (by omega : k/5+1<k/4+1)).not_ge h).elim

/-- The one-quarter exponent is attained by exactly one rotation class
when k is simultaneously 2 modulo 3 and 1 modulo 4. -/
theorem quarter_best (ht : UnitSet T) (hr : RigidChoice T) (hw : 2*k=T.card+1)
    (hn : ¬Punctured T k) (hm : k%3=2) (hv : k%4=1) :
    (catalogue T).card≤2^(k/4+1) ∧ ((catalogue T).card=2^(k/4+1) ↔
      ∃ a:ℂ, ‖a‖=1 ∧ T=shift a (fringe 4 (k/4))) := by
  refine ⟨quarter_bound ht hr hw hn hm,?_⟩
  rw [quarter_iff ht hr hw hn hm hv]
  constructor
  · rintro ⟨r,-,he,h⟩
    rwa [show k/4=r by omega]
  exact fun h => ⟨k/4,by omega,by omega,h⟩

end Directions.Corona
