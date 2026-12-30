module

public import Addenda.Configurations.Rim28Sides

/-!
# Consequences of simultaneous sign changes
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical ComplexConjugate

namespace Directions.Rim28

open Biquad Biquad.Dyadic Biquad.Dyadic.Quad Directions.Torsion

variable {h : ℕ} {S T : Finset (ℂ × ℂ)} {Q : Quad}
  {a b c d e f D t y z : ℂ}


theorem same_layers (ho : Odd h) (hx : ∀ p ∈ S, p.1^h = 1)
    (hy : ∀ p ∈ S, Sign (p.2^h)) (he : ∀ p ∈ S, Q.Holds p.1 p.2) :
    S.card ≤ 16 ∧ (12 < S.card → Q.Integral ∧ Q.e/2 ∉ O) := by
  let R (p : ℂ × ℂ) := p.2^h = 1
  let A := S.filter R
  let B := S.filter fun p => ¬R p
  obtain ⟨a,b,c,hg⟩ := Q.quartic ho (fun p hp => .inl (hx p hp)) hy he
  have ha : Side Q A h 1 := ⟨ho,.inl rfl,fun p hp => hx p (mem_filter.mp hp).1,
    fun _ hp => (mem_filter.mp hp).2,fun p hp => he p (mem_filter.mp hp).1⟩
  have hb : Side Q B h (-1) := ⟨ho,.inr rfl,fun p hp => hx p (mem_filter.mp hp).1,
    fun p hp => (hy p (mem_filter.mp hp).1).resolve_left (mem_filter.mp hp).2,
    fun p hp => he p (mem_filter.mp hp).1⟩
  have hh : A.card+B.card=S.card := card_filter_add_card_filter_not R
  rw [←hh]
  exact ha.balance hb (fun p hp => hg p (mem_filter.mp hp).1)
    (fun p hp => hg p (mem_filter.mp hp).1)

theorem signs (ho : Odd h) (hz : z^2 = -1)
    (hs : ∀ p ∈ S, p.1^h = 1 ∧ Sign (p.2^h))
    (ht : ∀ p ∈ T, (p.1^h)^2 = -1 ∧ p.2^h = z)
    (he : ∀ p ∈ S, Q.Holds p.1 p.2) (hf : ∀ p ∈ T, Q.Holds p.1 p.2) :
    S.card+T.card ≤ 16 := by
  have hh := ho.pos
  have hm : (-1:ℂ) ≠ 0 := by norm_num
  obtain ⟨A,hr,hp,_,_,_,heq⟩ := rectangle_data hm hm Q.hd Q.hf hm
    (show (2:ℂ) ≠ 0 ∨ Q.e ≠ 0 from .inl (by norm_num))
  have hp₁ (p) (hh : p ∈ S) : p.1^(2*h) = 1 ∧ p.2^(2*h) = 1 := by
    rw [mul_comm 2 h,pow_mul,pow_mul,(hs p hh).1,one_pow,Frame.sq_sign (hs p hh).2]
    exact ⟨rfl,rfl⟩
  have hp₂ (p) (hh : p ∈ T) : p.1^(2*h) = -1 ∧ p.2^(2*h) = -1 := by
    rw [mul_comm 2 h,pow_mul,pow_mul,(ht p hh).1,(ht p hh).2,hz]
    exact ⟨rfl,rfl⟩
  have tx (p) (hp : p ∈ T) := (signed_mem (by omega : 0 < 2*h) (hp₂ p hp).1 (.inr rfl)).2.2
  have ty (p) (hp : p ∈ T) := signed_mem (by omega : 0 < 2*h) (hp₂ p hp).2 (.inr rfl)
  have he₁ (p) (hp : p ∈ S) := (heq _ _).mpr
    ((Q.rect (Ten28.root_ne ho (hs p hp).1)).mp (he p hp))
  have he₂ (p) (hp : p ∈ T) := (heq _ _).mpr ((Q.rect (tx p hp)).mp (hf p hp))
  obtain ⟨hd,hg⟩ := Frame.signed_cross hr hp hh he₁ he₂ hp₁ hp₂
  obtain ⟨ha,hb⟩ := same_layers ho (fun p hp => (hs p hp).1) (fun p hp => (hs p hp).2) he
  by_cases hbig : 8 < S.card
  swap
  · omega
  have hn : z ≠ 0 := by intro he; norm_num [he] at hz
  have hny (p) (hp' : p ∈ T) (q) (hq : q ∈ T) : p.2 ≠ -q.2 := by
    intro he'
    have he'' := (ht p hp').2
    rw [he',ho.neg_pow,(ht q hq).2] at he''
    exact hn (neg_eq_self.mp he'')
  have hu := Frame.opposite_bound hr hp he₂ (hg hbig)
    (fun p hp => (ty p hp).2.2) hny
  by_cases hk : 12 < S.card
  swap
  · omega
  rcases T.eq_empty_or_nonempty with h|⟨p,hh⟩
  · simpa [h] using ha
  obtain ⟨hi,hc⟩ := hb hk
  apply False.elim
  apply hc
  obtain ⟨h₁,h₂,h₃⟩ := ty p hh
  exact Q.both_even hi h₃ h₁ h₂ (hf p hh)
    ((Q.rect (neg_ne_zero.mpr (tx p hh))).mpr ((heq _ _).mp (hg hbig p hh)))

end Directions.Rim28
