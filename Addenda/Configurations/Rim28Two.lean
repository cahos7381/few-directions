module

public import Addenda.Configurations.Rim28Side

/-!
# Only one pair of reciprocal abscissas can meet both tests
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical ComplexConjugate

namespace Directions.Rim28

open Biquad Biquad.Dyadic Biquad.Dyadic.Quad Directions.Torsion

variable {h : ℕ} {S T : Finset (ℂ × ℂ)} {Q : Quad}
  {a b c d e f D t y z : ℂ}


namespace Side

theorem two (s : Side Q S h t) (hi : Q.Integral)
    (hl : ∀ z ∈ O, (Q.quarticTest a b c 1 t).eval z ∈ O)
    (hr : ∀ z ∈ O, (Q.quarticTest a b c 1 (-t)).eval z ∈ O) : S.card ≤ 4 := by
  have hs (p) (hp : p ∈ S) : Sign (p.1^h) := .inl (s.first p hp)
  have g := Q.slice s.odd s.sign hs s.second s.holds
  let f (p : ℂ × ℂ) := Q.poly.eval p.2*p.2⁻¹
  have hu (p) (hp : p ∈ S) : f p ∈ O ∧ P p.1*f p=1 ∧ (b-(f p)^2)/2 ∈ O := by
    obtain ⟨hy,hy',hn⟩ := g.ym hp
    refine ⟨O.mul_mem (hi _ hy) hy',?_,?_⟩
    · rw [show f p = Q.poly.eval p.2*p.2⁻¹ by rfl,← mul_assoc,
        show P p.1*Q.poly.eval p.2=p.2 from s.holds p hp,mul_inv_cancel₀ hn]
    convert O.mul_mem (O.add_mem (hl p.2 hy) (hr p.2 hy)) (O.pow_mem hy' 2) using 1
    rw [quarticTest_eval,quarticTest_eval]
    unfold f
    field_simp
    ring
  rcases S.eq_empty_or_nonempty with h|⟨q,hq⟩
  · simp [h]
  have hall (p) (hp : p ∈ S) : p.1=q.1 ∨ p.1=q.1⁻¹ := by
    by_contra! hne
    have hnx := s.xn p hp
    have hny := s.xn q hq
    have hne' : P p.1 ≠ P q.1 := by
      intro he
      apply mul_ne_zero (sub_ne_zero.mpr hne.1) (show p.1*q.1-1 ≠ 0 from
        sub_ne_zero.mpr (fun h => hne.2 (eq_inv_of_mul_eq_one_left h)))
      rw [show (p.1-q.1)*(p.1*q.1-1) = p.1*q.1*(P p.1-P q.1) by
        unfold P;field_simp;ring,he,sub_self,mul_zero]
    obtain ⟨hp₁,hp₂,hp₃⟩ := hu p hp
    obtain ⟨hq₁,hq₂,hq₃⟩ := hu q hq
    apply no_half_diff hp₂ hq₂ (P_integral s.odd (hs p hp)) (P_integral s.odd (hs q hq))
      hp₁ hq₁ (inv_diff s.odd (.inl rfl) (s.first p hp) (s.first q hq) hne.1 hne.2) hne'
    convert O.sub_mem hq₃ hp₃ using 1
    ring
  have hv₁ : (S.filter (fun p => p.1=q.1)).card ≤ 2 :=
    g.vertical _ (filter_subset ..) q.1 (fun _ hp => (mem_filter.mp hp).2)
  have hv₂ : (S.filter (fun p => ¬p.1=q.1)).card ≤ 2 :=
    g.vertical _ (filter_subset ..) q.1⁻¹ (fun p hp =>
      (hall p (mem_filter.mp hp).1).resolve_left (mem_filter.mp hp).2)
  rw [← card_filter_add_card_filter_not (s:=S) (fun p => p.1=q.1)]
  omega

end Side

end Directions.Rim28
