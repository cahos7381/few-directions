module

public import Directions.Margin.Mantle27TorusInverse

/-!
# Opposite second signs cannot both contain a large negative first side
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic.Quad
variable (Q : Quad) {m : ℕ} {a b c : ℂ} {S : Finset (ℂ × ℂ)}

theorem no_two_tests (hm : Odd m) (hi : Q.Integral)
    (hx : ∀ p ∈ S, p.1^m = -1) (hy : ∀ p ∈ S, p.2^m = 1)
    (he : ∀ p ∈ S, Q.Holds p.1 p.2)
    (h₁ : ∀ z ∈ O, (Q.quarticTest a b c (-1) 1).eval z ∈ O)
    (h₂ : ∀ z ∈ O, (Q.quarticTest a b c (-1) (-1)).eval z ∈ O) :
    S.card ≤ 4 := by
  have hsg (p) (hp : p ∈ S) : Sign (p.1^m) := .inr (hx p hp)
  have h := Q.slice hm (.inl rfl) hsg hy he
  let f (p : ℂ × ℂ) := Q.poly.eval p.2*p.2⁻¹
  have hu (p) (hp : p ∈ S) : f p ∈ O ∧ P p.1*f p=1 ∧ (b+(f p)^2)/2 ∈ O := by
    obtain ⟨hy',hy'',hn⟩ := h.ym hp
    refine ⟨O.mul_mem (hi _ hy') hy'',?_,?_⟩
    · rw [show f p = Q.poly.eval p.2*p.2⁻¹ by rfl,← mul_assoc,
        show P p.1*Q.poly.eval p.2=p.2 from he p hp,mul_inv_cancel₀ hn]
    convert O.mul_mem (O.add_mem (h₁ p.2 hy') (h₂ p.2 hy')) (O.pow_mem hy'' 2) using 1
    rw [quarticTest_eval,quarticTest_eval]
    unfold f
    field_simp
    ring
  rcases S.eq_empty_or_nonempty with ht|⟨q,hq⟩
  · simp [ht]
  have hall (p) (hp : p ∈ S) : p.1=q.1 ∨ p.1=q.1⁻¹ := by
    by_contra! hne
    have hnx := (signed_mem hm.pos rfl (hsg p hp)).2.2
    have hny := (signed_mem hm.pos rfl (hsg q hq)).2.2
    have hne' : P p.1 ≠ P q.1 := by
      intro he'
      apply mul_ne_zero (sub_ne_zero.mpr hne.1) (show p.1*q.1-1 ≠ 0 from
        sub_ne_zero.mpr (fun h => hne.2 (eq_inv_of_mul_eq_one_left h)))
      rw [show (p.1-q.1)*(p.1*q.1-1) = p.1*q.1*(P p.1-P q.1) by
        unfold P;field_simp;ring,he',sub_self,mul_zero]
    obtain ⟨hp₁,hp₂,hp₃⟩ := hu p hp
    obtain ⟨hq₁,hq₂,hq₃⟩ := hu q hq
    apply no_half_diff hp₂ hq₂ (P_integral hm (hsg p hp)) (P_integral hm (hsg q hq))
      hp₁ hq₁ (inv_diff hm (.inr rfl) (hx p hp) (hx q hq) hne.1 hne.2) hne'
    convert O.sub_mem hp₃ hq₃ using 1
    ring
  have hv₁ : (S.filter (fun p => p.1=q.1)).card ≤ 2 :=
    h.vertical _ (filter_subset ..) q.1 (fun _ hp => (mem_filter.mp hp).2)
  have hv₂ : (S.filter (fun p => ¬p.1=q.1)).card ≤ 2 :=
    h.vertical _ (filter_subset ..) q.1⁻¹ (fun p hp =>
      (hall p (mem_filter.mp hp).1).resolve_left (mem_filter.mp hp).2)
  rw [← card_filter_add_card_filter_not (s:=S) (fun p => p.1=q.1)]
  omega

end Dyadic.Quad

end Directions.Biquad
