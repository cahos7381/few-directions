module

public import Directions.Margin.Mantle27TorusQuartic

/-!
# An even linear coefficient shortens the quartic test to three nodes
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Dyadic.Quad

variable (Q : Quad) {m : ℕ} {s t x y a b c : ℂ} {S : Finset (ℂ × ℂ)}

def evenTest (a b c s t : ℂ) : ℂ[X] :=
  C (4:ℂ)⁻¹ * (C (t*a)*X^2+C b*X+C (t*c)-
    C s*((C Q.d*X+C Q.f)^2+C (Q.e^2)*X))

theorem even_degree (a b c s t : ℂ) :
    (Q.evenTest a b c s t).natDegree ≤ 2 := by
  unfold evenTest
  compute_degree

theorem even_iff (hi : Q.Integral) (hh : Q.e/2 ∈ O)
    (hs : Sign s) (hy : y ∈ O) :
    (Q.evenTest a b c s t).eval (y^2) ∈ O ↔ (Q.quarticTest a b c s t).eval y ∈ O := by
  have hs' : s ∈ O := by rcases hs with rfl|rfl <;> simp
  have hc : Q.e ∈ O := by
    convert O.add_mem hh hh using 1
    ring
  have hv := O.mul_mem (O.mul_mem (O.mul_mem hs' hh) hy)
    (O.sub_mem (hi y hy) (O.mul_mem hc hy))
  have he : (Q.evenTest a b c s t).eval (y^2) =
      (Q.quarticTest a b c s t).eval y + s*(Q.e/2)*y*(Q.poly.eval y-Q.e*y) := by
    simp only [evenTest,eval_mul,eval_C,eval_add,eval_sub,eval_pow,eval_X,quarticTest_eval,
      poly_eval]
    ring
  rw [he]
  exact ⟨fun h => by simpa using O.sub_mem h hv,fun h => O.add_mem h hv⟩

theorem even_nodes (hm : Odd m) (ht : Sign t)
    (hy : ∀ p ∈ S, p.2^m = t)
    {L : ℂ[X]} (hL : L.natDegree < (S.image Prod.snd).card)
    (he : ∀ p ∈ S, L.eval (p.2^2) ∈ O) {z : ℂ} (hz : z ∈ O) :
    L.eval z ∈ O := by
  have hc (x) (hx : x ∈ S.image Prod.snd) : x^m = t := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact hy p hp
  let f (x : ℂ) := x^2
  have hi : Set.InjOn f (S.image Prod.snd : Finset ℂ) := by
    intro x hx y hy he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
    · exact h
    have hu := hc x hx
    rw [h,hm.neg_pow,hc y hy] at hu
    exact False.elim (ht.ne (neg_eq_self.mp hu))
  let T := (S.image Prod.snd).image f
  have hT (x) (hx : x ∈ T) : x^m=1 := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [show f y = y^2 from rfl,pow_right_comm,hc y hy,Frame.sq_sign ht]
  apply interpolation (S:=T) _ _ _ (by unfold T; rwa [card_image_of_injOn hi]) hz
  · exact fun x hx => root_mem hm.pos (hT x hx)
  · exact fun x hx y hy => separated hm (.inl rfl) (hT x hx) (hT y hy)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  exact he p hp

theorem even_all (hm : Odd m) (ht : Sign t) (hs : Sign s)
    (hi : Q.Integral) (hh : Q.e/2 ∈ O)
    (hx : ∀ p ∈ S, p.1^m = s)
    (hy : ∀ p ∈ S, p.2^m = t)
    (he : Q.QuarticLaw m S a b c)
    (hc : 4 < S.card) {z : ℂ} (hz : z ∈ O) :
    (Q.quarticTest a b c s t).eval z ∈ O := by
  have hcount := Q.y_pair (fun p hp => (signed_mem hm.pos (hx p hp) hs).2.2)
    (fun p hp => (he p hp).2)
  apply (Q.even_iff hi hh hs hz).mp
  have hd := Q.even_degree a b c s t
  apply even_nodes hm ht hy (by omega) _ (O.pow_mem hz _)
  intro p hp
  have h := Q.test_mem hm hi (show Sign (p.1^m) by rw [hx p hp];exact hs)
    (show Sign (p.2^m) by rw [hy p hp];exact ht) (he p hp).2 (he p hp).1
  rw [hx p hp,hy p hp] at h
  exact (Q.even_iff hi hh hs (signed_mem hm.pos (hy p hp) ht).1).mpr h

end Dyadic.Quad

end Directions.Biquad
