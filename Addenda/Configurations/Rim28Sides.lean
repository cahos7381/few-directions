module

public import Addenda.Configurations.Rim28Change

/-!
# Bounds for the two same-polygon parts together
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

theorem at_node (s : Side Q S h t) (hl : Q.QuarticLaw h S a b c)
    (hi : Q.Integral) {y : ℂ} (hy : y ∈ S.image Prod.snd) :
    (Q.quarticTest a b c 1 t).eval y ∈ O := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  have hh : Sign (p.2^h) := by rw [s.second p hp]; exact s.sign
  have he := Q.test_mem s.odd hi (.inl (s.first p hp)) hh (s.holds p hp) (hl p hp).1
  rwa [s.first p hp,s.second p hp] at he

theorem global_test (s : Side Q S h t) (hl : Q.QuarticLaw h S a b c)
    (hc : 4 < S.card) (hh : 8 < S.card ∨ Q.e/2 ∈ O) :
    ∀ z ∈ O, (Q.quarticTest a b c 1 t).eval z ∈ O := by
  intro z hz
  have hi := s.integral hc
  rcases hh with hn|he
  · have hs := s.span
    have hd := Q.quarticTest_degree a b c 1 t
    exact nodes s.odd s.sign s.second (by omega)
      (fun _ hp => s.at_node hl hi (mem_image_of_mem _ hp)) hz
  exact Q.even_all s.odd s.sign (.inl rfl) hi he s.first s.second hl hc hz

theorem other_small (s : Side Q S h t) (u : Side Q T h (-t))
    (hl : Q.QuarticLaw h S a b c) (hr : Q.QuarticLaw h T a b c)
    (hc : 4 < S.card) (hh : 8 < S.card ∨ Q.e/2 ∈ O) : T.card ≤ 2 := by
  by_contra! ht
  have hT : 1 < (T.image Prod.snd).card := by have := u.span; omega
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hT
  have hi := s.integral hc
  have hg := s.global_test hl hc hh
  apply hc.not_ge
  apply s.two hi hg
  apply change_test s.odd u.sign _ _ hne hg (u.at_node hr hi hx) (u.at_node hr hi hy)
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact u.second p hp
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  exact u.second p hp

theorem balance (s : Side Q S h 1) (u : Side Q T h (-1))
    (hl : Q.QuarticLaw h S a b c) (hr : Q.QuarticLaw h T a b c) :
    S.card + T.card ≤ 16 ∧ (12 < S.card + T.card → Q.Integral ∧ Q.e/2 ∉ O) := by
  have h₁ := s.ten
  have h₂ := u.ten
  have hs : Side Q S h (-(-1)) := by rwa [neg_neg]
  by_cases h : 12 < S.card + T.card
  · have ha : S.card ≤ 8 := by
      by_contra! hg
      have := s.other_small u hl hr (by omega) (.inl hg)
      omega
    have hb : T.card ≤ 8 := by
      by_contra! hg
      have := u.other_small hs hr hl (by omega) (.inl hg)
      omega
    refine ⟨by omega, fun _ => ⟨s.integral (by omega),?_⟩⟩
    intro he
    have := s.other_small u hl hr (by omega) (.inr he)
    omega
  exact ⟨by omega,fun he => False.elim (h he)⟩

end Side

end Directions.Rim28
