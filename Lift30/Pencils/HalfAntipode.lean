/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfHooks

/-!
# The missing negative sector extends to an antipode of the graph
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

variable {d : ℕ} {F : Form} {R : ℂ → ℂ → Prop} {W : Finset ℂ}
    {w a b c s t u x y z : ℂ}

theorem Five.pulled (h : Five d F R) (hu : u≠0) (hw : W⊆roots 6) (hc : 4<W.card)
    (hr : ∀ w∈W, ∃ a∈roots d, Reads d F (w*a) ∧ Reads d F (u^2/(w*a))) :
    ¬(pull F u).Mixed := by
  intro hm
  choose! a ha hx hy using hr
  choose! X hX hX' using hx
  choose! Y hY hY' using hy
  have hi : Set.InjOn X ↑W := by
    intro i hi j hj he
    have eq := h.proper.unique (hX' i hi) (by rw [he];exact hX' j hj)
    have hx' := congrArg (fun z : ℂ => z^d) eq
    simp only [mul_pow,(mem_roots h.pos).mp (ha i hi),(mem_roots h.pos).mp (ha j hj),
      mul_one] at hx'
    exact Polar.injective_power (by decide) h.coprime.symm (hw hi) (hw hj) hx'
  have hg := pull_proper h.proper hu
  have he (i) (hi : i∈W) : (pull F u).Holds (X i) (Y i) :=
    pull_holds (hX' i hi) (hY' i hi) (mul_ne_zero (unit_ne (roots_unit (by decide) (hw hi)))
      (unit_ne (roots_unit h.pos (ha i hi))))
  have hj : Set.InjOn Y ↑W := by
    intro i hi' j hj' eq
    exact hi hi' hj' (hg.inject (he _ hi') (by rw [eq];exact he _ hj'))
  have hs : Sample W X Y d (pull F u) :=
    ⟨hi,hj,hX,hY,hg,hm,he⟩
  have ht := hs.odd (Nat.coprime_two_left.mp
    (Nat.Coprime.of_dvd_left (by decide : 2∣6) h.coprime))
  omega


theorem Five.plain (h : Five d F R) (k : Hooks d F w a b c s t) :
    ¬(pull F a).Mixed := by
  obtain ⟨hb,hc,he⟩ := h.matched k
  subst t s
  have hw := k.primitive
  have q := k.left
  have u := k.right
  have na := unit_ne (roots_unit h.pos k.ha)
  have nw := unit_ne (roots_unit (by decide) q.cubic)
  have nw' := pow_ne_zero 2 nw
  have nb := unit_ne (roots_unit h.pos q.first)
  have nc := unit_ne (roots_unit h.pos u.first)
  have hm : w*w^2=1 := by rw [←pow_succ',hw.pow_eq_one]
  have claim (i j : ℂ) (hj : Reads d F j) (hi : i≠0) (he : i*j=a^2) :
      Reads d F (a^2/i) := by rwa [←he,mul_div_cancel_left₀ _ hi]
  apply h.pulled na (erase_subset (-1) (roots 6))
  · rw [card_erase_of_mem (by rw [mem_roots (by decide)];norm_num),card_roots (by decide)]
    decide
  intro z hz
  obtain ⟨zn,z₀⟩ := mem_erase.mp hz
  rcases Polar.half_sign (by decide : 0<3) z₀ with h₂|h₂
  · rcases (triple_cycle hw).full _ ((mem_roots (by decide)).mpr h₂) with e|e|e
    · rw [e]
      refine ⟨a,k.ha,?_,?_⟩
      · rw [one_mul];exact k.one
      rw [one_mul,sq,mul_div_cancel_right₀ _ na];exact k.one
    · rw [e]
      exact ⟨b,q.first,q.plus,claim _ _ u.plus (mul_ne_zero nw nb)
        (by linear_combination b*c*hm - he)⟩
    rw [e]
    exact ⟨c,u.first,u.plus,claim _ _ q.plus (mul_ne_zero nw' nc)
      (by linear_combination b*c*hm - he)⟩
  have h₃ : -z∈roots 3 := by
    rw [mem_roots (by decide),show (-z)^3= -(z^3) by ring,h₂,neg_neg]
  rcases (triple_cycle hw).full _ h₃ with e|e|e
  · exact (zn (neg_eq_iff_eq_neg.mp e)).elim
  · rw [neg_eq_iff_eq_neg.mp e]
    refine ⟨c,q.second,?_,?_⟩
    · rw [neg_mul];exact q.minus
    rw [neg_mul]
    exact claim _ _ u.minus (neg_ne_zero.mpr (mul_ne_zero nw nc))
      (by linear_combination b*c*hm - he)
  rw [neg_eq_iff_eq_neg.mp e]
  refine ⟨b,u.second,?_,?_⟩
  · rw [neg_mul];exact u.minus
  rw [neg_mul]
  exact claim _ _ q.minus (neg_ne_zero.mpr (mul_ne_zero nw' nb))
    (by linear_combination b*c*hm - he)

theorem Five.axis (h : Five d F R) (k : Hooks d F w a b c s t)
    (hx : x≠0) (hx' : F.Holds x a) :
    (pull F a).b=0 ∧ (pull F a).c=0 := by
  let G := pull F a
  have ha := unit_ne (roots_unit h.pos k.ha)
  have hp := h.plain k
  have ht : G.b= -G.c := by simp only [G,pull,compose,swap];ring
  have he : G.Holds x x := pull_holds hx' (by rw [sq,mul_div_cancel_right₀ _ ha];exact hx') ha
  change G.b=0 ∧ G.c=0
  by_cases hb : G.b=0
  · exact ⟨hb,neg_eq_zero.mp (ht.symm.trans hb)⟩
  have hu : ¬(G.a≠0 ∨ G.d≠0) := fun he => hp ⟨he,Or.inl hb⟩
  push Not at hu
  unfold Form.Holds at he
  exact (mul_ne_zero hb hx (by linear_combination (1/2)*he - (1/2)*x^2*hu.1 + (1/2)*hu.2 + (1/2)*x*ht)).elim

theorem Five.opposite (h : Five d F R) (k : Hooks d F w a b c s t)
    (hx : x≠0) (hx' : F.Holds x a) : F.Holds (-x) (-a) := by
  have ha := (h.axis k hx hx').1
  have hn : F.a*a-F.c≠0 := by
    simpa only [swap,sub_eq_add_neg] using (swap_proper h.proper).den (swap_iff.mpr hx')
  apply mul_left_cancel₀ hn
  simp only [pull,compose,swap,Form.Holds] at ha hx' ⊢
  linear_combination (F.a*a+F.c)*hx' - 2*ha

theorem Five.pair_product (h : Five d F R) (k : Hooks d F w a b c s t)
    (hx : x≠0) (hx' : F.Holds x a) (hy : F.Holds y u) (hu : u≠0)
    (hz : F.Holds z (a^2/u)) : y*z=x^2 := by
  have ha := unit_ne (roots_unit h.pos k.ha)
  obtain ⟨hb,hc⟩ := h.axis k hx hx'
  have hd := (pull_proper h.proper ha).top.resolve_right (not_not.mpr hb)
  have he := pull_holds hx' (show F.Holds x (a^2/a) by
    rw [sq,mul_div_cancel_right₀ _ ha];exact hx') ha
  have hf := pull_holds hy hz hu
  apply mul_left_cancel₀ hd
  simp only [Form.Holds,hb,hc,zero_mul,add_zero,zero_add] at he hf
  linear_combination hf - he

end Residue
end HalfFan

end Directions.BandGap.Lift

