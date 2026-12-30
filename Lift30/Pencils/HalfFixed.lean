/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfPermutation

/-!
# Two fixed outputs forbid a reflected packet over odd-order inputs
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

variable {d : ℕ} {F : Form} {u : ℂ}

def Reflected (d : ℕ) (F : Form) (u : ℂ) : Prop :=
  ∀ w∈roots 6, ∃ a∈roots d, Reads d F (w*a) ∧ Reads d F (u^2/(w*a))

def pull (F : Form) (u : ℂ) := compose (swap F) (compose ⟨1,0,0,u^2⟩ F)

theorem pull_proper (hf : F.Proper) (hu : u≠0) : (pull F u).Proper :=
  compose_proper (compose_proper hf (by simp [Form.Proper,hu])) (swap_proper hf)

theorem pull_holds {x y z : ℂ} (hx : F.Holds x z) (hy : F.Holds y (u^2/z)) (hz : z≠0) :
    (pull F u).Holds x y :=
  compose_holds (compose_holds hx (show (Form.mk 1 0 0 (u^2)).Holds z (u^2/z)
    by simp [Form.Holds,mul_div_cancel₀ _ hz])) (swap_iff.mpr hy)

theorem pull_mixed (h : Strands d F) (hu : u≠0) (hp : Reads d F u) (hn : Reads d F (-u)) :
    (pull F u).Mixed := by
  let G := pull F u
  have hg : G.Proper := pull_proper h.proper hu
  obtain ⟨x,hx,hx'⟩ := hp
  obtain ⟨y,hy,hy'⟩ := hn
  have h₁ : G.Holds x x := pull_holds hx' (by rw [sq,mul_div_cancel_right₀ _ hu];exact hx') hu
  have h₂ : G.Holds y y := pull_holds hy' (by rw [div_neg,sq,mul_div_cancel_right₀ _ hu];exact hy')
    (neg_ne_zero.mpr hu)
  have ht : G.b= -G.c := by simp only [G,pull,compose,swap];ring
  simp only [Form.Holds] at h₁ h₂
  change G.Mixed
  constructor
  · by_contra! he
    have hb : G.b≠0 := hg.top.resolve_left (not_not.mpr he.1)
    exact (mul_ne_zero hb (unit_ne (roots_unit h.pos hx)))
      (by linear_combination (1/2)*h₁ - (1/2)*x^2*he.1 + (1/2)*he.2 + (1/2)*x*ht)
  by_contra! he
  have ha : G.a≠0 := hg.top.resolve_right (not_not.mpr he.1)
  have hs : x^2=y^2 := by
    apply mul_left_cancel₀ ha
    linear_combination h₁ - h₂ - (x-y)*he.1 + (x-y)*he.2
  have heq := Polar.injective_power h.pos (Nat.Coprime.of_dvd_left (by decide : 2∣6) h.coprime)
    hx hy hs
  subst y
  exact hu (neg_eq_self.mp (h.proper.unique hy' hx'))

theorem Strands.no_reflection (h : Strands d F) (hu : u≠0)
    (hp : Reads d F u) (hn : Reads d F (-u)) (hr : Reflected d F u) : False := by
  choose! a ha hx hy using hr
  choose! X hX hX' using hx
  choose! Y hY hY' using hy
  have hi : Set.InjOn X ↑(roots 6) := by
    intro i hi j hj he
    have eq := h.proper.unique (hX' i hi) (by rw [he];exact hX' j hj)
    have hx' := congrArg (fun z : ℂ => z^d) eq
    simp only [mul_pow,(mem_roots h.pos).mp (ha i hi),(mem_roots h.pos).mp (ha j hj),
      mul_one] at hx'
    exact Polar.injective_power (by decide) h.coprime.symm hi hj hx'
  have hg := pull_proper h.proper hu
  have he (i) (hi : i∈roots 6) : (pull F u).Holds (X i) (Y i) :=
    pull_holds (hX' i hi) (hY' i hi) (mul_ne_zero (unit_ne (roots_unit (by decide) hi))
      (unit_ne (roots_unit h.pos (ha i hi))))
  have hj : Set.InjOn Y ↑(roots 6) := by
    intro i hi' j hj' eq
    exact hi hi' hj' (hg.inject (he _ hi') (by rw [eq];exact he _ hj'))
  have hs : Sample (roots 6) X Y d (pull F u) :=
    ⟨hi,hj,hX,hY,hg,pull_mixed h hu hp hn,he⟩
  have ht := hs.odd (Nat.coprime_two_left.mp
    (Nat.Coprime.of_dvd_left (by decide : 2∣6) h.coprime))
  rw [card_roots (by decide)] at ht
  omega

end Residue
end HalfFan

end Directions.BandGap.Lift

