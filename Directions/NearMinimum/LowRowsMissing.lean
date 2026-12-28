module

public import Directions.NearMinimum.LowRowsSmall

/-!
# A single missing record in each row
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews.Floor

open scoped Classical Pointwise ComplexConjugate
open Views Views.Spread Observers LinearBound Corners Board
variable {P : Finset ℂ} {J : Finset ℕ} {T : ℕ → Tri} {n m k t d j l r s : ℕ}
    {X Y A V W R U B Q : Finset ℂˣ} {x y z a b c u v w : ℂˣ}

structure SingleGap (X A V W : Finset ℂˣ) : Prop extends Charted X A V W where
  large : 9≤X.card
  residue : X.card % 3 = 1
  allowance : W.card+2=X.card
  many : 3≤A.card

def valGap (X V W : Finset ℂˣ) (a : ℂˣ) := powerSum (spare X V W a) 1

def par (w x t z : ℂ) : ℂ := w-z*x+z^2*t

namespace SingleGap
variable (h : SingleGap X A V W)
include h

theorem only (ha : a∈A) : ∃ u∈W, spare X V W a={u} ∧ valGap X V W a=(u:ℂ) := by
  have hc := h.spare_count ha
  have he := h.allowance
  obtain ⟨u,hu⟩ := card_eq_one.mp (show (spare X V W a).card=1 by omega)
  exact ⟨u,sdiff_subset (show u∈spare X V W a by rw [hu];simp),hu,
    by simp [valGap,hu,powerSum]⟩

theorem val_norm (ha : a∈A) : ‖valGap X V W a‖=1 := by
  obtain ⟨u,hu,_,he⟩ := h.only ha
  exact he ▸ h.unit_result hu

theorem val_ne (ha : a∈A) : valGap X V W a ≠ 0 := unit_ne (h.val_norm ha)

theorem equation (ha : a∈A) (j : ℕ) :
    valGap X V W a ^ j = par (powerSum W j) (powerSum X j) (powerSum V j) ((a:ℂ)^j) := by
  obtain ⟨u,_,hs,he⟩ := h.only ha
  rw [par,←h.spare_power ha,hs,he]
  simp [powerSum]

theorem first (ha : a∈A) : valGap X V W a =
    par (powerSum W 1) (powerSum X 1) (powerSum V 1) (a:ℂ) := by simpa using h.equation ha 1

theorem fixed (ha : a∈A) : (a:ℂ)^(X.card-6)*valGap X V W a*mass X=mass W*mass V := by
  obtain ⟨u,_,hs,he⟩ := h.only ha
  have hz := h.spare_mass ha
  rw [hs,show mass {u}=(u:ℂ) by simp [mass],←he] at hz
  have hn := h.large
  apply mul_left_cancel₀ (pow_ne_zero 6 a.ne_zero)
  calc
    _ = (a:ℂ)^(6+(X.card-6))*mass X*valGap X V W a := by rw [pow_add];ring
    _ = _ := by rw [Nat.add_sub_of_le (by omega : 6≤X.card),←hz];ring

theorem fixed_power (ha : a∈A) (hb : b∈A) :
    (a:ℂ)^(X.card-6)*valGap X V W a=(b:ℂ)^(X.card-6)*valGap X V W b :=
  mul_right_cancel₀ (mass_ne X) ((h.fixed ha).trans (h.fixed hb).symm)

theorem fixed_scaled (ha : a∈A) (hb : b∈A)
    (he : valGap X V W a*(b:ℂ)=valGap X V W b*(a:ℂ)) :
    (a:ℂ)^(X.card-5)=(b:ℂ)^(X.card-5) := by
  have hn := h.large
  apply mul_right_cancel₀ (h.val_ne hb)
  rw [show X.card-5=X.card-6+1 by omega,pow_succ,pow_succ]
  linear_combination (b:ℂ)*h.fixed_power ha hb - (a:ℂ)^(X.card-6)*he

theorem changes : ¬∀ a∈A, ∀ b∈A, valGap X V W a=valGap X V W b := by
  intro hc
  obtain ⟨a,ha⟩ := h.some
  obtain ⟨u,hu,_,hu'⟩ := h.only ha
  obtain ⟨b,hb,x,hx,hy,hz⟩ := (h.read u).mp hu
  obtain ⟨v,_,hs,hv⟩ := h.only hb
  have hq : u=v := Units.ext (hu'.symm.trans ((hc a ha b hb).trans hv))
  have hf : u∈spare X V W b := by rw [hs,hq];simp
  exact (mem_sdiff.mp hf).2 (hz ▸ (mem_seen X V b x).mpr ⟨hx,hy⟩)

end SingleGap

end CompleteViews.Floor

end Directions
