module

public import Addenda.Incidence.Trine4Transfer

/-!
# A fixed positive offset can carry cubically many classes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Trine
namespace Four

open Atoms Frequency Tangencies Generic Triple
variable {P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}
variable {i j' k' : Mark} {a' b c' l : ℂ} {J : ℤ} {E : ℂ → ℂ → ℤ} {Z : Finset ℂ} {C : ℂ → ℂ} {ρ : ℂ} {α β γ δ : ℂ}

open Quartic Spectrum Chord


def level (k m : ℕ) := floorCount (2*k) + offset k m
def fibre (k m : ℕ) := classes (2*k+2) 4 (level k m)

theorem small (k : ℕ) (hm : m ≤ 3) : offset k m ≤ 12 := by
  unfold offset
  split_ifs <;> omega

theorem finite (hk : 27500 ≤ k) (hm : m ≤ 3) (hn : 0 < offset k m) :
    (fibre k m).Finite := by
  have hb := below (by omega : 40<2*k)
  have hs := small k hm
  apply Spectrum.finite (by omega) (by decide)
  simp only [allowed,ite_true,highLow,level,Nat.add_sub_cancel,mem_insert,mem_singleton]
  omega

theorem other (hk : 27500 ≤ k) (hm : m ≤ 3) (hn : 2 < offset k m) :
    fibre k m ⊆ others (2*k+2) := by
  have hb := below (by omega : 40<2*k)
  have hs := small k hm
  apply among _ _ _ (by omega)
  all_goals rw [level,Nat.add_sub_cancel]
  · omega
  · omega
  rw [Generic.target]
  omega

theorem lower (hk : 27500 ≤ k) (hm : m ≤ 3) (hn : 0 < offset k m) :
    k.choose m * k.choose (3-m) ≤ 2*(fibre k m).ncard + (2*k).choose 2 * fee (2*k) := by
  rw [←deck_size (by omega : 0<k)]
  apply lift_to_set (by omega : 40<2*k) (even_two_mul k) _ (finite hk hm hn)
  · intro Y hy Q
    have hs := (Q.model_one (by omega)).2.2.2.2.1
    rw [compute (by omega) Q,(deal (by omega) hm hy).2.2] at hs
    exact hs
  intro Y hy
  obtain ⟨h₁,h₂,_⟩ := deal (by omega) hm hy
  exact ⟨h₁,h₂⟩

end Four

end Trine

end Trace

end Directions
