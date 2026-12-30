module

public import Addenda.Limits.FreeSpike

/-!
# The three possible choices of the distinguished corner force exponent one
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Generic

open Atoms Frequency Tangencies
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}

variable (g : Setup h p Y X r W L) (M : Match X Y L D s)
include g M

theorem common (hx : x ∈ X) (hy : y ∈ X) : color Y L x = color Y L y := by
  have ha : ¬X ⊆ ({x,y} : Finset ℂ) := fun hs => by
    have ht := (card_le_card hs).trans card_le_two
    rw [g.four.1] at ht;omega
  obtain ⟨t,ht,hn⟩ := not_subset.mp ha
  simp only [mem_insert,mem_singleton,not_or] at hn
  have neq : (-2:ℂ)^(jump Y D)-1 ≠ 0 := by
    intro he
    have hm := congrArg (fun q : ℂ => ‖q‖) (sub_eq_zero.mp he)
    rw [norm_zpow] at hm
    have h₂ := zpow_right_strictMono₀ (by norm_num : (1:ℝ) < 2) (jump_pos g M)
    norm_num only [norm_neg,Complex.norm_ofNat,norm_one,zpow_zero] at hm h₂
    exact h₂.ne hm.symm
  exact mul_right_cancel₀ neq (add_left_cancel ((column g M hx ht (Ne.symm hn.1)).trans
    (column g M hy ht (Ne.symm hn.2)).symm))

theorem one_jump : jump Y D = 1 := by
  obtain ⟨x,hx⟩ := g.tile.pos
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (X.erase x).card by rw [card_erase_of_mem hx,g.four.1];decide)
  obtain ⟨hn,ht⟩ := mem_erase.mp ht
  have he := column g M hx ht hn.symm
  rw [sum_congr rfl (show ∀ i ∈ X.erase t, color Y L i = color Y L x from
    fun i hi => common g M (mem_erase.mp hi).2 hx),sum_const,card_erase_of_mem ht,g.four.1,
    nsmul_eq_mul] at he
  norm_num at he
  have hp : (-2:ℂ)^(jump Y D) = -2 := by
    apply mul_left_cancel₀ (unit_ne (g.unit hx))
    linear_combination he
  have hm := congrArg (fun q : ℂ => ‖q‖) hp
  rw [norm_zpow] at hm
  norm_num at hm
  exact zpow_right_injective₀ (by norm_num : (0:ℝ)<2) (by norm_num) (by simpa using hm)

theorem coordinate (hx : x ∈ X) (hy : y ∈ Y) :
    pos L x y = D y + face false (s x) y := by
  obtain ⟨t,ht,rfl⟩ := M.bij.surjOn hy
  by_cases h : x=t
  · subst t
    have := spike g M hx
    rw [one_jump g M] at this
    simp only [face,Bool.false_eq_true,ite_false,ite_true]
    omega
  have hn : s t ≠ s x := fun e => h (M.bij.injOn hx ht e.symm)
  simp [face,hn,flat g M hx ht h]

theorem proportional : ∃ q : ℂ, q ≠ 0 ∧ ∀ x ∈ X, x = q*s x := by
  have hs := sound_id g.ref.pos g.ref.sub
  obtain ⟨z,hz⟩ := g.tile.pos
  refine ⟨color Y L z * dot Y id D,mul_ne_zero (unit_ne (g.unit hz)) (dot_ne hs _),?_⟩
  intro x hx
  have he : dot Y id (pos L x) = dot Y id (D+face false (s x)) :=
    prod_congr rfl fun y hy => by rw [coordinate g M hx hy,Pi.add_apply]
  rw [dot_add hs,face_dot (M.bij.mapsTo hx)] at he
  rw [common g M hz hx,mul_assoc,show dot Y id D * s x = dot Y id (pos L x) from he.symm]
  exact (div_mul_cancel₀ _ (dot_ne hs _)).symm

end Generic

end Trace

end Directions
