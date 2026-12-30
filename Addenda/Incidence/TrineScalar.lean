module

public import Addenda.Incidence.TrinePeak

/-!
# Rigidity of three-vertex solutions including the weights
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

open Atoms Frequency Tangencies Generic
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}
variable {i j' k' : Mark} {a' b c' : ℂ}
namespace Study

variable (g : Study h Y X r W L)
variable (hc : X.card = 3) (M : Match X Y L D s)
include g hc

include M

theorem common (hx : x ∈ X) (hy : y ∈ X) : tone Y L W x = tone Y L W y := by
  have neq : (-2:ℂ)^(jump Y D)-1 ≠ 0 := by
    intro he
    have hm := congrArg (fun q : ℂ => ‖q‖) (sub_eq_zero.mp he)
    rw [norm_zpow] at hm
    have h₂ := zpow_right_strictMono₀ (by norm_num : (1:ℝ) < 2) (jump_pos g hc M)
    norm_num only [norm_neg,Complex.norm_ofNat,norm_one,zpow_zero] at hm h₂
    exact h₂.ne hm.symm
  exact mul_right_cancel₀ neq (add_left_cancel ((column g hc M hx).trans (column g hc M hy).symm))

theorem ones (hx : x ∈ X) : W x = 1 := by
  have ha (y) (hy : y ∈ X) : W y = W x := by
    have he := congrArg (fun q : ℂ => ‖q‖) (common g hc M hy hx)
    rw [tone_norm g hy,tone_norm g hx] at he
    exact_mod_cast he
  have hb := g.tile.weight
  rw [sum_congr rfl ha,sum_const,hc,smul_eq_mul] at hb
  have := g.tile.nz _ hx
  omega

theorem common_color (hx : x ∈ X) (hy : y ∈ X) : color Y L x = color Y L y := by
  simpa [tone,ones g hc M hx,ones g hc M hy] using common g hc M hx hy

theorem one_jump : jump Y D = 1 := by
  obtain ⟨x,hx⟩ := g.tile.pos
  have he := column g hc M hx
  rw [sum_congr rfl (show ∀ i ∈ X, tone Y L W i = tone Y L W x from
    fun i hi => common g hc M hi hx),sum_const,hc,nsmul_eq_mul] at he
  norm_num at he
  have hp : (-2:ℂ)^(jump Y D) = -2 := by
    apply mul_left_cancel₀ (tone_ne g hx)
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
    have := spike g hc M hx
    rw [one_jump g hc M] at this
    simp only [face,Bool.false_eq_true,ite_false,ite_true]
    omega
  have hn : s t ≠ s x := fun e => h (M.bij.injOn hx ht e.symm)
  simp [face,hn,flat g hc M hx ht h]

theorem proportional : ∃ q : ℂ, q ≠ 0 ∧ ∀ x ∈ X, x = q*s x := by
  have hs := sound_id g.ref.pos g.ref.sub
  obtain ⟨z,hz⟩ := g.tile.pos
  refine ⟨color Y L z * dot Y id D,mul_ne_zero (unit_ne (g.unit hz)) (dot_ne hs _),?_⟩
  intro x hx
  have he : dot Y id (pos L x) = dot Y id (D+face false (s x)) :=
    prod_congr rfl fun y hy => by rw [coordinate g hc M hx hy,Pi.add_apply]
  rw [dot_add hs,face_dot (M.bij.mapsTo hx)] at he
  rw [common_color g hc M hz hx,mul_assoc,show dot Y id D * s x = dot Y id (pos L x) from he.symm]
  exact (div_mul_cancel₀ _ (dot_ne hs _)).symm

end Study

end Trine

end Trace

end Directions
