module

public import Addenda.Incidence.TrineMinimum

/-!
# Evaluating the full twisted identity on three coordinates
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

def tone (Y : Finset ℂ) (L : Mark → ℂ → ℤ) (W : ℂ → ℕ) (x : ℂ) :=
  (W x : ℂ) * color Y L x

theorem total_factor (hc : Y.card=3) (hn : sound Y id) (hz : z ∈ Y) (b : Bool) :
    (∑ y ∈ Y, (if b then (1 : ℂ) else -1) * factor (productOf Y) (y,b) *
       dot Y (test z) (face b y)) = if b then -3 else 0 := by
  have he (y) (hy : y ∈ Y) :
      (if b then (1 : ℂ) else -1) * factor (productOf Y) (y,b) * dot Y (test z) (face b y) =
      (if b then (1 : ℂ) else -1) * (-2:ℂ)^face b y z := by
    rw [evaluate hz,←factor_dot (x:=y) (hn _ hy) hy,mul_assoc,mul_div_cancel₀ _ (dot_ne hn _)]
  rw [sum_congr rfl he,←add_sum_erase _ _ hz]
  have hg (y) (hy : y ∈ Y.erase z) : face b y z = if b then 1 else 0 := by
    simp [face,Ne.symm (mem_erase.mp hy).1]
  rw [sum_congr rfl (fun y hy => by rw [hg _ hy] :
      ∀ y ∈ Y.erase z, (if b then (1 : ℂ) else -1) * (-2:ℂ)^face b y z =
        (if b then (1 : ℂ) else -1) * (-2:ℂ)^(if b then (1 : ℤ) else 0)),
    sum_const,card_erase_of_mem hz,hc]
  cases b <;> norm_num [face]

theorem row_full (hc : Y.card=3) (hn : sound Y id) (hz : z ∈ Y)
    (L : Mark → ℂ → ℤ) (W : ℂ → ℕ) (r : ℂ) (a : Mark) :
    (∑ y ∈ Y, ((coef W (a,y):ℂ) * freq r (productOf Y) (a,y)) * dot Y (test z) (label L (a,y)))
    = (W a.1:ℂ) * mon r a * dot Y (test z) (L a) * (if a.2 then -3 else 0) := by
  rw [←total_factor hc hn hz a.2,mul_sum]
  apply sum_congr rfl
  intro y hy
  simp only [coef,freq,label,dot_add (sound_test hn z),sign,Rat.cast_mul,Rat.cast_natCast]
  cases h : a.2 <;> simp only [ite_true,ite_false,Bool.false_eq_true,Rat.cast_one,Rat.cast_neg] <;> ring


namespace Study

variable (g : Study h Y X r W L)
include g

theorem full (hz : z ∈ Y) :
    ∑ x ∈ X, tone Y L W x * (-2:ℂ)^(pos L x z) = 0 := by
  obtain ⟨u,hu,hl⟩ := g.chart
  have hh := g.ref.pos
  have hs := sound_id hh g.ref.sub
  have hf := faithful hh g.ref.sub g.ind (unit_ne (roots_unit hh (g.tile.sub hu))) hl
  have hf' : ∀ i ∈ marks X ×ˢ Y, ∀ j ∈ marks X ×ˢ Y,
      freq r (productOf Y) j ^ conductor = freq r (productOf Y) i ^ conductor →
      dot Y (test z) (label L j) = dot Y (test z) (label L i) := by
    intro i hi j hj he
    exact prod_congr rfl (fun x hx => by rw [hf i hi j hj he x hx])
  have hz' := Tile.twist_zero g.ref g.tile _ hf'
  rw [sum_product,sum_congr rfl (fun a _ => row_full g.ind.size hs hz L W r a),marks,sum_product] at hz'
  simp only [Fintype.sum_bool,ite_true,ite_false,Bool.false_eq_true,mul_zero,add_zero] at hz'
  apply mul_right_cancel₀ (show (-3:ℂ) ≠ 0 by norm_num)
  rw [zero_mul,sum_mul,←hz']
  apply sum_congr rfl
  intro x hx
  rw [evaluate hz,tone,color,pos,mon]
  simp
  ring

theorem shifted (hz : z ∈ Y) (D : ℂ → ℤ) :
    ∑ x ∈ X, tone Y L W x * (-2:ℂ)^(pos L x z-D z) = 0 := by
  simp only [zpow_sub₀ (show (-2:ℂ)≠0 by norm_num),←mul_div_assoc,←sum_div,full g hz,zero_div]

theorem tone_norm (hx : x ∈ X) : ‖tone Y L W x‖ = W x := by
  rw [tone,norm_mul,g.unit hx,mul_one,Complex.norm_natCast]

theorem tone_ne (hx : x ∈ X) : tone Y L W x ≠ 0 := by
  rw [←norm_ne_zero_iff,tone_norm g hx]
  exact_mod_cast (g.tile.nz _ hx).ne'

end Study

end Trine

end Trace

end Directions
