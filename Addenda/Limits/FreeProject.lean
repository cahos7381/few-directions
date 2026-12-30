module

public import Addenda.Limits.FreeLayer

/-!
# The two face sums obey a three-variable identity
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

def row (Y : Finset ℂ) (r : ℂ) (W : ℂ → ℕ) (L : Mark → ℂ → ℤ) (τ : ℂ → ℂ)
    (t : ℂ) (d : ℤ) (a : Mark) :=
  ∑ y ∈ Y, ((coef W (a,y):ℂ) * freq r (productOf Y) (a,y)) * scale Y τ t d (label L (a,y))

theorem row_value (ht : t ∈ Y) (hn : sound Y id) (hτ : sound Y τ)
    (hm : d' ≤ L a t) (W : ℂ → ℕ) (r : ℂ) :
    row Y r W L τ t d' a = if L a t = d' then
      (W a.1:ℂ) * mon r a * dot Y τ (L a) * coeffAt Y τ t a.2 else 0 := by
  rw [row,←layer_factor ht hn τ a.2]
  simp only [coef,freq,label,complete_scale hτ hm,sign,Rat.cast_mul,Rat.cast_natCast]
  by_cases he : L a t = d'
  · rw [ite_eq_left he,mul_sum]
    apply sum_congr rfl
    intro y hy
    rw [ite_eq_left he]
    cases h : a.2 <;> simp only [ite_true,ite_false,Bool.false_eq_true,Rat.cast_one,Rat.cast_neg] <;> ring
  simp [he]

theorem by_side (ht : t ∈ Y) (hn : sound Y id) (hτ : sound Y τ)
    (hm : low L X t d') (W : ℂ → ℕ) (r : ℂ) (s : Bool) :
    ∑ x ∈ X, row Y r W L τ t d' (x,s) =
    contribution Y r W L τ t d' s X * coeffAt Y τ t s := by
  rw [contribution,layer,sum_filter,sum_mul]
  apply sum_congr rfl
  intro x hx
  rw [row_value ht hn hτ (hm.1 (x,s) (mem_marks.mpr hx))]
  split <;> simp

theorem Chart.project (g : Chart m h p Y X r W L) (ht : t ∈ Y) (hτ : sound Y τ)
    (hm : low L X t d') :
    contribution Y r W L τ t d' true X * coeffAt Y τ t true +
    contribution Y r W L τ t d' false X * coeffAt Y τ t false = 0 := by
  obtain ⟨u,hu,hl⟩ := g.chart
  have hh := g.ref.pos
  have hs := sound_id hh g.ref.sub
  have hf := faithful hh g.ref.sub g.ind (unit_ne (roots_unit hh (g.tile.sub hu))) hl
  have hf' : ∀ i ∈ marks X ×ˢ Y, ∀ j ∈ marks X ×ˢ Y,
      freq r (productOf Y) j ^ conductor = freq r (productOf Y) i ^ conductor →
      scale Y τ t d' (label L j) = scale Y τ t d' (label L i) := by
    intro i hi j hj he
    have hf₁ := hf i hi j hj he
    rw [scale,scale,hf₁ t ht]
    have hd : dot Y τ (label L j) = dot Y τ (label L i) :=
      prod_congr rfl (fun x hx => by rw [hf₁ x hx])
    rw [hd]
  have hz := Tile.twist_zero g.ref g.tile _ hf'
  rw [sum_product] at hz
  change ∑ a ∈ marks X, row Y r W L τ t d' a = 0 at hz
  rw [marks,sum_product] at hz
  simp only [Fintype.sum_bool,sum_add_distrib] at hz
  rw [by_side ht hs hτ hm,by_side ht hs hτ hm] at hz
  exact hz

end Generic

end Trace

end Directions
