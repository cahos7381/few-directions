module

public import Addenda.Configurations.FibresSix

/-!
# Positive multiplicities for repeated points in a tangent and secant relation
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Tangencies

open Atoms Frequency
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a b c : Mark} {W : ℂ → ℕ}

def bill (p r : ℂ) (W : ℂ → ℕ) (a : Mark) : ℂ := (W a.1:ℂ) * val p r a

structure Packet (X : Finset ℂ) (p r : ℂ) (W : ℂ → ℕ) : Prop where
  size : X.card ≤ 3
  nz : ∀ i ∈ marks X, i.1 ≠ 0
  norm : ∀ i ∈ marks X, ‖val p r i‖ = 1
  positive : ∀ i ∈ marks X, 0 < W i.1
  weight : ∑ i ∈ marks X, W i.1 = 8
  full : ∑ i ∈ marks X, bill p r W i = 0
  pair : ∀ i ∈ marks X, ∀ j ∈ marks X, val p r i + val p r j ≠ 0
  diff : ∀ i ∈ marks X, val p r i ≠ val p r (rev i)

namespace Packet
variable (g : Packet X p r W)
include g

theorem single (ha : a ∈ marks X) : bill p r W a ≠ 0 :=
  mul_ne_zero (by exact_mod_cast (g.positive _ ha).ne') (unit_ne (g.norm _ ha))

theorem double (ha : a ∈ marks X) (hb : b ∈ marks X) : bill p r W a + bill p r W b ≠ 0 := by
  intro he
  have hh := congrArg (fun x : ℂ => ‖x‖) (eq_neg_of_add_eq_zero_left he)
  rw [norm_neg,bill,bill,norm_mul,norm_mul,g.norm _ ha,g.norm _ hb,
    mul_one,mul_one,Complex.norm_natCast,Complex.norm_natCast] at hh
  have hw : W a.1 = W b.1 := by exact_mod_cast hh
  rw [bill,bill,hw,←mul_add] at he
  exact g.pair _ ha _ hb ((mul_eq_zero.mp he).resolve_left
    (by exact_mod_cast (g.positive _ hb).ne'))

theorem short (hs : S ⊆ marks X) (hp : 0 < S.card) (hn : S.card ≤ 2) :
    ∑ i ∈ S, bill p r W i ≠ 0 := by
  interval_cases hc : S.card
  · obtain ⟨i,rfl⟩ := card_eq_one.mp hc
    rw [sum_singleton]
    exact g.single (hs (mem_singleton_self _))
  obtain ⟨i,j,hi,rfl⟩ := card_eq_two.mp hc
  rw [sum_insert (by simpa using hi),sum_singleton]
  exact g.double (hs (by simp)) (hs (by simp))

theorem flipped (hs : S ⊆ marks X) (he : ∑ i ∈ S, bill p r W i = 0) :
    ∑ i ∈ S.image rev, bill p r W i = 0 := by
  have hf (i : Mark) (hi : i ∈ S) : bill p r W (rev i) = p*r*conj (bill p r W i) := by
    have ht : val p r (rev i) = p*r*conj (val p r i) := by
      rw [←flip_product (g.nz i (hs hi)) p r,mul_comm (val p r i),mul_assoc,
        unit_conj (g.norm _ (hs hi)),mul_one]
    simp only [bill,ht,map_mul,map_natCast,show (rev i).1=i.1 by rfl]
    ring
  rw [sum_image rev_inj.injOn,sum_congr rfl hf,←mul_sum,←map_sum,he,map_zero,mul_zero]

end Packet

end Tangencies

end Trace

end Directions
