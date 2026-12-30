module

public import Addenda.Limits.FreeDistinct

/-!
# Projecting the identity to a single face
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

structure Chart (m h : ℕ) (p : ℂ) (Y X : Finset ℂ) (r : ℂ) (W : ℂ → ℕ) (L : Mark → ℂ → ℤ) : Prop where
  ref : Ref h conductor p Y (productOf Y)
  tile : Tile h p X r W
  ind : Dissociated Y m
  chart : ∃ u ∈ X, ∀ i ∈ marks X, labels Y r u 7 i (L i)

abbrev Setup := Chart 4

def low (L : Mark → ℂ → ℤ) (X : Finset ℂ) (t : ℂ) (d : ℤ) :=
  (∀ i ∈ marks X, d ≤ L i t) ∧ ∃ i ∈ marks X, L i t = d

def layer (X : Finset ℂ) (L : Mark → ℂ → ℤ) (t : ℂ) (d : ℤ) (s : Bool) :=
  X.filter fun x => L (x,s) t = d

def scale (Y : Finset ℂ) (τ : ℂ → ℂ) (t : ℂ) (d : ℤ) (e : ℂ → ℤ) :=
  if e t = d then dot Y τ e else 0

def coeffAt (Y : Finset ℂ) (τ : ℂ → ℂ) (t : ℂ) (s : Bool) :=
  if s then ∏ y ∈ Y.erase t, y*τ y else -(∑ y ∈ Y.erase t, y*τ y)

def contribution (Y : Finset ℂ) (r : ℂ) (W : ℂ → ℕ) (L : Mark → ℂ → ℤ)
    (τ : ℂ → ℂ) (t : ℂ) (d : ℤ) (s : Bool) (X : Finset ℂ) :=
  ∑ x ∈ layer X L t d s, (W x:ℂ)*mon r (x,s)*dot Y τ (L (x,s))

theorem complete_scale (hn : sound Y τ) (hm : d' ≤ e t) (s : Bool) (y : ℂ) :
    scale Y τ t d' (e + face s y) =
      if e t = d' then dot Y τ e * (if face s y t = 0 then dot Y τ (face s y) else 0)
        else 0 := by
  have hf := face_bound s y t
  rw [scale,Pi.add_apply,dot_add hn]
  split_ifs <;> first | rfl | omega | simp

theorem layer_factor (ht : t ∈ Y) (hn : sound Y id) (τ : ℂ → ℂ) (s : Bool) :
    (∑ y ∈ Y, (if s then (1 : ℂ) else -1) * factor (productOf Y) (y,s) *
       (if face s y t = 0 then dot Y τ (face s y) else 0)) = coeffAt Y τ t s := by
  rw [←add_sum_erase _ _ ht]
  cases s
  · have he (y) (hy : y ∈ Y.erase t) : face false y t = 0 := by simp [face,Ne.symm (mem_erase.mp hy).1]
    simp only [face_dot ht,coeffAt,Bool.false_eq_true,ite_false]
    have hz : face false t t ≠ 0 := by simp [face]
    rw [ite_eq_right hz,mul_zero,zero_add,←sum_neg_distrib]
    apply sum_congr rfl
    intro y hy
    rw [he y hy,ite_eq_left rfl,face_dot (mem_erase.mp hy).2]
    simp [factor]
  have he (y) (hy : y ∈ Y.erase t) : face true y t ≠ 0 := by simp [face,Ne.symm (mem_erase.mp hy).1]
  rw [sum_eq_zero (fun y hy => by rw [ite_eq_right (he y hy),mul_zero]),add_zero,
    ite_eq_left (show face true t t = 0 by simp [face]),←factor_dot (x:=t) (hn t ht) ht,
    face_dot ht,face_dot ht]
  simp [coeffAt,prod_mul_distrib]

end Generic

end Trace

end Directions
