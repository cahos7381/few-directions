module

public import Lift30.Background.Orders.Corona28Charts
public import Directions.Conic.PetalSample
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Sharp jumps for all numbers of layers

For every k ≥ 2 and every h > 18(2k−2), k regular h-gons separated
by the same irrational angle require 2k−1 rational direction classes in
*every* affine chart. Thus the subcritical bound 2k−3 is sharp and
the next two classes enter simultaneously at the k-layer threshold.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Turn.Petals Turn.Shapes

variable {P S D : Finset ℂ} {q r h k n m N j l : ℕ} {a b c p z g : ℂ} {F G : PlaneMap}

/-- Infinite order as a rotation of the circle. -/
def Aperiodic (g : ℂ) := ∀ j : ℕ, 0<j → g^j≠1

theorem Aperiodic.distinct (hg : Aperiodic g) (hh : 0<h) (k : ℕ) :
    Distinct (g^h) k :=
  fun i hi _ => by rw [←pow_mul];exact hg _ (Nat.mul_pos hh hi)

theorem generator : ∃ g : ℂ, ‖g‖=1 ∧ Aperiodic g := by
  let a : ℝ := Real.sqrt 2
  refine ⟨Complex.exp ((a:ℂ) * (2 * Real.pi * I)),?_,?_⟩
  · rw [norm_exp]
    simp
  intro h hh he
  rw [←exp_natCast_mul,exp_eq_one_iff] at he
  obtain ⟨m,hm⟩ := he
  have hd : (h:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  have hp : ((Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz : (2 : ℂ) * Real.pi * I ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hp) I_ne_zero
  apply irrational_sqrt_two
  refine ⟨(m:ℚ)/h,ofReal_injective ?_⟩
  change (((((m:ℚ)/h):ℚ):ℝ):ℂ) = (a:ℂ)
  push_cast
  rw [div_eq_iff hd,mul_comm (a:ℂ)]
  apply mul_right_cancel₀ hz
  rw [mul_assoc (h:ℂ)]
  exact hm.symm

theorem footprint (hs : products P = layers g h k) (hh : 0<h) :
    bands P h ≤ k := by
  let f := fun i : ℕ => (-(g^i))^h
  have ht : (codes P).image (·^h) ⊆ (range k).image f := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have hx' : -x∈layers g h k := hs ▸ mem_image_of_mem (fun y : ℂ => -y) hx
    obtain ⟨i,hi,u,hu,he⟩ := mem_layers.mp hx'
    refine mem_image.mpr ⟨i,mem_range.mpr hi,?_⟩
    have h₀ : -(g^i)*u=x := by rw [neg_mul,he,neg_neg]
    rw [←h₀,mul_pow,(mem_roots hh).mp hu,mul_one]
  exact (card_le_card ht).trans (card_image_le.trans_eq (card_range _))

theorem spread (hs : products P = layers g h k) (hh : 0<h) (hg : ‖g‖=1)
    (hu : Aperiodic g) (hj : 0<j) :
    k ≤ bands P j := by
  let f := fun i : ℕ => (-(g^i))^j
  have ht : (range k).image f ⊆ (codes P).image (·^j) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have hi' : g^i ∈ products P := by
      rw [hs]
      exact mem_layers.mpr ⟨i,mem_range.mp hi,_,one_mem_roots hh,mul_one _⟩
    obtain ⟨u,hu',he⟩ := mem_image.mp hi'
    have hx : -(g^i)∈codes P := by rw [←he,neg_neg];exact hu'
    exact mem_image_of_mem _ hx
  have hi : Set.InjOn f ↑(range k) := by
    intro x hx y hy he
    change (-(g^x))^j = (-(g^y))^j at he
    rw [←neg_one_mul,←neg_one_mul (g^y),mul_pow,mul_pow] at he
    have ha := mul_left_cancel₀ (pow_ne_zero j (neg_ne_zero.mpr one_ne_zero)) he
    rw [←pow_mul,←pow_mul,mul_comm x,mul_comm y,pow_mul,pow_mul] at ha
    exact (hu.distinct hj k).inj (pow_ne_zero _ (unit_ne hg)) (mem_range.mp hx) (mem_range.mp hy) ha
  have hb := card_le_card ht
  rwa [card_image_of_injOn hi,card_range] at hb

theorem minimum_classes (hs : products P = layers g h k) (hg : ‖g‖=1)
    (hu : Aperiodic g) (hk : 0<k) (hh : 18*(k-1) < h) (hm : (lines P).card = k*h) :
    Fold P k ∧ ¬ Fold P (k-1) := by
  have hp : 0<h := by omega
  have hf := footprint hs hp
  refine ⟨⟨AffineEquiv.refl _ _,h,hp,?_⟩,fold_obstruction hp ?_ ?_⟩
  · change bands (P.image id) h ≤ k
    rwa [image_id]
  · rw [hm]
    have hv := Nat.mul_le_mul_left 18 hf
    have h₁ := Nat.mul_le_mul_right (k-1) hv
    rw [mul_assoc 18 k,mul_left_comm 18 k] at h₁
    exact h₁.trans_lt (Nat.mul_lt_mul_of_pos_left hh hk)
  intro j hj
  have := spread hs hp hg hu hj
  omega

theorem irrational_layers (hk : 2≤k) (hh : 18*(2*k-2) < h)
    (hg : ‖g‖=1) (hu : Aperiodic g) :
    let P := layers g h k
    General P ∧ OnEllipse P ∧ P.card=k*h ∧ (lines P).card=(2*k-1)*h ∧
      Fold P (2*k-1) ∧ ¬Fold P (2*k-2) := by
  have hp : 0<h := by omega
  have hd := hu.distinct hp (2*k)
  have hn := layers_size hp (unit_ne hg) hd (show k≤2*k by omega)
  have ht : Sample (layers g h k) g h k 0 :=
    ⟨hg,hd,hk,by omega,Subset.rfl,by omega⟩
  have he : OnEllipse (layers g h k) := ⟨AffineEquiv.refl _ _,ht.unit⟩
  have hm : (lines (layers g h k)).card=(2*k-1)*h := by rw [card_lines,ht.count]
  have hs := minimum_classes ht.labels hg hu (by omega) (by omega) hm
  rw [show 2*k-1-1=2*k-2 by omega] at hs
  exact ⟨he.general,he,hn,hm,hs⟩

/-- Infinite equality examples at every threshold, including 5/3. -/
theorem sharp (hk : 2≤k) (N : ℕ) :
    ∃ P : Finset ℂ, N ≤ P.card ∧ General P ∧ OnEllipse P ∧
      k*(lines P).card=(2*k-1)*P.card ∧ Fold P (2*k-1) ∧ ¬Fold P (2*k-2) := by
  obtain ⟨g,hg,hu⟩ := generator
  let h := 18*(2*k-2)+N+1
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := irrational_layers hk (by unfold h;omega : 18*(2*k-2)<h) hg hu
  refine ⟨_,?_,h₁,h₂,?_,h₅,h₆⟩
  · rw [h₃]
    have := Nat.mul_le_mul_right h (show 1≤k by omega)
    rw [one_mul] at this
    unfold h at *
    omega
  rw [h₃,h₄,mul_left_comm]

end Directions.Corona

