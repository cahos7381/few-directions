module

public import Directions.Occupancy.EvenFour

/-!
# Choosing signs over the punctured n-gon

On the identity pentagon the two inverse pairs get different colours.
On any other pentagon the colour is constant, with opposite colours
on inverse pentagons. We give one explicit choice and keep the freedom
in the choice of colours for the realization theorem.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pentagon

def puncture (n : ℕ) := (roots n).erase 1

variable {n : ℕ} {x y z g : ℂ} {f : ℂ → Bool}

theorem mem_puncture (hp : 0 < n) :
    x ∈ puncture n ↔ x ≠ 1 ∧ x^n = 1 := by
  rw [puncture,mem_erase,mem_roots hp]

theorem card_puncture (hp : 0 < n) : (puncture n).card = n-1 := by
  rw [puncture,card_erase_of_mem (one_mem_roots hp),card_roots hp]

theorem five_sub (hd : 5 ∣ n) (hp : 0 < n) : roots 5 ⊆ roots n := by
  intro u hu
  obtain ⟨m,rfl⟩ := hd
  rw [mem_roots hp,pow_mul,(mem_roots (by decide : 0 < 5)).mp hu,one_pow]

theorem five_puncture (hd : 5 ∣ n) (hp : 0 < n) : puncture 5 ⊆ puncture n :=
  erase_subset_erase _ (five_sub hd hp)

theorem outside_exists (hn : 5 < n) : ∃ x ∈ roots n, x^5 ≠ 1 := by
  obtain ⟨x,hx,h⟩ := not_subset.mp (show ¬roots n ⊆ roots 5 by
    intro h
    have := card_le_card h
    rw [card_roots (by omega),card_roots (by decide : 0 < 5)] at this
    omega)
  exact ⟨x,hx,fun he => h ((mem_roots (by decide : 0 < 5)).mpr he)⟩

theorem roots_free (ho : Odd n) : AntipodeFree (roots n) := by
  intro t ht hh
  rw [mem_roots ho.pos,ho.neg_pow,(mem_roots ho.pos).mp ht] at hh
  norm_num at hh

theorem inv_ne (ho : Odd n) (hx : x ∈ puncture n) : x⁻¹ ≠ x := by
  have hx' := (mem_erase.mp hx).2
  have hn := unit_ne (roots_unit ho.pos hx')
  intro he
  have hs : x^2 = (1 : ℂ)^2 := by
    rw [one_pow,pow_two]
    exact (congrArg (· * x) he.symm).trans (inv_mul_cancel₀ hn)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · exact (mem_erase.mp hx).1 h
  exact roots_free ho 1 (one_mem_roots ho.pos) (h ▸ hx')

/-- Exactly the conditions imposed on the colouring. -/
structure Paint (n : ℕ) (f : ℂ → Bool) : Prop where
  local_pair : ∀ x ∈ puncture 5, ∀ y ∈ puncture 5, f x = f y ↔ x = y ∨ x*y = 1
  constant : ∀ x ∈ roots n, ∀ y ∈ roots n, x^5 ≠ 1 → x^5 = y^5 → f x = f y
  opposite : ∀ x ∈ roots n, x^5 ≠ 1 → f x ≠ f x⁻¹

theorem fifth_values (hg : IsPrimitiveRoot g 5) (hx : x ∈ puncture 5) :
    x = g ∨ x = g^2 ∨ x = g^3 ∨ x = g^4 := by
  obtain ⟨hn,he⟩ := (mem_puncture (by decide : 0 < 5)).mp hx
  obtain ⟨i,hi,rfl⟩ := hg.eq_pow_of_pow_eq_one he
  interval_cases i <;> simp_all

theorem fifth_pair (hg : IsPrimitiveRoot g 5) (hx : x ∈ puncture 5) (hy : y ∈ puncture 5) :
    ((x = g ∨ x = g^4) ↔ (y = g ∨ y = g^4)) ↔ (x = y ∨ x*y = 1) := by
  have ne {i j : ℕ} (hi : i < 5) (hj : j < 5) (hne : i ≠ j) :
      g^i ≠ g^j := fun he => hne (hg.pow_inj hi hj he)
  have h12 := ne (by decide : 1 < 5) (by decide : 2 < 5) (by decide)
  have h13 := ne (by decide : 1 < 5) (by decide : 3 < 5) (by decide)
  have h14 := ne (by decide : 1 < 5) (by decide : 4 < 5) (by decide)
  have h23 := ne (by decide : 2 < 5) (by decide : 3 < 5) (by decide)
  have h24 := ne (by decide : 2 < 5) (by decide : 4 < 5) (by decide)
  have h34 := ne (by decide : 3 < 5) (by decide : 4 < 5) (by decide)
  have hi (x : ℂ) (hx : x ∈ puncture 5) : x ≠ 0 :=
    unit_ne (roots_unit (by decide : 0 < 5) (mem_erase.mp hx).2)
  have hmul : x*y = 1 ↔ x = y^4 := by
    have h5 : y^4*y = 1 := by rw [← pow_succ]; exact (mem_puncture (by decide : 0 < 5)).mp hy |>.2
    exact ⟨fun h => mul_right_cancel₀ (hi _ hy) (h.trans h5.symm),fun h => h ▸ h5⟩
  have h8 : (g^2)^4 = g^3 := by rw [← pow_mul, show 2*4=5+3 by decide,pow_add,hg.pow_eq_one,one_mul]
  have h12' : (g^3)^4 = g^2 := by
    rw [← pow_mul, show 3*4=5*2+2 by decide,pow_add,pow_mul,hg.pow_eq_one,one_pow,one_mul]
  have h16 : (g^4)^4 = g := by
    rw [← pow_mul, show 4*4=5*3+1 by decide,pow_add,pow_mul,hg.pow_eq_one,one_pow,one_mul,pow_one]
  rw [hmul]
  simp only [pow_one] at h12 h13 h14
  rcases fifth_values hg hx with rfl|rfl|rfl|rfl <;>
    rcases fifth_values hg hy with rfl|rfl|rfl|rfl <;> grind

def standard (g x : ℂ) : Bool :=
  if x^5 = 1 then decide (x = g ∨ x = g^4) else decide (0 < (x^5).im)

theorem standard_paint (ho : Odd n) (hg : IsPrimitiveRoot g 5) : Paint n (standard g) := by
  constructor
  · intro x hx y hy
    simp only [standard,((mem_puncture (by decide : 0 < 5)).mp hx).2,
      ((mem_puncture (by decide : 0 < 5)).mp hy).2,ite_true,decide_eq_decide]
    exact fifth_pair hg hx hy
  · intro x _ y _ hn he
    simp only [standard,← he,hn,ite_false]
  intro x hx hn
  have hv : x^5 ∈ roots n := by
    rw [mem_roots ho.pos,← pow_mul,mul_comm,pow_mul,(mem_roots ho.pos).mp hx,one_pow]
  have hni : (x^5)⁻¹ ≠ x^5 := inv_ne ho (mem_erase.mpr ⟨hn,hv⟩)
  have hcon : (x^5)⁻¹ = conj (x^5) := inv_eq_of_mul_eq_one_right (unit_conj (roots_unit ho.pos hv))
  have hne : (x^5).im ≠ 0 := by
    intro he
    exact hni (hcon.trans (by apply Complex.ext <;> simp only [conj_re,conj_im,he,neg_zero]))
  have hne' : (x⁻¹)^5 ≠ 1 := by rw [inv_pow]; simpa using hn
  simp only [standard,hn,hne',ite_false]
  rw [inv_pow,hcon,conj_im,ne_eq,decide_eq_decide]
  exact fun h => hne (le_antisymm (le_of_not_gt (fun h' => by linarith [h.mp h']))
    (le_of_not_gt (fun h' => by linarith [h.mpr (neg_pos.mpr h')])))

end Pentagon

end Directions
