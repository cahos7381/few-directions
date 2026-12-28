module

public import Directions.NearMinimum.PentagonModel

/-!
# The four forbidden products determine the pentagon colours

Whenever two vertices share a common neighbour along forbidden edges,
their colours agree. The possible neighbours form a coset of order
five, so enough choices remain after removing degeneracies.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pentagon

variable {n : ℕ} {f : ℂ → Bool} {x y z : ℂ}

/-- A forbidden product forces opposite colours. -/
def Blocks (n : ℕ) (f : ℂ → Bool) : Prop :=
  ∀ x ∈ puncture n, ∀ y ∈ puncture n, x ≠ y → x*y ∈ puncture 5 → f x ≠ f y

theorem fifth_ne (ho : Odd n) (hx : x ∈ roots n) (h : x^5 ≠ 1) :
    (x^5)⁻¹ ≠ x^5 := by
  apply inv_ne ho
  refine (mem_puncture ho.pos).mpr ⟨h,?_⟩
  rw [← pow_mul,mul_comm,pow_mul,(mem_roots ho.pos).mp hx,one_pow]

theorem foreign (hx : x ∈ roots n) (h : x^5 ≠ 1) :
    x ∈ puncture n :=
  mem_erase.mpr ⟨fun e => h (by rw [e,one_pow]),hx⟩

theorem neighbour (ho : Odd n) (hd : 5 ∣ n) (hx : x ∈ roots n) (y : ℂ) :
    ∃ z ∈ puncture n, z^5 = (x^5)⁻¹ ∧ z ≠ x⁻¹ ∧ z ≠ y⁻¹ := by
  have hn := inv_ne_zero (unit_ne (roots_unit ho.pos hx))
  have h : ¬ layer 5 x⁻¹ ⊆ {1,x⁻¹,y⁻¹} := by
    intro hs
    have hc := (card_le_card hs).trans card_le_three
    rw [card_layer (by decide) hn] at hc
    omega
  obtain ⟨z,hz,hne⟩ := not_subset.mp h
  simp only [mem_insert,mem_singleton,not_or] at hne
  refine ⟨z,mem_erase.mpr ⟨hne.1,?_⟩,by rw [(mem_layer (by decide) hn).mp hz,inv_pow],hne.2⟩
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  exact mul_mem_roots ho.pos (inv_mem_roots ho.pos hx) (five_sub hd ho.pos hu)

theorem Blocks.common (h : Blocks n f) (ho : Odd n) (hd : 5 ∣ n)
    (hx : x ∈ puncture n) (hy : y ∈ puncture n)
    (he : x^5 = y^5) (hs : x^5 ≠ 1 ∨ x*y = 1) : f x = f y := by
  obtain ⟨z,hz,hz5,hzx,hzy⟩ := neighbour ho hd (mem_erase.mp hx).2 y
  have hn : x ≠ z ∧ y ≠ z := by
    rcases hs with hs|hs
    · have hn := fifth_ne ho (mem_erase.mp hx).2 hs
      exact ⟨fun e => hn (hz5.symm.trans (congrArg (· ^ 5) e.symm)),
        fun e => hn (((hz5.symm.trans (congrArg (· ^ 5) e.symm))).trans he.symm)⟩
    exact ⟨fun e => hzy (e.symm.trans (eq_inv_of_mul_eq_one_left hs)),
      fun e => hzx (e.symm.trans (inv_eq_of_mul_eq_one_right hs).symm)⟩
  have h5 : x^5 * z^5 = 1 := by
    rw [hz5,mul_inv_cancel₀ (pow_ne_zero _ (unit_ne (roots_unit ho.pos (mem_erase.mp hx).2)))]
  have hx' := h x hx z hz hn.1 ((mem_puncture (by decide)).mpr
    ⟨fun e => hzx (inv_eq_of_mul_eq_one_right e).symm,by rw [mul_pow,h5]⟩)
  have hy' := h y hy z hz hn.2 ((mem_puncture (by decide)).mpr
    ⟨fun e => hzy (inv_eq_of_mul_eq_one_right e).symm,by rw [mul_pow,← he,h5]⟩)
  exact (show ∀ a b c : Bool, a ≠ c → b ≠ c → a = b by decide) _ _ _ hx' hy'

theorem Blocks.paint (h : Blocks n f) (ho : Odd n) (hd : 5 ∣ n) : Paint n f := by
  have const (x : ℂ) (hx : x ∈ roots n) (y : ℂ) (hy : y ∈ roots n)
      (hn : x^5 ≠ 1) (he : x^5 = y^5) : f x = f y :=
    h.common ho hd (foreign hx hn) (foreign hy (he ▸ hn)) he (Or.inl hn)
  refine ⟨?_,const,?_⟩
  · intro x hx y hy
    have hx' := five_puncture hd ho.pos hx
    have hy' := five_puncture hd ho.pos hy
    have h1 := ((mem_puncture (by decide : 0 < 5)).mp hx).2
    have h2 := ((mem_puncture (by decide : 0 < 5)).mp hy).2
    constructor
    · intro he
      by_contra! hn
      exact h x hx' y hy' hn.1 ((mem_puncture (by decide)).mpr
        ⟨hn.2,by rw [mul_pow,h1,h2,one_mul]⟩) he
    rintro (rfl|hm)
    · rfl
    exact h.common ho hd hx' hy' (h1.trans h2.symm) (Or.inr hm)
  intro x hx hn
  obtain ⟨z,hz,hz5,hne,_⟩ := neighbour ho hd hx x
  have ha : x ≠ z := fun e => fifth_ne ho hx hn
    (hz5.symm.trans (congrArg (· ^ 5) e.symm))
  have hb := const _ (inv_mem_roots ho.pos hx) z (mem_erase.mp hz).2
    (by rwa [inv_pow,Ne,inv_eq_one]) (by rw [inv_pow,hz5])
  rw [hb]
  apply h x (foreign hx hn) z hz ha
  exact (mem_puncture (by decide)).mpr ⟨fun e => hne (inv_eq_of_mul_eq_one_right e).symm,
    by rw [mul_pow,hz5,mul_inv_cancel₀ (pow_ne_zero _ (unit_ne (roots_unit ho.pos hx)))]⟩

end Pentagon

end Directions
