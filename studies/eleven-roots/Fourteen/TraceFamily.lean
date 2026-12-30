/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.TracePole

/-!
# The ten explicitly matched vertices in the trace family
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


open Complex _root_.Fourteen.Torsion

namespace TracePole

variable {q : ℕ} {z : ℂ}

def exponents (q : ℕ) : Finset ℕ :=
  {0, 1, q-1, q+1, 3*q-3, 3*q, 3*q+3, 5*q-1, 5*q+1, 6*q-1}

def vertices (q : ℕ) (z : ℂ) : Finset ℂ := (exponents q).image (z^·)

theorem length (hq : 3 ≤ q) : (exponents q).card=10 := by
  unfold exponents
  repeat rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton];omega)]
  rfl

theorem exponent_lt (hq : 3 ≤ q) {i : ℕ} (hi : i ∈ exponents q) : i < 6*q := by
  simp only [exponents,mem_insert,mem_singleton] at hi
  omega

theorem vertices_card (hq : 3 ≤ q) (hz : IsPrimitiveRoot z (6*q)) :
    (vertices q z).card=10 := by
  have hi : Set.InjOn (z^·) (exponents q : Set ℕ) :=
    fun _ h _ h' => hz.pow_inj (exponent_lt hq h) (exponent_lt hq h')
  rw [vertices,card_image_of_injOn hi,length hq]

theorem endpoints (q : ℕ) (z : ℂ) : 1 ∈ vertices q z ∧ z ∈ vertices q z :=
  ⟨mem_image.mpr ⟨0,by simp [exponents],pow_zero z⟩,
    mem_image.mpr ⟨1,by simp [exponents],pow_one z⟩⟩

theorem pairs (hq : 3 ≤ q) (hz : IsPrimitiveRoot z (6*q)) :
    ∀ i ∈ exponents q, ∃ j ∈ exponents q, (graph z).Holds (z^i) (z^j) := by
  have hn := hz.ne_zero (by omega)
  have h₁ : (graph z).Holds (z^0) (z^(3*q)) := by
    rw [pow_zero,half hq hz]
    exact opposite _
  have h₂ : (graph z).Holds (z^1) (z^(3*q-3)) := by
    rw [pow_one,pow_sub₀ z hn (by omega),half hq hz,neg_one_mul,← inv_pow]
    exact cubic hn
  have h₃ : (graph z).Holds (z^(6*q-1)) (z^(3*q+3)) := by
    rw [pow_sub₀ z hn (by omega),pow_one,hz.pow_eq_one,one_mul,pow_add,half hq hz,neg_one_mul]
    have h := cubic (inv_ne_zero hn)
    simpa only [graph,r,inv_inv,add_comm] using h
  have h₄ : (graph z).Holds (z^(q+1)) (z^(q-1)) := by
    rw [pow_add,pow_sub₀ z hn (by omega),pow_one]
    exact sector (sectors hq hz).1 hn
  have h₅ : (graph z).Holds (z^(5*q+1)) (z^(5*q-1)) := by
    rw [pow_add,pow_sub₀ z hn (by omega),pow_one]
    exact sector (sectors hq hz).2 hn
  intro i hi
  simp only [exponents,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,by simp [exponents],h₁⟩
  · exact ⟨_,by simp [exponents],h₂⟩
  · exact ⟨_,by simp [exponents],ray_symm h₄⟩
  · exact ⟨_,by simp [exponents],h₄⟩
  · exact ⟨_,by simp [exponents],ray_symm h₂⟩
  · exact ⟨_,by simp [exponents],ray_symm h₁⟩
  · exact ⟨_,by simp [exponents],ray_symm h₃⟩
  · exact ⟨_,by simp [exponents],ray_symm h₅⟩
  · exact ⟨_,by simp [exponents],h₅⟩
  exact ⟨_,by simp [exponents],h₃⟩

theorem vertices_dom (hq : 3 ≤ q) (hz : IsPrimitiveRoot z (6*q)) :
    vertices q z ⊆ dom (graph z) (6*q) := by
  have hr (i : ℕ) : z^i ∈ roots (6*q) := by
    rw [mem_roots (by omega),←pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  apply image_subset_iff.mpr
  intro i hi
  obtain ⟨j,_,he⟩ := pairs hq hz i hi
  exact mem_filter.mpr ⟨hr i,_,hr j,he⟩

end TracePole

end Fourteen
