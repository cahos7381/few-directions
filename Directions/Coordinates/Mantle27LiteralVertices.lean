module

public import Directions.Coordinates.Mantle27LiteralSlopes

/-!
# Every m-th root is exactly one of the m trigonometric vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical

namespace Directions.Literal


variable {P : Finset ℂ} {p q r s u v : ℂ} {m n k : ℕ}

def vertex (m k : ℕ) : ℂ :=
  ⟨Real.cos (2 * Real.pi * k / m), Real.sin (2 * Real.pi * k / m)⟩

theorem vertex_power (m k : ℕ) :
    vertex m k = Complex.exp (2 * Real.pi * I / m) ^ k := by
  have ht : (k : ℂ) * (2 * Real.pi * I / m) =
      (↑(2 * Real.pi * k / m : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [← Complex.exp_natCast_mul,ht]
  exact Complex.ext (Complex.exp_ofReal_mul_I_re _).symm
    (Complex.exp_ofReal_mul_I_im _).symm

theorem vertex_inj {i j : ℕ} (hi : i < m) (hj : j < m)
    (he : vertex m i = vertex m j) : i = j := by
  rw [vertex_power,vertex_power] at he
  exact (isPrimitiveRoot_exp m (Nat.ne_of_gt (Nat.zero_le i |>.trans_lt hi))).pow_inj hi hj he

theorem vertex_mem (hk : k < m) : vertex m k ∈ roots m := by
  have hm : 0 < m := (Nat.zero_le _).trans_lt hk
  rw [mem_roots hm,vertex_power,← pow_mul,mul_comm k m,pow_mul,
    (isPrimitiveRoot_exp m hm.ne').pow_eq_one,one_pow]

theorem mem_roots_iff : p ∈ roots m ↔ ∃ k : ℕ, k < m ∧ vertex m k = p := by
  constructor
  · intro hp
    by_cases hm : m = 0
    · simp [hm,roots,Polynomial.nthRootsFinset_zero] at hp
    let : NeZero m := ⟨hm⟩
    obtain ⟨i,hi,he⟩ := (isPrimitiveRoot_exp m hm).eq_pow_of_pow_eq_one
      ((mem_roots (Nat.pos_of_ne_zero hm)).mp hp)
    exact ⟨i,hi,(vertex_power m i).trans he⟩
  rintro ⟨k,hk,rfl⟩
  exact vertex_mem hk

theorem roots_as_vertices (m : ℕ) : roots m = (Finset.range m).image (vertex m) := by
  ext p
  simp only [mem_roots_iff,mem_image,mem_range]

theorem roots_card (m : ℕ) : (roots m).card = m := by
  rw [roots_as_vertices,card_image_of_injOn,card_range]
  exact fun _ hi _ hj => vertex_inj (mem_range.mp hi) (mem_range.mp hj)

end Directions.Literal
