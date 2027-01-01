/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexGeometric

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace SpokeTriple

structure Layer (Q : SpokeTriple) (q : ℝ) : Prop where
  left : PowerList Q.A q
  right : PowerList Q.F q
  nl : 1 < Q.A.card
  nr : 1 < Q.F.card
  nb : 1 < Q.B.card
  mid : ∀ b ∈ Q.B, ∃ n : ℕ, n < Q.B.card ∧ b = (q^n)⁻¹
  inv : q⁻¹ ∈ Q.B

namespace Layer

variable {Q : SpokeTriple} {q u v b : ℝ} (G : Layer Q q)
include G

theorem grow : 1 < q := G.left.grow
theorem pos : 0 < q := zero_lt_one.trans G.grow
theorem rev : Layer Q.rev q := ⟨G.right,G.left,G.nr,G.nl,G.nb,G.mid,G.inv⟩

theorem leftBase : q ∈ Q.A := G.left.base_mem G.nl
theorem rightBase : q ∈ Q.F := G.right.base_mem G.nr

theorem left_power (hv : 0 < v) (hd : code (u • Q.x + v • Q.z) ∈ Q.D)
    (h : v * Q.r < u) :
    ∃ n : ℕ, n+2 ≤ Q.A.card + Q.B.card ∧ (u / v - Q.r) / Q.a = q^n := by
  obtain ⟨α,hα,β,hβ,hq⟩ := Q.sum_left hv hd h
  obtain ⟨i,hi,rfl⟩ := G.left.repr hα
  obtain ⟨j,hj,rfl⟩ := G.mid _ hβ
  exact ⟨i+j,by omega,by rw [hq,div_inv_eq_mul,pow_add]⟩

theorem right_power (hu : 0 < u) (hd : code (u • Q.x + v • Q.z) ∈ Q.D)
    (h : u < v * Q.r) :
    ∃ n : ℕ, n+2 ≤ Q.F.card + Q.B.card ∧ (v * Q.r / u - 1) / Q.a = q^n := by
  obtain ⟨γ,hγ,β,hβ,hq⟩ := Q.sum_right hu hd h
  obtain ⟨i,hi,rfl⟩ := G.right.repr hγ
  obtain ⟨j,hj,rfl⟩ := G.mid _ hβ
  exact ⟨i+j,by omega,by rw [hq,div_inv_eq_mul,pow_add]⟩

theorem diff_power (hb : b ∈ Q.B) (h : Q.a < Q.T*b*Q.r) :
    ∃ n : ℕ, n+2 ≤ Q.F.card + Q.B.card ∧ Q.T*b*Q.r-Q.a = (q^n)⁻¹ := by
  obtain ⟨γ,hγ,β,hβ,hq⟩ := Q.diff_right hb h
  obtain ⟨i,hi,rfl⟩ := G.right.repr hγ
  obtain ⟨j,hj,rfl⟩ := G.mid _ hβ
  exact ⟨i+j,by omega,by rw [hq,div_eq_mul_inv,pow_add,mul_inv_rev]⟩

theorem other_power (hb : b ∈ Q.B) (h : Q.a < Q.T*b) :
    ∃ n : ℕ, n+2 ≤ Q.A.card + Q.B.card ∧ Q.r / (Q.T*b-Q.a) = q^n := by
  obtain ⟨α,hα,β,hβ,hq⟩ := Q.diff_left hb h
  obtain ⟨i,hi,rfl⟩ := G.left.repr hα
  obtain ⟨j,hj,rfl⟩ := G.mid _ hβ
  exact ⟨i+j,by omega,by rw [hq,div_inv_eq_mul,pow_add]⟩

end Layer
end SpokeTriple

namespace IndexedSpokes

variable (C : IndexedSpokes) {q : ℝ}

theorem B_card (i : ℤ) : (C.B i).card = C.d i := by
  exact card_image_of_injective _ (fun _ _ he => (div_left_inj₀ (C.M_pos i).ne').mp he)

theorem layers (hs : 3 ≤ C.s) (h : ∀ i : ℤ, 1 < C.d i)
    (hg : ∀ i : ℤ, PowerList (C.A i) q) (i : ℤ) : (C.triple hs i).Layer q := by
  refine ⟨hg i,hg _,h i,h (i+2),?_,?_,?_⟩
  · change 1 < (C.B (i+1)).card
    rw [C.B_card]
    exact h _
  · change ∀ b ∈ C.B (i+1), ∃ n : ℕ, n < (C.B (i+1)).card ∧ b = (q^n)⁻¹
    rw [C.B_card]
    exact fun _ hb => C.B_repr (hg _) hb
  · change q⁻¹ ∈ C.B (i+1)
    simpa only [pow_one] using C.B_inv_pow (hg (i+1)) (h _)

end IndexedSpokes

end Directions.Critical
