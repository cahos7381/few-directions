module

public import Addenda.Limits.FreeUnique

/-!
# The explicit four vertices with indices 0, 1, 17 and 289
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
variable {D : ℂ → ℤ} {s : ℂ → ℂ}

open Apex

def exampleSet (h : ℕ) := ({1,edge h,edge h^17,edge h^289} : Finset ℂ)

theorem example_sub (hh : 0 < h) : exampleSet h ⊆ roots h := by
  exact insert_subset (by simpa using Twin.edge_pow hh 0)
    (insert_subset (by simpa using Twin.edge_pow hh 1)
      (insert_subset (Twin.edge_pow hh 17) (singleton_subset_iff.mpr (Twin.edge_pow hh 289))))

theorem expansion (hz : z ≠ 0) (a b c : ℤ) :
    z ^ a * ((z^17)^b * (z^289)^c) =
      z ^ (a + 17*b + 289*c) := by
  rw [zpow_add₀ hz,zpow_add₀ hz,zpow_mul z 17,zpow_mul z 289]
  norm_num [mul_assoc]

theorem decode (hm : 4912 < orderOf (z^conductor)) (a b c : ℤ)
    (ha : -16 ≤ a ∧ a ≤ 16) (hb : -16 ≤ b ∧ b ≤ 16) (hc : -16 ≤ c ∧ c ≤ 16)
    (he : (z^(a+17*b+289*c))^conductor=1) : a=0 ∧ b=0 ∧ c=0 := by
  rw [←zpow_natCast,←zpow_mul,mul_comm,zpow_mul,zpow_natCast] at he
  have ht := (IsPrimitiveRoot.orderOf _).zpow_eq_one_iff_dvd _ |>.mp he
  have hn := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ht (by omega)
  omega

theorem example_independent (hh : 4912 < h / h.gcd conductor) : Independent (exampleSet h) := by
  have h₁ := Nat.div_le_self h (h.gcd conductor)
  have hr := edge_root (show 0 < h by omega)
  let z := edge h
  have hm : 4912 < orderOf (z^conductor) := by
    rw [orderOf_pow' z (by decide : conductor ≠ 0),←hr.eq_orderOf]
    exact hh
  have hv (i j : ℕ) (hi : i < h) (hj : j < h) (hn : i ≠ j) : z^i ≠ z^j :=
    fun e => hn (hr.pow_inj hi hj e)
  have h₁ : (1:ℂ) ≠ z := by simpa using hv 0 1 (by omega) (by omega) (by decide)
  have h₂ : (1:ℂ) ≠ z^17 := by simpa using hv 0 17 (by omega) (by omega) (by decide)
  have h₃ : (1:ℂ) ≠ z^289 := by simpa using hv 0 289 (by omega) (by omega) (by decide)
  have h₄ : z ≠ z^17 := by simpa using hv 1 17 (by omega) (by omega) (by decide)
  have h₅ : z ≠ z^289 := by simpa using hv 1 289 (by omega) (by omega) (by decide)
  have h₆ : z^17 ≠ z^289 := hv _ _ (by omega) (by omega) (by decide)
  change Independent {1,z,z^17,z^289}
  refine ⟨card_eq_four.mpr ⟨_,_,_,_,h₁,h₂,h₃,h₄,h₅,h₆,rfl⟩,?_⟩
  intro e hb hs he
  simp [h₁,h₂,h₃,h₄,h₅,h₆] at he hs
  rw [expansion (z:=z) (hr.ne_zero (by omega))] at he
  obtain ⟨ha,hb,hc⟩ := decode hm _ _ _ (hb z (by simp)) (hb (z^17) (by simp))
    (hb (z^289) (by simp)) he
  intro y hy
  simp only [mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl|rfl|rfl <;> omega

end Generic

end Trace

end Directions
