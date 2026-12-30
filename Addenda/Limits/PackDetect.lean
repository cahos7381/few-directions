module

public import Addenda.Limits.PackShift

/-!
# A bidirectional integer criterion for vanishing sums of eight roots
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical
open Trim LinearBound

namespace Triple
namespace Packing

variable {h i j k l n m a b c d t : ℕ} {z x y p : ℂ}
variable {L R W : List ℕ} {A X : Finset ℂ}

structure Spec (h t : ℕ) : Prop where
  large : 2 < h
  even : Even h
  active : ¬h ∣ h/2 ∧ ¬h ∣ h/3 ∧ ¬h ∣ h/t
  cover : ∀ i : Fin h, (i:ℕ).Coprime h ∨
    h ∣ i.val*(h/2) ∨ h ∣ i.val*(h/3) ∨ h ∣ i.val*(h/t)

theorem Spec.pos (q : Spec h t) : 0 < h := lt_trans (by decide) q.large

theorem conjugate (hh : 0 < h) (hz : IsPrimitiveRoot z h) (hc : k.Coprime h)
    (he : evalAt z W = 0) : evalAt (z^k) W = 0 := by
  obtain ⟨f,hf,hpow⟩ := Torsion.transport hh hc (one_ne_zero : (1:ℂ) ≠ 0)
  have ht (W : List ℕ) : f (evalAt z W) = evalAt (z^k) W := by
    induction W with
    | nil => exact map_zero _
    | cons i W ih =>
      have hu : z^i ∈ roots h := by
        rw [mem_roots hh,←pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
      have h₁ := hpow _ hu 1
      rw [mul_one,hf,mul_one,←pow_mul,mul_comm,pow_mul] at h₁
      change f (z^i + evalAt z W) = (z^k)^i + evalAt (z^k) W
      rw [map_add,h₁,ih]
  rw [←ht,he,map_zero]

theorem Spec.exact (q : Spec h t) (hz : IsPrimitiveRoot z h) (hw : W.length = 8) :
    evalAt (64:ℕ) W * weight (h/2) (h/3) (h/t) % (64^h-1) = 0 ↔ evalAt z W = 0 := by
  have H := exact_test q.pos hz (L := Packing.pos (h/2) (h/3) (h/t) W)
    (R := neg (h/2) (h/3) (h/t) W) (by simp [Packing.pos,hw]) (by simp [neg,hw])
  have hi : gap z (h/2) (h/3) (h/t) ≠ 0 := by
    simp only [gap,ne_eq,mul_eq_zero,sub_eq_zero,hz.pow_eq_one_iff_dvd]
    exact not_or.mpr ⟨not_or.mpr ⟨q.active.1,q.active.2.1⟩,q.active.2.2⟩
  rw [←shift_nat] at H
  constructor
  · intro he
    have ht : evalAt (64:ℕ) W * weight (h/2) (h/3) (h/t) ≡ 0 [MOD 64^h-1] := by
      rwa [Nat.ModEq,Nat.zero_mod]
    have hh := H.mp (by simpa using ht.add_right (evalAt (64:ℕ) (neg (h/2) (h/3) (h/t) W))) 1
      (by have := q.large;omega)
    rw [pow_one,←sub_eq_zero,shift] at hh
    exact (mul_eq_zero.mp hh).resolve_right hi
  intro he
  have hx := H.mpr (by
    intro k hk
    rw [←sub_eq_zero,shift]
    rcases q.cover ⟨k,hk⟩ with hc|hc|hc|hc
    · rw [conjugate q.pos hz hc he,zero_mul]
    all_goals
      apply mul_eq_zero_of_right
      simp only [gap,←pow_mul,mul_eq_zero,sub_eq_zero,hz.pow_eq_one_iff_dvd]
    · exact Or.inl (Or.inl hc)
    · exact Or.inl (Or.inr hc)
    exact Or.inr hc)
  suffices hr : evalAt (64:ℕ) W * weight (h/2) (h/3) (h/t) ≡ 0 [MOD 64^h-1] by
    rwa [Nat.ModEq,Nat.zero_mod] at hr
  apply Nat.ModEq.add_right_cancel' (evalAt (64:ℕ) (neg (h/2) (h/3) (h/t) W))
  rwa [zero_add]

end Packing
end Triple

end Trace

end Directions
