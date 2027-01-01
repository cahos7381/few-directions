/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Boundary.BoundaryDigits

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

namespace Words

/-! Cost of interpolation at every digit value. Constants are kept
explicit to allow any digit length and any integer radix. -/

variable {A B : Finset ℝ} {r m d s : ℕ} {q a b x : ℝ}

theorem multiple (h : Near A s (fun z => z+a)) (n : ℕ) :
    Near A (n*s) (fun z => z+(n:ℝ)*a) := by
  induction n with
  | zero => simpa [Function.id_def] using Near.refl A
  | succ n ih =>
    have he : (fun z => z+((n+1:ℕ):ℝ)*a) = (fun z => z+a) ∘ (fun z => z+(n:ℝ)*a) := by
      funext z; simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one];ring
    rw [he,Nat.succ_mul,Nat.add_comm]
    exact h.comp ih

def bill (r m d : ℕ) := (2^d-1)*(5*m^2*r)

theorem bill_next (r m d : ℕ) : bill r m (d+1) = 2*bill r m d + 5*m^2*r := by
  unfold bill
  have ht : 2^(d+1)-1 = 2*(2^d-1)+1 := by
    rw [pow_succ]
    have := Nat.two_pow_pos d
    omega
  rw [ht]
  ring

theorem digit_move (hm : 2≤m) (hc : Contracts A (m^2*r) q)
    (ha : Near A (3*r) (fun z => z+a)) (hb : Near A (3*r) (fun z => z+b))
    (hx : x∈digits m q d) :
    Near A (bill r m d) (fun z => z+mix (width m q d) a b x) := by
  induction d generalizing x with
  | zero =>
    rw [digits,mem_singleton] at hx
    subst x
    simpa [width,mix,bill,Function.id_def] using Near.refl A
  | succ d ih =>
    obtain ⟨i,hi,y,hy,rfl⟩ := digit_mem.mp hx
    let j := m-1-i
    have hj : (j:ℝ)+i+1=m := by exact_mod_cast (show j+i+1=m by unfold j;omega)
    have ht := ((multiple ha j).comp (multiple hb i)).comp (hc _ _ (ih hy))
    have he : (fun z => z+mix (width m q (d+1)) a b ((i:ℝ)+q*y)) =
        ((fun z => z+(j:ℝ)*a) ∘ (fun z => z+(i:ℝ)*b)) ∘
          (fun z => z+q*mix (width m q d) a b y) := by
      funext z
      simp only [mix,Function.comp_apply,width]
      conv_lhs => rw [←hj]
      ring
    rw [he,bill_next]
    apply ht.mono
    have hle : (j+i)*(3*r) ≤ m^2*(3*r) :=
      Nat.mul_le_mul_right _ ((show j+i≤m by unfold j;omega).trans (by nlinarith))
    nlinarith

theorem digit_upper (hm : 2≤m) (hp : 0<q) (hv : (m:ℝ)*q≤1)
    (hc : Contracts A (m^2*r) q) (hb : Moves A (3*r) B)
    (hk : 2*bill r m d < A.card) :
    (B.card-1)*(m^d-1) ≤ 4*bill r m d+1 := by
  have ht := bands_count (digit_zero hm q d)
    (fun _ hx => (digit_bounds hp hv hx).imp_right And.left) B
  have hh : Moves A (bill r m d) (bands B (digits m q d) (width m q d)) := by
    intro t ht
    obtain ⟨u,hu,v,hw,z,hz,rfl⟩ := mem_bands.mp ht
    exact digit_move hm hc (hb u hu) (hb v hw) hz
  have hu := moves_bound hh hk
  rw [digits_card hp hv] at ht
  omega

end Words

end Boundary

end Directions.Critical
