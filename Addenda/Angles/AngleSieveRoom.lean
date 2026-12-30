module

public import Addenda.Angles.AngleSieveBuffer

/-!
# A uniform threshold for the primitive offset
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleSieve

open scoped Classical
open AngleGrid AngleRay
variable {ι : Type} {a i j k l : ι} {t : ℤ} {M N J K d u m n b : ℕ}
  {f g : ι → ℝ} {z v w : ι → ℤ}
variable {h H T L : ℕ} {c : ℤ} {φ : Form ι}

def room (n N : ℕ) :=
  onset n + width N * slopeCap n * ceilingSize n ≤ N

def primitiveBound (n : ℕ) :=
  max (2*onset n) (2240*(2*slopeCap n*ceilingSize n)^2)

theorem reserve_le (hn : 0<N) (hh : 2240*(2*b*H)^2≤N) :
    2*(width N*b*H)≤N := by
  rw [←Nat.pow_le_pow_iff_left (n:=2) (by decide)]
  calc
    _ = (width N)^2*(2*b*H)^2 := by ring
    _ ≤ (2240*N)*(2*b*H)^2 := Nat.mul_le_mul_right _ (width_sq hn)
    _ = 2240*(2*b*H)^2*N := by ring
    _ ≤ N^2 := by rw [pow_two N];exact Nat.mul_le_mul_right _ hh

theorem onset_pos (hn : 0<n) : 0<onset n := by unfold onset ceilingSize;positivity

theorem bound_room (hn : 0<n) (hl : primitiveBound n≤N) : room n N := by
  obtain ⟨ha,hb⟩ := max_le_iff.mp hl
  have ht := onset_pos hn
  have hw := reserve_le (by omega : 0<N) hb
  unfold room
  omega

theorem enough_room (hM : M≤ceilingSize n) (h : room n N) :
    ∃ K : ℕ, onset n≤K ∧ N=K+(width N*slopeCap n)*M := by
  let t := width N*slopeCap n
  have he : onset n+t*M≤N := (Nat.add_le_add_left (Nat.mul_le_mul_left t hM) _).trans h
  exact ⟨N-t*M,by omega,by change N=N-t*M+t*M;omega⟩

theorem primitive_grid (hz : onGrid a f M z) (hv : onGrid a f K v)
    (ht : tangent a f w) (hl : limited w b) (hp : φ w=1)
    (he : N=K+(width N*b)*M) : N∈spectrum a f := by
  have hn : 0<N := he.symm ▸ Nat.add_pos_left hv.1 _
  obtain ⟨h,_,hu,hh⟩ := primitive_offset hn (buffer z v (width N*b)) hp
  refine ⟨_,?_,hh⟩
  have hg := buffered hz hv ht hl (Nat.mul_le_mul_right b hu)
  rwa [←he] at hg

end AngleSieve

end Directions
