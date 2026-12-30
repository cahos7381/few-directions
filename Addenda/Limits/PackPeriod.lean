module

public import Addenda.Limits.PackBasis

/-!
# Third differences along progressions of even size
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

abbrev Sequence := ℕ → ℤ
def delta (d : ℕ) (f : Sequence) (h : ℕ) : ℤ := f (h+d) - f h
def cyclic (f : Sequence) := ∀ h, f (h+840) = f h

def flat (n d : ℕ) (f : Sequence) := ∀ h, n ≤ h → Even h →
  delta d (delta d (delta d f)) h = 0

variable {f g : Sequence}

theorem cyclic.diff (hf : cyclic f) (d : ℕ) : cyclic (delta d f) := by
  intro h
  rw [delta,delta,add_right_comm h 840,hf _,hf _]

theorem cyclic.many (hf : cyclic f) (h m : ℕ) : f (h+m*840) = f h := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul,←add_assoc,hf _,ih]

theorem cyclic.rigid (hf : cyclic f) (hd : Even d)
    (ht : ∀ x, n ≤ x → Even x → delta d (delta d f) x = 0) (hn : n ≤ h) (he : Even h) :
    delta d f h = 0 := by
  have aux (m : ℕ) : f (h+m*d) = f h + (m:ℤ)*delta d f h ∧
      delta d f (h+m*d) = delta d f h := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul,←add_assoc]
      have hi := ht (h+m*d) (by omega) (he.add (hd.mul_left m))
      rw [delta,sub_eq_zero] at hi
      refine ⟨?_,hi.trans ih.2⟩
      have hy := ih.2
      rw [delta] at hy
      rw [Nat.cast_succ]
      linear_combination hy + ih.1
  have hs := (aux 840).1
  rw [mul_comm 840,hf.many] at hs
  omega

theorem cyclic.constant (hf : cyclic f) (hd : Even d) (ht : flat n d f)
    (hn : n ≤ h) (he : Even h) : f (h+d) = f h := by
  exact sub_eq_zero.mp (hf.rigid hd (fun _ hs hv => (hf.diff d).rigid hd ht hs hv) hn he)

theorem delta3 (f : Sequence) (d h : ℕ) :
    delta d (delta d (delta d f)) h =
      f (h+3*d) - 3*f (h+2*d) + 3*f (h+d) - f h := by
  unfold delta
  rw [show h+3*d=h+d+d+d by omega,show h+2*d=h+d+d by omega]
  ring

end Packing
end Triple

end Trace

end Directions
