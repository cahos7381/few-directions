module

public import Addenda.Limits.PackProbe

/-!
# Exhaustive nested sums over increasing indices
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

def walk (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec 0 (fun i s => s + f i) n

def layer (h t l k : ℕ) := walk (fun j => walk (fun i =>
  if probe h t i j k l then 1 else 0) j) k

def band (h t l a b : ℕ) := walk (fun i => layer h t l (a+i)) b

def scan (h t : ℕ) := walk (fun l => band h t l 0 l) h

theorem step (f : ℕ → ℕ) (n : ℕ) : walk f (n+1) = walk f n + f n := rfl

theorem join (h t l a b c : ℕ) :
    band h t l a (b+c) = band h t l a b + band h t l (a+b) c := by
  unfold band
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [←add_assoc,step,ih,step,add_assoc,add_assoc a]

theorem walk_eq (f : ℕ → ℕ) (n : ℕ) : walk f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [walk]
  | succ n ih => rw [step,ih,sum_range_succ]

theorem sum_eq (h t : ℕ) : scan h t =
    ∑ l ∈ range h, ∑ k ∈ range l, ∑ j ∈ range k, ∑ i ∈ range j,
      if probe h t i j k l then 1 else 0 := by
  simp only [scan,band,layer,walk_eq,zero_add]


def tally (h t n : ℕ) := walk (fun l => band h t l 0 l) n

theorem extend {v w : ℕ} (h₁ : band h t l a b = v) (h₂ : band h t l (a+b) c = w) :
    band h t l a (b+c) = v+w := by rw [join,h₁,h₂]

theorem advance {v w : ℕ} (h₁ : tally h t l = v) (h₂ : band h t l 0 l = w) :
    tally h t (l+1) = v+w := by
  unfold tally at *
  rw [step,h₁,h₂]

end Packing
end Triple

end Trace

end Directions
