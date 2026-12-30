module

public import Addenda.Configurations.EraseMultiplicity

/-!
# The local degree formula for every even order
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
namespace Deletion

variable {h i j k l n m d e f : ℕ} {z x y p u v w a b c t : ℂ}
variable {O A B X Y U : Finset ℂ} {S T : Finset (Finset ℂ)}

instance (e : ℕ) : Decidable (active e) := by unfold active;infer_instance
instance (h e : ℕ) : Decidable (hasSpin h e) := by unfold hasSpin;infer_instance

def residual (h e : ℕ) : ℕ :=
  if 3 ∣ h then
    (if active e then 4 else 0) + (if hasSpin h e then 4 else 0) +
      localFee h e 60 + localFee h e 42
  else 0

theorem noSix (he : Even h) (ht : 3 ∣ h) (e : ℕ) : localFee h e 6 = 0 := by
  have hd : 6 ∣ h := by rw [Nat.even_iff] at he;omega
  rw [localFee,Nat.gcd_eq_right hd]
  split <;> rfl

theorem distribute (A B : Finset (Finset ℂ)) (t : ℂ) :
    through (A ∪ B) t = through A t ∪ through B t := filter_union ..

theorem common (A B : Finset (Finset ℂ)) (t : ℂ) :
    through A t ∩ through B t = through (A ∩ B) t := by
  ext X
  simp only [through_mem,mem_inter]
  tauto

theorem avoid (hd : Disjoint S T) (t : ℂ) : Disjoint (through S t) (through T t) :=
  hd.mono (filter_subset ..) (filter_subset ..)

theorem exact_degree (g : Grid O (roots h) u h) (hx : t ∈ roots h) :
    (through (remainder (roots h) u) t).card = residual h (scale (code u) t) := by
  rw [residual]
  split
  next ht =>
    let Z := Seven.zone (roots h) (code u)
    have hu := card_union_add_card_inter (through (remainder (Z 60) u) t)
      (through (remainder (Z 42) u) t)
    rw [common,Seven.meet,Seven.overlap _ g.code_nz,fee g ht hx (Or.inl rfl),noSix g.even ht,
      fee g ht hx (k := 60) (by decide),fee g ht hx (k := 42) (by decide)] at hu
    have h₁ := three g t
    have h₂ := one g t
    rw [countA g.pos g.even ht g.old hx,genericCount] at h₁
    rw [countB g.pos g.even ht g.old hx,genericCount] at h₂
    rw [Seven.cover g,distribute,card_union_of_disjoint (avoid (Seven.outside _ _) _),
      distribute,distribute,card_union_of_disjoint (avoid (g.apart Seven.narrow) _)]
    unfold Z at hu
    split_ifs at * <;> omega
  next ht =>
    rw [g.pair.no_remainder (by have := g.large;omega) g.pos (Subset.refl _) g.old
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr ht)]
    simp [through]

end Deletion
end Triple

end Trace

end Directions
