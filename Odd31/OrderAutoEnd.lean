/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Automorphisms.OrderAutoIso
public import Odd31.Automorphisms.OrderAutoCensus

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A single permutation of an odd-critical set preserves triple signs
exactly when it preserves all signs of pairs of directed chords, allowing
a common sign in both places. -/

open Directions.Critical.Symmetry Atlas

variable {P : Finset ℂ} {N : ℕ}

theorem odd_signed_permutation_iff (hp : Critical P) (e : Equiv.Perm P) (k : ℤ) :
    e ∈ permutations P k ↔ k*k=1 ∧ ∀ a b c d : P,
    signReal (det (b.val-a.val) (d.val-c.val)) =
      k * signReal (det ((e b).val-(e a).val) ((e d).val-(e c).val)) := by
  constructor
  · intro h
    have hs := of_permutation h
    refine ⟨hs.unit,?_⟩
    intro a b c d
    have he := hs.permuted hp _ a.property _ b.property _ c.property _ d.property
    rw [read_apply e a.property,read_apply e b.property,read_apply e c.property,
      read_apply e d.property] at he
    rw [he,←mul_assoc,hs.unit,one_mul]
  rintro ⟨hk,he⟩
  exact mem_permutations.mpr ⟨hk,fun a b c => he a b a c⟩

/-- Exactly six affine classes have no orientation-reversing order automorphism. -/
def OddKey.unreflected : OddKey → Prop
  | .family _ => False
  | .exception i => i.val ∈ ([0,1,6,26,65,68] : List ℕ)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem OddKey.Realizes.no_reversal {k : OddKey} (h : k.Realizes P) :
    Symmetry.count P (-1)=0 ↔ k.unreflected := by
  rw [h.profile.reflections]
  cases k with
  | family k =>
    cases k <;> simp only [signedCounts,FamilyKey.rotations,unreflected,iff_false] <;>
      (try split_ifs) <;> first | omega | norm_num
  | exception i =>
    have ht : ∀ i : Fin 117, (sporadicStats.get (i.cast sporadicStats_length.symm)).2=0 ↔
        i.val ∈ ([0,1,6,26,65,68] : List ℕ) := by decide +kernel
    exact ht i

/-- Classes of prescribed signed symmetry orders, indexed by the number
of positive and negative permutations. -/
theorem odd_order_signed_count (hn : 2≤N) (p : ℕ × ℕ) :
    (signedTypes orderType N p).ncard = familyPart false N p + extraPart false N p :=
  signedTypes_ncard false orderType
    (fun hp hq => orderType_eq.trans (odd_order_type_iff hp hq)) hn p

theorem odd_parallel_signed_count (hn : 2≤N) (p : ℕ × ℕ) :
    (signedTypes parallelType N p).ncard = familyPart true N p + extraPart true N p :=
  signedTypes_ncard true parallelType
    (fun hp hq => parallelType_eq.trans (odd_parallel_type_iff hp hq)) hn p

theorem odd_chord_signed_count (hn : 2≤N) (p : ℕ × ℕ) :
    (signedTypes chordType N p).ncard = familyPart true N p + extraPart true N p :=
  signedTypes_ncard true chordType
    (fun hp hq => chordType_eq.trans (odd_chord_type_iff hp hq)) hn p

theorem large_signed_counts (hn : 25≤N) (p : ℕ × ℕ) :
    (signedTypes orderType N p).ncard = familyPart false N p ∧
    (signedTypes parallelType N p).ncard = familyPart true N p ∧
    (signedTypes chordType N p).ncard = familyPart true N p := by
  have hh : 2≤N := by omega
  rw [odd_order_signed_count hh,odd_parallel_signed_count hh,odd_chord_signed_count hh,
    extraPart_zero false hn,extraPart_zero true hn,add_zero,add_zero]
  exact ⟨rfl,rfl,rfl⟩

end Directions.Critical
