/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Torus.ExpandHamming

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace Expand
open Real
variable {A B : Finset ℂ} {H : AddSubgroup ℂ} {r e : ℕ}
variable {ι : Type*} {v : ι → ℂ} {x t u : ℂ}

section Rows

variable [Fintype ι]

/-- An elementary descending-layer bound. Once strictly higher rows are specified,
the current row must lie in a small Hamming ball. -/
theorem row_count (U : Finset (Fin n × ι → Bool))
    (h : ∀ f ∈ U, ∀ g ∈ U, ∀ j : Fin n, (∀ i : Fin n, j < i → row f i = row g i) →
      32*hamming (row f j) (row g j) ≤ Fintype.card ι)
    (m : ℕ) (hm : m ≤ n)
    (hh : ∀ f ∈ U, ∀ g ∈ U, ∀ i : Fin n, m ≤ i.val → row f i = row g i) :
    U.card ≤ (Nat.sqrt (2^Fintype.card ι))^m := by
  induction m generalizing U with
  | zero =>
    rw [pow_zero]
    apply card_le_one.mpr
    intro f hf g hg
    funext a
    exact congrFun (hh f hf g hg a.1 (Nat.zero_le _)) a.2
  | succ m ih =>
    let j : Fin n := ⟨m,hm⟩
    let T := U.image fun f => row f j
    have ht : T.card ≤ Nat.sqrt (2^Fintype.card ι) := by
      rw [Nat.le_sqrt, ←sq]
      apply close_card
      intro x hx y hy
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
      exact h f hf g hg j (fun i hi => hh f hf g hg i hi)
    rw [pow_succ]
    refine le_trans ?_ (Nat.mul_le_mul_left _ ht)
    apply card_le_mul_card_image_of_maps_to (f:=fun f => row f j)
      (fun _ hu => mem_image_of_mem _ hu)
    intro b _
    apply ih _ _ (by omega)
    · intro f hf g hg i hi
      obtain ⟨hf,ef⟩ := mem_filter.mp hf
      obtain ⟨hg,eg⟩ := mem_filter.mp hg
      by_cases he : m = i.val
      · rw [show i = j from Fin.ext he.symm]
        exact ef.trans eg.symm
      exact hh f hf g hg i (by omega)
    · intro f hf g hg
      exact h f (mem_filter.mp hf).1 g (mem_filter.mp hg).1

/-- Total size of a family satisfying the descending row constraint. -/
theorem count (U : Finset (Fin n × ι → Bool))
    (h : ∀ f ∈ U, ∀ g ∈ U, ∀ j : Fin n, (∀ i : Fin n, j < i → row f i = row g i) →
      32*hamming (row f j) (row g j) ≤ Fintype.card ι) :
    U.card^2 ≤ 2^Fintype.card (Fin n × ι) := by
  have ht := row_count U h n (le_refl _) (by intros; omega)
  refine (Nat.pow_le_pow_left ht 2).trans ?_
  rw [←pow_mul, mul_comm n, pow_mul, sq (Nat.sqrt _), Fintype.card_prod,
    Fintype.card_fin, mul_comm n,pow_mul]
  exact Nat.pow_le_pow_left (Nat.sqrt_le _) _

end Rows

theorem fibre (he : Expansion q u) (n : ℕ) (x : ℂ) :
    ((univ.filter fun f : Index d n → Bool =>
      encode (vector q u) f = x).card)^2 ≤ 2^Fintype.card (Index d n) := by
  apply count
  intro f hf g hg j hh
  rw [show Fintype.card (Axis d n) = n^d by simp [Axis]]
  exact close he ((mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm) j hh

end Expand

end ComplexGap


end Directions.Critical
