module

public import Lift30.Background.Supports.StridePolygon

/-!
# Sharp direction ceiling forced by a run of consecutive vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Run

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}

theorem inherited (hs : R⊆S) :
    (lines S).card+R.card.choose 2 ≤ (lines R).card+S.card.choose 2 := by
  rw [card_lines,card_lines]
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases hs.eq_or_ssubset with rfl|ht
    · exact le_rfl
    obtain ⟨x,hx,he⟩ := ssubset_iff_exists_subset_erase.mp ht
    have hl := ih _ (erase_ssubset hx) he
    have h (T : Finset ℂ) (hy : x∉T)
        (hh : (codes T).card+R.card.choose 2≤(codes R).card+T.card.choose 2) :
        (codes (insert x T)).card+R.card.choose 2 ≤
          (codes R).card+(insert x T).card.choose 2 := by
      rw [codes_insert hy,card_insert_of_notMem hy,Nat.choose_succ_succ,
        Nat.choose_one_right,show Nat.succ 1=2 from rfl]
      have := card_union_le (codes T) (T.image (fan x))
      have := card_image_le (s:=T) (f:=fan x)
      omega
    simpa only [insert_erase hx] using h (S.erase x) (by simp) hl

theorem arc_bound (ht : 2≤t) (hl : t≤N) (hg : IsPrimitiveRoot g N) :
    (lines (arc g t)).card≤2*t-3 := by
  have hp : 0<N := by omega
  have hi : ∀ i∈range t, i<N := fun _ hi => (mem_range.mp hi).trans_le hl
  rw [card_lines,←prod_card,arc,lift hp hg hi,interval ht]
  exact card_image_le.trans (by rw [Nat.card_Icc];omega)

theorem ceiling (ht : 2≤t) (ht' : t≤N) (hg : IsPrimitiveRoot g N)
    (ha : Has g N n m t) : m+(t-2).choose 2≤n.choose 2 := by
  obtain ⟨S,-,hs,hc,hm⟩ := ha
  have hl := inherited hs
  rw [hm,hc,size_arc hg ht',loss ht] at hl
  have := arc_bound ht ht' hg
  omega

theorem high_iff (ht : 2≤t) (hn : t≤n) (hl : 2*n≤m+3)
    (hN : limit n t≤N) (hg : IsPrimitiveRoot g N) :
    Has g N n m t ↔ m+(t-2).choose 2≤n.choose 2 :=
  ⟨ceiling ht (by have := limit_lower n t;omega) hg,fun h => realize ht hn hl h hN hg⟩

end Turn.Run

end Directions
