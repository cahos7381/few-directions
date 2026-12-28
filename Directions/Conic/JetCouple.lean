module

public import Directions.Conic.JetInsert

/-!
# Every two individually admissible extensions coexist at small deficit
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Jet

open scoped Classical
open Wiring Corners Polynomial
variable {P A B V U : Finset ℂ} {x y z p q a b c : ℂ} {t u d h : ℝ}
  {m n k i j l r s : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}

theorem slack_up (hq : q∉P) (hh : grows P q) (hn : 1≤P.card) :
    slack (insert q P)=slack P-1 := by
  rw [slack,slack,card_lines,card_lines,hh.2,card_insert_of_notMem hq]
  omega

theorem hit_loss (hp : General P) (hq : q∉P) (hg : grows P q)
    (a : ℂ) : P.card ≤ (hits (insert a P) q).card+1 := by
  let T := P.filter (fun x => code (x-q) ≠ code (a-q))
  have hi : Set.InjOn (fun x => code (x-q)) ↑P :=
    fun x hx y hy he => ((grows_iff hp hq).mp hg y hy).2 x hx he
  have hs : T ⊆ hits (insert a P) q := by
    intro x hx
    obtain ⟨hx,hne⟩ := mem_filter.mp hx
    have h := (grows_iff hp hq).mp hg x hx
    refine mem_hits.mpr ⟨mem_insert_of_mem hx,codes_mono (subset_insert ..) h.1,?_⟩
    intro y hy he
    rcases mem_insert.mp hy with rfl | hy'
    · exact (hne he.symm).elim
    exact h.2 y hy' he
  have hb : (P \ T).card≤1 := by
    rw [card_le_one]
    intro x hx y hy
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
    apply hi hx hy
    have h (z : ℂ) (hz : z∈P) (hh : z∉T) : code (z-q)=code (a-q) :=
      by_contra fun e => hh (mem_filter.mpr ⟨hz,e⟩)
    exact (h x hx hx').trans (h y hy hy').symm
  rw [card_sdiff_of_subset (show T⊆P from filter_subset ..)] at hb
  have hh := card_le_card hs
  omega

theorem compatible (hp : General P) (ha : a∉P) (hq : q∉P)
    (hg : grows P a) (hk : grows P q) (hne : q≠a)
    (hn : 2≤P.card) (hl : 2*slack P≤P.card) : grows (insert a P) q := by
  apply threshold hg.1 (by simp [hne,hq])
  rw [slack_up ha hg (by omega)]
  have := hit_loss hp hq hk a
  omega

end Jet

end Directions
