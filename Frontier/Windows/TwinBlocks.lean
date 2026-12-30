/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.TwinMass
public import Frontier.Windows.TwinDrift

/-!
# A complete bipartite block of exchanges for a two-speed process
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*} {P : Flow Ω} {ω : Ω} {i j k x y : ℤ}
  {N T K m C : ℕ}

theorem exchange_of_order (hd : P.Travelling ω) (hs : P.Single ω)
    (hi : i ∈ Tail.axis T) (hj : j ∈ Tail.axis T)
    (hv : P.speed ω j < P.speed ω i) (h : i < j)
    (hr : P.rank ω T j ≤ P.rank ω T i) : (i,j) ∈ P.exchanges ω T T := by
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hv.ne',?_⟩
  change P.contact ω i j ∈ Tail.axis T
  rw [hs.agree i j]
  have h₀ := (hd.before hs hv 0).mp (by simpa only [P.initial] using h)
  have hT := mt (hd.before hs hv T).mpr (not_lt.mpr hr)
  exact mem_Icc.mpr (by omega)

def toLeft (n : ℕ) : ℤ := -(n:ℤ)
def toRight (n : ℕ) : ℤ := n

theorem exchange_block (hd : P.Travelling ω) (hs : P.Single ω)
    (he : P.Separated ω) (h₂ : ¬P.Three ω) (hv : P.speed ω y < P.speed ω x)
    (hx : x ∈ Tail.axis m) (hy : y ∈ Tail.axis m) (hm : 4*m ≤ T)
    (hg : P.rank ω T y + 8*(m:ℤ) + 1 < P.rank ω T x) :
    bandAt toLeft (P.speed ω) (P.speed ω x) 3 m ×ˢ
        bandAt toLeft (P.speed ω) (P.speed ω y) 1 m ⊆ P.exchanges ω T T ∨
      bandAt toRight (P.speed ω) (P.speed ω x) 1 m ×ˢ
        bandAt toRight (P.speed ω) (P.speed ω y) 3 m ⊆ P.exchanges ω T T := by
  obtain ⟨k,hk,h₁,h₃⟩ := rank_outside P ω T hg
  have hk' : ¬ (-(↑(4*m:ℕ):ℤ) ≤ k ∧ k ≤ (↑(4*m:ℕ):ℤ)) := mt mem_Icc.mpr hk
  have hx' := mem_Icc.mp hx
  have hy' := mem_Icc.mp hy
  by_cases ha : P.speed ω k = P.speed ω x
  · have hl : k ≤ x := by
      by_contra! hh
      have ht := he.ranks ha.symm hh.le T
      exact hh.ne ((P.bij ω T).1 (ht.antisymm h₃))
    left
    rintro ⟨i,j⟩ hp
    obtain ⟨hi,hj⟩ := mem_product.mp hp
    obtain ⟨hi',r,hr,hr',rfl⟩ := mem_bandAt hi
    obtain ⟨hj',s,hs',hs'',rfl⟩ := mem_bandAt hj
    unfold toLeft at hi' hj' ⊢
    exact exchange_of_order hd hs (mem_Icc.mpr (by omega)) (mem_Icc.mpr (by omega))
      (by rwa [hi',hj']) (by omega)
      ((he.ranks hj' (by omega) _).trans
        (h₁.trans (he.ranks (ha.trans hi'.symm) (by omega) _)))
  have hb : P.speed ω k = P.speed ω y := by_contra fun hn => h₂ ⟨k,x,y,ha,hn,hv.ne'⟩
  have hl : y ≤ k := by
    by_contra! hh
    have ht := he.ranks hb hh.le T
    exact hh.ne ((P.bij ω T).1 (ht.antisymm h₁))
  right
  rintro ⟨i,j⟩ hp
  obtain ⟨hi,hj⟩ := mem_product.mp hp
  obtain ⟨hi',r,hr,hr',rfl⟩ := mem_bandAt hi
  obtain ⟨hj',s,hs',hs'',rfl⟩ := mem_bandAt hj
  unfold toRight at hi' hj' ⊢
  exact exchange_of_order hd hs (mem_Icc.mpr (by omega)) (mem_Icc.mpr (by omega))
    (by rwa [hi',hj']) (by omega)
    ((he.ranks (hj'.trans hb.symm) (by omega) _).trans
      (h₃.trans (he.ranks hi'.symm (by omega) _)))

end Flow

end Directions.BandGap.Lift.Rank.Wild
