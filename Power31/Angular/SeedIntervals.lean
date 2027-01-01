/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.ShellMesh

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

variable {T : Table} {g : ℕ → ℝ} {a n b m i j w J : ℕ}
  {r K θ α β W δ L U : ℝ}

theorem share_interval (hn : 0 < n) (h : Inside a n b m) (ht : β*n ≤ m)
    (hb : ∀ i ∈ bar b m, L ≤ g i ∧ g i ≤ U) :
    β ≤ share a n g L U := by
  unfold share mass
  rw [le_div_iff₀ (by positivity)]
  refine ht.trans ?_
  have hh : bar b m ⊆ (bar a n).filter (band g L U) :=
    fun i hi => mem_filter.mpr ⟨h.sub hi,hb i hi⟩
  unfold hits
  exact Nat.cast_le.mpr ((bar_size b m).ge.trans (card_le_card hh))

theorem Table.Fine.strict_span (hf : T.Fine a n δ) (h : Inside a n b m) (ht : δ*n < m) :
    T.f b < T.f (b+m) := by
  by_contra! hu
  have hs : bar b m ⊆ (bar a n).filter (fun i => T.f i = T.f b) := by
    intro i hi
    exact mem_filter.mpr ⟨h.sub hi,le_antisymm ((T.mono (mem_bar.mp hi).2.le).trans hu)
      (T.mono (mem_bar.mp hi).1)⟩
  have hh : (m:ℝ) ≤ hits (fun i => T.f i = T.f b) a n :=
    Nat.cast_le.mpr ((bar_size b m).ge.trans (card_le_card hs))
  exact ht.not_ge (hh.trans (hf _))

/-- The short central core lies on the left, the outer mesh on the right. -/
theorem seed_right (h : Transfers T a n K θ)
    (hK : 0 ≤ K) (ha : θ ≤ β) (hb : β ≤ α) (hj : K < J*α)
    (hn : 0 < n) (hi : a ≤ i) (hu : i+3*w ≤ a+n)
    (hw : w = (2*J+1)*m) (hα : α*n ≤ w) (hβ : β*n ≤ m)
    (hr : T.f i < T.f (i+w)) (hh : T.f (i+w)-T.f i ≤ T.f (i+2*w)-T.f (i+w))
    (hW : T.f (i+3*w)-T.f (i+w) ≤ W) :
    Seed T a n β W := by
  let p := i+2*w
  let z := T.f (i+w)
  let g := fun k => T.f k-z
  let d := fun t => g (p+t*m)
  have hz : p + (2*J+1)*m = i+3*w := by dsimp [p];omega
  have ht : ∀ t ≤ 2*J+1, p+t*m ≤ i+3*w := by
    intro t ht
    rw [←hz]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right m ht) p
  apply h.mesh (d:=d) (Axis.forward T z) hK (sub_pos.mpr hr) ha hb hj
  · refine share_interval (b:=i) hn ⟨hi,by omega⟩ hα ?_
    intro k hk
    obtain ⟨hl,hu⟩ := mem_bar.mp hk
    unfold z
    constructor <;> linarith only [T.mono hl,T.mono hu.le]
  · simpa [d,g,z,p] using hh
  · intro t h'
    unfold d g z
    exact (sub_le_sub (T.mono (ht t h')) le_rfl).trans hW
  · intro t h'
    have he : p+(t+1)*m=p+t*m+m := by rw [Nat.succ_mul,←Nat.add_assoc]
    have hl : a ≤ p+t*m := by unfold p;omega
    refine share_interval hn (show Inside a n (p+t*m) m from
      ⟨hl,by rw [←he];exact (ht _ h').trans hu⟩) hβ ?_
    intro k hk
    obtain ⟨hl',hr'⟩ := mem_bar.mp hk
    unfold d g
    rw [he]
    exact ⟨sub_le_sub (T.mono hl') le_rfl,sub_le_sub (T.mono hr'.le) le_rfl⟩
  exact ⟨i+3*w,by omega,hu,by unfold d g;rw [hz]⟩

/-- The reflected version uses a decreasing sequence of rank endpoints. -/
theorem seed_left (h : Transfers T a n K θ)
    (hK : 0 ≤ K) (ha : θ ≤ β) (hb : β ≤ α) (hj : K < J*α)
    (hn : 0 < n) (hi : a ≤ i) (hu : i+3*w ≤ a+n)
    (hw : w = (2*J+1)*m) (hα : α*n ≤ w) (hβ : β*n ≤ m)
    (hr : T.f (i+2*w) < T.f (i+3*w))
    (hh : T.f (i+3*w)-T.f (i+2*w) ≤ T.f (i+2*w)-T.f (i+w))
    (hW : T.f (i+2*w)-T.f i ≤ W) :
    Seed T a n β W := by
  let p := i+w
  let z := T.f (i+2*w)
  let g := fun k => z-T.f k
  let d := fun t => g (p-t*m)
  have hz : p - (2*J+1)*m = i := by dsimp [p];omega
  have ht : ∀ t ≤ 2*J+1, t*m ≤ w := by
    intro t ht
    rw [hw]
    exact Nat.mul_le_mul_right m ht
  apply h.mesh (d:=d) (Axis.reverse T z) hK (sub_pos.mpr hr) ha hb hj
  · refine share_interval (b:=i+2*w) hn ⟨by omega,by omega⟩ hα ?_
    intro k hk
    obtain ⟨hl,hu⟩ := mem_bar.mp hk
    unfold z
    rw [show i+2*w+w=i+3*w by omega] at hu
    constructor <;> linarith only [T.mono hl,T.mono hu.le]
  · simpa [d,g,z,p] using hh
  · intro t h'
    have hv : i ≤ p-t*m := by have := ht _ h';unfold p;omega
    unfold d g z
    exact (sub_le_sub le_rfl (T.mono hv)).trans hW
  · intro t h'
    have hv := ht (t+1) h'
    have he : p-(t+1)*m+m=p-t*m := by rw [Nat.succ_mul] at hv ⊢;unfold p;omega
    refine share_interval hn (show Inside a n (p-(t+1)*m) m from
      ⟨by unfold p;omega,by rw [he];unfold p;omega⟩) hβ ?_
    intro k hk
    obtain ⟨hl',hr'⟩ := mem_bar.mp hk
    rw [he] at hr'
    unfold d g
    exact ⟨sub_le_sub le_rfl (T.mono hr'.le),sub_le_sub le_rfl (T.mono hl')⟩
  exact ⟨i,hi,by omega,by unfold d g;rw [hz]⟩

end Directions.BandGap.Lift.Polar
