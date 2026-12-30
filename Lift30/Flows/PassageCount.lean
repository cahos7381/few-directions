/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.PassageMove

/-!
# Counting the partners of the particle at the origin
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Passage

open MeasureTheory Topology Function
open _root_.Lift30.Row

open Rank Average
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} 
  {F : Flow Ω} {P : Ω → Profile} {R : Ω → CrossingRow}
  {p : Profile} {r : CrossingRow}

variable {E : Type*} [NormedField E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
  {V : Ω → ℤ → E} {η : Ω → ProbabilityMeasure (ℝ × E)}
  {Q : ∀ x, (R x).Schedule} {c : ℕ → ℝ × E} {n : ℕ} {k : ℕ × ℕ}


omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] in
theorem count (h : Aligned p r) (q : r.Schedule) (v : ℤ → E) (N : ℕ)
    (hd : ∀ i, 0 ≠ i → |0-i| ≤ 2*|p.d.hit 0 i|+1) :
    (∑ j ∈ range N, entry q v c n k (p.d.rank j 0) j) =
    ∑ i ∈ _root_.Lift30.Row.axis (2*N),
      if occursAt p N i then pairHat c n k ((p.V 0,v 0),(p.V i,v i)) else 0 := by
  rw [← sum_filter]
  symm
  apply sum_of_injOn (fun i => (p.d.hit 0 i).toNat)
  · intro i hi j hj he
    obtain ⟨hi,hi',_⟩ := (mem_filter.mp hi).2
    obtain ⟨hj,hj',_⟩ := (mem_filter.mp hj).2
    exact p.matchings hi hj (by dsimp at he;omega)
  · intro i hi
    obtain ⟨_,_,ht⟩ := (mem_filter.mp hi).2
    exact mem_range.mpr (by dsimp;omega)
  · intro j hj hz
    apply entry_zero
    rintro ⟨a,b,hab,ha,hb⟩
    rw [h.rank] at ha
    obtain rfl : a = 0 := (p.d.bij j).1 ha
    rw [h.label] at hb
    have hh := hd b hab
    rw [hb,abs_of_nonneg (Int.natCast_nonneg _),abs_le] at hh
    have hj' := mem_range.mp hj
    apply hz
    refine ⟨b,mem_filter.mpr ⟨mem_Icc.mpr ?_,hab,by omega,by omega⟩,?_⟩
    · omega
    exact (congrArg Int.toNat hb).trans (Int.toNat_natCast j)
  intro i hi
  obtain ⟨hi,h₀,_⟩ := (mem_filter.mp hi).2
  have hs : Seen r (p.d.rank ((p.d.hit 0 i).toNat:ℤ) 0) ((p.d.hit 0 i).toNat:ℤ) 0 i :=
    ⟨hi,h.rank _ _,by rw [h.label,Int.toNat_of_nonneg h₀]⟩
  rw [entry_eq _ _ hs,CrossingRow.point,CrossingRow.point,h.v]

theorem Rows.sum_identity (h : Rows μ P R) (m : Population μ F P V η) :
    ∀ᵐ x ∂μ, ∀ N : ℕ, birkhoffSum F.follow.pos (record Q V c n k) N x =
      ∑ i ∈ _root_.Lift30.Row.axis (2*N), if occursAt (P x) N i then
        pairHat c n k (paint P V x 0,paint P V x i) else 0 := by
  obtain ⟨_,_,f⟩ := m.rows.represents
  filter_upwards [h.aligns,f.agrees,f.contact,h.record_follow (Q := Q) (c := c)
    (n := n) (k := k) m] with x hx ha hc he N
  have hd (i : ℤ) (hi : 0 ≠ i) : |0-i| ≤ 2*|(P x).d.hit 0 i|+1 :=
    Flow.swap_distance ((hc _ 0 i).mpr ⟨hi,rfl⟩)
  refine Eq.trans ?_ (count (c := c) (n := n) (k := k) hx (Q x) (V x) N hd)
  apply sum_congr rfl
  intro j _
  rw [← F.follow.nat_move,he,ha.1]

end Directions.BandGap.Lift.Passage
