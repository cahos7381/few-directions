/-
Few Directions Project. Apache-2.0.
-/
module

public import CotTrio.Distinct

/-!
# All 22 real values with exactly three rational cotangent representations
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cotangent
open Chord Polar

variable {p x y z w t u v : ℂ} {V : Finset ℂ} {m h n j : ℕ}

variable {c : ℝ} {q : ℚ × ℚ}

namespace Trio

def Table.values (D : Table h) : Finset ℝ := (primitiveRoots h ℂ).image D.number

theorem Table.mem (D : Table h) :
    c∈D.values ↔ ∃ w : ℂ, IsPrimitiveRoot w h ∧ D.number w=c := by
  simp only [values,mem_image,mem_primitiveRoots D.pos]

theorem Table.size (D : Table h)
    (hi : ∀ {w u : ℂ}, IsPrimitiveRoot w h → IsPrimitiveRoot u h →
      D.number w=D.number u → w=u) : D.values.card=h.totient := by
  unfold values
  rw [card_image_of_injOn, (Apex.edge_root D.pos).card_primitiveRoots]
  intro w hw u hu
  exact hi ((mem_primitiveRoots D.pos).mp hw) ((mem_primitiveRoots D.pos).mp hu)

theorem Table.disjoint (D : Table h) (E : Table n)
    (hi : ∀ {w u : ℂ}, IsPrimitiveRoot w h → IsPrimitiveRoot u n →
      D.number w≠E.number u) : Disjoint D.values E.values := by
  apply disjoint_left.mpr
  intro c hc hc'
  obtain ⟨w,hw,e⟩ := D.mem.mp hc
  obtain ⟨u,hu,f⟩ := E.mem.mp hc'
  exact hi hw hu (e.trans f.symm)

/-- Reading the three unordered endpoint pairs gives exactly the sorted arguments. -/
theorem Table.read (D : Table h) (hw : IsPrimitiveRoot w h) (he : D.equal w)
    (hq : admissible q) : q∈solutions (D.number w) ↔ mark q∈D.pattern w := by
  rw [read_table hq,(D.exact_table hw he).2,mem_coe]

theorem read_A (hw : IsPrimitiveRoot w 18) (hq : admissible q) :
    q∈solutions (A.number w) ↔
    mark q={w,w^16} ∨ mark q={w^2,w^8} ∨ mark q={w^3,w^4} := by
  rw [A.read hw (equal_A hw) hq]
  simp only [Table.pattern,edge,A,pow_one,mem_insert,mem_singleton]

theorem read_B (hw : IsPrimitiveRoot w 30) (hq : admissible q) :
    q∈solutions (B.number w) ↔
    mark q={w,w^28} ∨ mark q={w^2,w^14} ∨ mark q={w^3,w^5} := by
  rw [B.read hw (equal_B hw) hq]
  simp only [Table.pattern,edge,B,pow_one,mem_insert,mem_singleton]

theorem read_C (hw : IsPrimitiveRoot w 30) (hq : admissible q) :
    q∈solutions (C.number w) ↔
    mark q={w^4,w^5} ∨ mark q={w^2,w^21} ∨ mark q={w^3,w^8} := by
  rw [C.read hw (equal_C hw) hq]
  simp only [Table.pattern,edge,C,mem_insert,mem_singleton]

end Trio

open Trio

/-- All nonzero numbers with exactly three representations. -/
def triples : Finset ℝ := A.values ∪ B.values ∪ C.values

theorem triples_card : triples.card=22 := by
  have h₁ := A.disjoint B (fun hw hu => disjoint_A hw B hu (equal_B hu))
  have h₂ := A.disjoint C (fun hw hu => disjoint_A hw C hu (equal_C hu))
  have h₃ := B.disjoint C disjoint_BC
  rw [triples,card_union_of_disjoint (disjoint_union_left.mpr ⟨h₂,h₃⟩),
    card_union_of_disjoint h₁,A.size inject_A,B.size inject_B,C.size inject_C]
  decide

theorem three_iff : (solutions c).ncard=3 ↔ c∈triples := by
  constructor
  · intro he
    have hc : c≠0 := by
      rintro rfl
      rw [infinite_zero.ncard] at he
      contradiction
    have hd : ¬(c=2 ∨ c= -2) := fun h => (by decide : 3≠4) (he.symm.trans ((four_iff hc).mpr h))
    have ht := witness_of_three hc (fun h => hd (.inl h)) (fun h => hd (.inr h)) he.ge
    rw [triples,mem_union,mem_union]
    rcases ht with ⟨w,hw,ht⟩|⟨w,hw,ht⟩|⟨w,hw,ht⟩
    · refine .inl (.inl (A.mem.mpr ⟨w,hw,(A.from_chord hw hc ?_).symm⟩))
      simpa only [A,pow_one] using ht
    · refine .inl (.inr (B.mem.mpr ⟨w,hw,(B.from_chord hw hc ?_).symm⟩))
      simpa only [B,pow_one] using ht
    exact .inr (C.mem.mpr ⟨w,hw,(C.from_chord hw hc ht).symm⟩)
  rw [triples,mem_union,mem_union,A.mem,B.mem,C.mem]
  rintro ((⟨w,hw,rfl⟩|⟨w,hw,rfl⟩)|⟨w,hw,rfl⟩)
  · exact (A.exact_table hw (equal_A hw)).1
  · exact (B.exact_table hw (equal_B hw)).1
  exact (C.exact_table hw (equal_C hw)).1

theorem count_three : {c : ℝ | (solutions c).ncard=3}.ncard=22 := by
  rw [show {c : ℝ | (solutions c).ncard=3}=(triples : Set ℝ) by ext;exact three_iff,
    Set.ncard_coe_finset,triples_card]

theorem at_least_three (hc : c≠0) :
    3 ≤ (solutions c).ncard ↔ c∈triples ∨ c=2 ∨ c= -2 := by
  rw [← three_iff, ← four_iff hc]
  have := (at_most_four hc).1
  omega

end Cotangent

