module

public import Directions.Conic.ThirdBipartite

/-!
# Disjoint conic subsets covering all but a prescribed number of points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Third

variable {q v c o r a f : ℕ} {P V : Finset ℂ}

theorem step (hr : 0 < r) (he : r+a = o) (ha : v^2*o^2 ≤ c*a)
    (hi : v^2*q*r*f+c*q ≤ c*r+v^2*q*r) :
    v^2*q*o*(f+1)+c*q ≤ c*o+v^2*q*o := by
  have hl := Nat.mul_le_mul_left (v^2*o) (show r ≤ o by omega)
  apply Nat.le_of_mul_le_mul_left _ hr
  linarith only [Nat.mul_le_mul_left o hi,Nat.mul_le_mul_left q ha,
    Nat.mul_le_mul_left q hl,congrArg (c*q*·) he]

/-- The disjoint subsets cover all but fewer than q points of O. Keeping
the factor |O| in the bound lets us telescope during the recursion. -/
theorem extract {O : Finset ℂ} {m : ℕ} (hv : ∀ x ∈ V, Vertex V x) (hlv : 200 ≤ V.card)
    (hq : 0 < q) (ht : 2000*m^3 ≤ V.card^3*q)
    (hm : (crossCodes V O).card ≤ m) (hh : q ≤ O.card) :
    ∃ F : Finset (Finset ℂ), (∀ A ∈ F, A ⊆ O ∧ OnConic A ∧
      V.card^2*q^2 ≤ 1000*m^3*A.card) ∧
      (F : Set (Finset ℂ)).PairwiseDisjoint id ∧ (O \ F.biUnion id).card < q ∧
      V.card^2*q*O.card*F.card+1000*m^3*q ≤
        1000*m^3*O.card+V.card^2*q*O.card := by
  have h₁ : 0 < V.card := by omega
  obtain ⟨A,ha,he,hc⟩ := observer hv hlv hm (ht.trans (Nat.mul_le_mul_left _ hh))
  have h₂ := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh 2)).trans hc
  have h₃ : 0 < A.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at h₂
    exact (by positivity : 0 < V.card^2*q^2).not_ge h₂
  have h₄ := card_sdiff_add_card_eq_card ha
  by_cases hl : q ≤ (O \ A).card
  · obtain ⟨F,hF,hd,hb,hi⟩ := extract hv hlv hq ht
      ((card_le_card (cross_mono sdiff_subset)).trans hm) hl
    have had (B) (hB : B ∈ F) : Disjoint A B := disjoint_sdiff.mono_right (hF B hB).1
    have hn' : A ∉ F := by
      intro h
      have := had A h
      obtain ⟨x,hx⟩ := card_pos.mp h₃
      exact disjoint_left.mp this hx hx
    refine ⟨insert A F,?_,?_,?_,?_⟩
    · intro B hB
      rcases mem_insert.mp hB with rfl|hB
      · exact ⟨ha,he,h₂⟩
      exact ⟨(hF B hB).1.trans sdiff_subset,(hF B hB).2⟩
    · rw [coe_insert,Set.pairwiseDisjoint_insert_of_notMem (show A ∉ (F : Set (Finset ℂ)) from hn')]
      exact ⟨hd,had⟩
    · apply lt_of_le_of_lt (card_le_card _) hb
      rw [biUnion_insert]
      intro x hx
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,fun h => hx' (mem_union_left _ h)⟩,
        fun h => hx' (mem_union_right _ h)⟩
    rw [card_insert_of_notMem hn']
    exact step (hq.trans_le hl) h₄ hc hi
  refine ⟨{A},?_,?_,?_,?_⟩
  · simpa using And.intro ha (And.intro he h₂)
  · simp
  · simpa using Nat.lt_of_not_ge hl
  rw [card_singleton,mul_one]
  exact (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ hh)).trans_eq (add_comm ..)
termination_by O.card
decreasing_by omega

end Third

end Directions
