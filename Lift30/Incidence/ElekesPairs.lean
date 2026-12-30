/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.Coordinates.Mantle27LiteralSlopes

/-!
# Disjoint collinear triples and their pairwise conics
-/

@[expose] public section
noncomputable section
namespace Directions.BandGap.Lift

open Finset Complex
open scoped Classical

variable {P A B : Finset ℂ}

def LineTriple (A : Finset ℂ) : Prop := A.card = 3 ∧ Collinear ℝ (A : Set ℂ)

theorem not_general_triple (h : ¬General P) : ∃ A ⊆ P, LineTriple A := by
  unfold General at h
  push Not at h
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,h⟩ := h
  refine ⟨{x,y,z},insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)),
    card_eq_three.mpr ⟨x,y,z,hxy,hxz,hyz,rfl⟩,?_⟩
  simpa only [coe_insert,coe_singleton] using h

theorem LineTriple.line (ha : LineTriple A) :
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ z ∈ A, a*z.re+b*z.im+c = 0 := by
  obtain ⟨hc,h⟩ := ha
  obtain ⟨p,q,r,hpq,hpr,_,rfl⟩ := card_eq_three.mp hc
  rw [coe_insert,coe_insert,coe_singleton,collinear_iff_turn hpq hpr] at h
  refine ⟨p.im-q.im,q.re-p.re,det p q,?_,?_⟩
  · by_contra! he
    exact hpq (Complex.ext (sub_eq_zero.mp he.2).symm (sub_eq_zero.mp he.1))
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  simp only [turn,det,sub_re,sub_im] at h ⊢
  rcases hz with rfl|rfl|rfl
  · ring
  · ring
  linear_combination h

theorem LineTriple.onConic (ha : LineTriple A) (hb : LineTriple B) :
    OnConic (A ∪ B) := by
  obtain ⟨a,b,c,h,hA⟩ := ha.line
  obtain ⟨d,e,f,k,hB⟩ := hb.line
  refine ⟨a*d,a*e+b*d,b*e,a*f+c*d,b*f+c*e,c*f,?_,?_⟩
  · by_contra! hx
    obtain ⟨had,hae,hbe,_⟩ := hx
    by_cases ha : a = 0
    · have hb' := h.resolve_left (not_not.mpr ha)
      have he := (mul_eq_zero.mp hbe).resolve_left hb'
      have hd := k.resolve_right (not_not.mpr he)
      exact mul_ne_zero hb' hd (by simpa [ha] using hae)
    have hd := (mul_eq_zero.mp had).resolve_left ha
    have he := k.resolve_left (not_not.mpr hd)
    exact mul_ne_zero ha he (by simpa [hd] using hae)
  intro z hz
  have hz' : (a*z.re+b*z.im+c)*(d*z.re+e*z.im+f) = 0 :=
    mul_eq_zero.mpr ((mem_union.mp hz).imp (hA z) (hB z))
  linear_combination hz'

theorem LineTriple.six (ha : LineTriple A) (hb : LineTriple B) (hd : Disjoint A B) :
    (A ∪ B).card = 6 ∧ OnConic (A ∪ B) :=
  ⟨by rw [card_union_of_disjoint hd,ha.1,hb.1],ha.onConic hb⟩

def TriplePacking (P : Finset ℂ) (T : Finset (Finset ℂ)) : Prop :=
  (∀ A ∈ T, A ⊆ P ∧ LineTriple A) ∧ (T : Set (Finset ℂ)).PairwiseDisjoint id

theorem pack_triples (P : Finset ℂ) :
    ∃ T, TriplePacking P T ∧ ∃ A ⊆ P, General A ∧ P.card = 3*T.card + A.card := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases hg : General P
    · exact ⟨∅,by simp [TriplePacking],P,Subset.refl _,hg,by simp⟩
    obtain ⟨B,hB,hb⟩ := not_general_triple hg
    have hh := card_sdiff_add_card_eq_card hB
    rw [hb.1] at hh
    obtain ⟨T,⟨hT,hdis⟩,A,hA,ha,he⟩ :=
      ih (P \ B) ⟨sdiff_subset,fun h => by have := card_le_card h; omega⟩
    have hd (U) (hU : U ∈ T) : Disjoint B U := by
      exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp ((hT _ hU).1 hy)).2 hx
    have hn : B ∉ T := by
      intro ht
      have : B = ∅ := disjoint_self.mp (hd B ht)
      have hc := hb.1
      simp [this] at hc
    refine ⟨insert B T,⟨?_,?_⟩,A,hA.trans sdiff_subset,ha,?_⟩
    · intro U hu
      rcases mem_insert.mp hu with rfl|hu
      · exact ⟨hB,hb⟩
      exact ⟨(hT _ hu).1.trans sdiff_subset,(hT _ hu).2⟩
    · intro U hu V hv huv
      change U ∈ insert B T at hu
      change V ∈ insert B T at hv
      rcases mem_insert.mp hu with rfl|hu' <;> rcases mem_insert.mp hv with rfl|hv'
      · exact (huv rfl).elim
      · exact hd _ hv'
      · exact (hd _ hu').symm
      exact hdis hu' hv' huv
    rw [card_insert_of_notMem hn]
    omega

end Directions.BandGap.Lift

