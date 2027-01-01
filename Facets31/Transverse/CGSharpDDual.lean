/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Transverse.CGSharpD

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.SharpD

/-! Finite duality for a simplex of translations, including a prescribed
exterior budget. The multiplier is inverted when passing between the
two formulations. -/

open scoped Pointwise
open IntermediateField Real

variable {q : ℂ} {d k e : ℕ} {v : Fin d → ℂ} {A B : Finset ℂ}

def hull (A : Finset ℂ) (q : ℂ) (v : Fin d → ℂ) :=
  A.image (q*·) ∪ (A+steps v)

def joint (A : Finset ℂ) (q : ℂ) (v : Fin d → ℂ) :=
  (hull A q v).card-A.card

theorem mem_hull {z : ℂ} : z∈hull A q v ↔ (∃ x∈A, q*x=z) ∨
    ∃ x∈A, ∃ b∈steps v, x+b=z := by
  rw [hull,mem_union,mem_image,Finset.mem_add]

theorem subset_hull (A : Finset ℂ) (q : ℂ) (v : Fin d → ℂ) : A⊆hull A q v :=
  fun x hx => mem_hull.mpr (Or.inr ⟨x,hx,0,mem_insert_self ..,add_zero _⟩)

theorem hull_card (A : Finset ℂ) (q : ℂ) (v : Fin d → ℂ) :
    (hull A q v).card=A.card+joint A q v :=
  (Nat.add_sub_of_le (card_le_card (subset_hull ..))).symm

theorem hull_sub : hull A q v ⊆ B ↔ ∀ x∈A, q*x∈B ∧ ∀ b∈steps v, x+b∈B := by
  constructor
  · exact fun h x hx => ⟨h (mem_hull.mpr (Or.inl ⟨x,hx,rfl⟩)),fun b hb =>
      h (mem_hull.mpr (Or.inr ⟨x,hx,b,hb,rfl⟩))⟩
  intro h z hz
  rcases mem_hull.mp hz with ⟨x,hx,rfl⟩|⟨x,hx,b,hb,rfl⟩
  · exact (h x hx).1
  exact (h x hx).2 b hb

theorem good_hull (hq : q≠0) (h : hull A q v ⊆ B) :
    A.card≤(good B q⁻¹ v).card := by
  apply card_le_card_of_injOn (q*·) _ (mul_right_injective₀ hq).injOn
  intro x hx
  obtain ⟨h₁,h₂⟩ := hull_sub.mp h x hx
  exact mem_filter.mpr ⟨h₁,by simpa [inv_mul_cancel_left₀ hq] using h₂⟩

theorem enlarge (hq : q≠0) (h : A.card+joint A q v≤k) :
    ∃ B : Finset ℂ, A⊆B ∧ B.card=k ∧ A.card+(missed B q⁻¹ v).card ≤ k := by
  rw [←hull_card] at h
  obtain ⟨B,hB,hc⟩ := Infinite.exists_superset_card_eq _ k h
  refine ⟨B,(subset_hull ..).trans hB,hc,?_⟩
  have he := good_hull hq hB
  have ht := total B q⁻¹ v
  omega

theorem shrink (hq : q≠0) (h : k+(missed B q⁻¹ v).card≤B.card) :
    ∃ A : Finset ℂ, A.card=k ∧ k+joint A q v ≤ B.card := by
  have ht := total B q⁻¹ v
  obtain ⟨U,hU,hc⟩ := exists_subset_card_eq (by omega : k≤(good B q⁻¹ v).card)
  let A := U.image (q⁻¹*·)
  have ha : A.card=k :=
    (card_image_of_injective _ (mul_right_injective₀ (inv_ne_zero hq))).trans hc
  have he : hull A q v ⊆ B := by
    refine hull_sub.mpr fun z hz => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (hU hx)
    exact ⟨by simpa [mul_inv_cancel_left₀ hq] using h₁,h₂⟩
  refine ⟨A,ha,?_⟩
  have hh := card_le_card he
  rwa [hull_card,ha] at hh

theorem duality (hq : q≠0) (v : Fin d → ℂ) (k e : ℕ) :
    (∃ A : Finset ℂ, A.card=k ∧ joint A q v ≤ e) ↔
      ∃ B : Finset ℂ, B.card=k+e ∧ (missed B q⁻¹ v).card ≤ e := by
  constructor
  · rintro ⟨A,ha,he⟩
    obtain ⟨B,_,hb,h⟩ := enlarge (k:=k+e) hq (by rw [ha];exact Nat.add_le_add_left he _)
    exact ⟨B,hb,by omega⟩
  rintro ⟨B,hb,he⟩
  obtain ⟨A,ha,h⟩ := shrink (k:=k) hq (by rw [hb];exact Nat.add_le_add_left he _)
  exact ⟨A,ha,by omega⟩

theorem inv_field (q : ℂ) : ℚ⟮q⁻¹⟯=ℚ⟮q⟯ := by
  apply le_antisymm
  · exact adjoin_simple_le_iff.mpr (inv_mem (mem_adjoin_simple_self ..))
  exact adjoin_simple_le_iff.mpr (by simpa using inv_mem (mem_adjoin_simple_self ℚ q⁻¹))

theorem inverse (hs : Transcendental ℚ q) : Transcendental ℚ q⁻¹ :=
  fun h => hs (by simpa using h.inv)

theorem infinite (hs : Transcendental ℚ q) : Infinite q :=
  fun _ hn he => hs.pow hn (he.symm ▸ isAlgebraic_one)

theorem steps_card (v : Fin d → ℂ) : (steps v).card≤d+1 := by
  apply (card_insert_le ..).trans
  exact Nat.add_le_add_right (card_image_le.trans (by simp)) _

theorem hull_bound (A : Finset ℂ) (q : ℂ) (v : Fin d → ℂ) :
    (hull A q v).card≤(d+2)*A.card := by
  apply (card_union_le ..).trans
  have he := Nat.mul_le_mul_left A.card (steps_card v)
  apply (Nat.add_le_add card_image_le (Finset.card_add_le.trans he)).trans
  exact le_of_eq (by ring)

theorem adjust {W : Finset ℂ} (hw : W.card≤A.card) (q : ℂ) (v : Fin d → ℂ) :
    ∃ B : Finset ℂ, W⊆B ∧ B.card=A.card ∧ joint B q v≤joint A q v+(d+2)*W.card := by
  obtain ⟨U,hU,hc⟩ := exists_subset_card_eq
    (show A.card-W.card≤(A \ W).card from le_card_sdiff ..)
  let B := U∪W
  have hd : Disjoint U W := disjoint_left.mpr fun _ hx => (mem_sdiff.mp (hU hx)).2
  have hb : B.card=A.card := (card_union_of_disjoint hd).trans (by
    rw [hc,Nat.sub_add_cancel hw])
  have he : hull B q v ⊆ hull A q v ∪ hull W q v := by
    refine hull_sub.mpr fun x hx => ?_
    rcases mem_union.mp hx with hx|hx
    · exact hull_sub.mp (show hull A q v ⊆ _ from subset_union_left) x (mem_sdiff.mp (hU hx)).1
    exact hull_sub.mp (show hull W q v ⊆ _ from subset_union_right) x hx
  have ht := (card_le_card he).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (hull_bound W q v) _))
  rw [hull_card,hull_card,hb] at ht
  exact ⟨B,subset_union_right,hb,by omega⟩

end Directions.Critical.ComplexGap.SharpD
