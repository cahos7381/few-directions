/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.CGMain

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

/-! Interpret a complex number as an ordinary Euclidean plane point.
Each map x ↦ qx+b rotates and dilates, then translates. Count points
for which at least one of a family of images leaves the original set. -/

def exits (A : Finset ℂ) (q : ℂ) (B : Finset ℂ) :=
  A.filter (fun x => ∃ b∈B, q*x+b ∉ A)

def SimilarityGap : Prop := ∃ C : ℝ, 0<C ∧ ∀ (A B : Finset ℂ) (q : ℂ),
  2≤B.card → 1<‖q‖ → (A.card:ℝ) ≤ C * (exits A q B).card * cost A.card B.card

def PairGap : Prop := ∃ C : ℝ, 0<C ∧ ∀ (A : Finset ℂ) (q : ℂ), 1<‖q‖ →
  (A.card:ℝ) ≤ C * (A.filter fun x => q*x ∉ A ∨ q*x+1 ∉ A).card * (1+Real.log (1+A.card:ℝ))

variable {A B : Finset ℂ} {q : ℂ}

def similarities (B : Finset ℂ) (q : ℂ) := insert ((1,0) : Chart) (B.image fun b => (q,b))

theorem exits_near {b : ℂ} (hb : b∈B) (hq : q≠0) :
    Near A (exits A q B).card (fun x => q*x+b) := by
  refine ⟨fun _ _ he => mul_left_cancel₀ hq (add_right_cancel he),?_⟩
  apply le_trans _ (card_image_le (s:=exits A q B) (f:=fun x => q*x+b))
  apply card_le_card
  intro z hz
  obtain ⟨hz,hu⟩ := mem_sdiff.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,b,hb,hu⟩)

theorem many_similarities (B : Finset ℂ) (q : ℂ) : B.card ≤ (similarities B q).card := by
  apply card_le_card_of_injOn (fun b => (q,b))
  · exact fun _ hb => mem_insert_of_mem (mem_image_of_mem _ hb)
  exact fun _ _ _ _ he => (Prod.mk.inj he).2

theorem active_similarities (hb : 2≤B.card) (hq : 1<‖q‖) : Active (similarities B q) := by
  obtain ⟨u,hu,v,hv,hn⟩ := one_lt_card.mp hb
  have h₁ : (q,u) ∈ similarities B q := mem_insert_of_mem (mem_image_of_mem _ hu)
  have h₂ : (q,v) ∈ similarities B q := mem_insert_of_mem (mem_image_of_mem _ hv)
  refine ⟨?_,mem_insert_self _ _,⟨_,h₁,expanding hq⟩,⟨_,h₁,_,h₂,?_⟩⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl | h
    · exact one_ne_zero
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    exact nonzero hq
  · change (q-1)*v - (q-1)*u ≠ 0
    rw [←mul_sub]
    exact mul_ne_zero (sub_ne_zero.mpr (expanding hq).ne_one) (sub_ne_zero.mpr hn.symm)

theorem similarity_of_affine (h : AffineGap) : SimilarityGap := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun A B q hb hq => ?_⟩
  have he (z : Chart) (hz : z∈similarities B q) : Near A (exits A q B).card (act z) := by
    rcases mem_insert.mp hz with rfl | ht
    · rw [show act (1,0) = id from by funext x;simp [act]]
      exact (Near.refl A).mono (Nat.zero_le (exits A q B).card)
    obtain ⟨b,hb',rfl⟩ := mem_image.mp ht
    exact exits_near hb' (nonzero hq)
  refine (h _ _ _ (active_similarities hb hq) he).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold cost
  apply add_le_add_right
  apply Real.log_le_log (by positivity)
  exact add_le_add_right (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Nat.cast_le.mpr (many_similarities B q))) _

end ComplexGap

end Directions.Critical
