module

public import Directions.Occupancy.Alternatives

/-!
# Elementary supporting triangles and restrictions of convex position
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {V P : Finset ℂ} {a b c p x y : ℂ}

theorem Vertex.of_subset (hv : Vertex P x) (hs : V ⊆ P) (hx : x ∈ V) : Vertex V x := by
  have h := convexHull_mono (𝕜 := ℝ) (coe_subset.mpr hs)
  exact ⟨subset_convexHull ℝ _ hx, fun _ hy _ hz he => hv.2 (h hy) (h hz) he⟩

theorem slope_turn (hx : p.re < x.re) (hy : p.re < y.re) :
    slope p x ≤ slope p y ↔ 0 ≤ turn p x y := by
  rw [slope_eq hx,slope_eq hy,div_le_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr hy),
    turn,det,sub_re,sub_im,sub_re,sub_im]
  constructor <;> intro h <;> linarith

namespace Moving

theorem three_points {p t u x : ℂ} {A B C : ℝ}
    (hp : p ∈ P) (ht : t ∈ P) (hu : u ∈ P) (hne : p ≠ x)
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hs : A+B+C = 1) (he : A • p + B • t + C • u = x) : ¬Vertex P x := by
  have hv := add_pos hb hc
  have hm : (B/(B+C)) • t + (C/(B+C)) • u ∈ convexHull ℝ (P : Set ℂ) :=
    (convex_convexHull ℝ _) (subset_convexHull ℝ _ ht) (subset_convexHull ℝ _ hu)
      (by positivity) (by positivity) (by rw [← add_div,div_self hv.ne'])
  intro h
  apply hne
  apply h.2 (subset_convexHull ℝ _ hp) hm
  refine ⟨A,B+C,ha,hv,by linarith,?_⟩
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hv.ne',mul_div_cancel₀ _ hv.ne',← add_assoc,he]

end Moving

namespace OpenConics

theorem triangle (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hne : a ≠ x)
    (h₁ : 0 < turn b c x) (h₂ : 0 < turn c a x) (h₃ : 0 < turn a b x) :
    ¬Vertex P x := by
  have hs : turn b c x + turn c a x + turn a b x = turn a b c := by
    simp only [turn,det,sub_re,sub_im]; ring
  have h : 0 < turn a b c := hs ▸ add_pos (add_pos h₁ h₂) h₃
  apply Moving.three_points ha hb hc hne (div_pos h₁ h) (div_pos h₂ h) (div_pos h₃ h)
  · rw [← add_div,← add_div,hs,div_self h.ne']
  apply Complex.ext <;> simp only [add_re,add_im,smul_re,smul_im,smul_eq_mul] <;>
    field_simp <;> simp only [turn,det,sub_re,sub_im] <;> ring

end OpenConics

end Directions
