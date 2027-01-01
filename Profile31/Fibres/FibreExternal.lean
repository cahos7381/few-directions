/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Fibres.FibreNormal

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Fibres

/-! A single transcendental height ratio forces a larger excess
for every noncollinear configuration, uniformly in its coordinates. -/

open Real

def Transverse (T : Finset Point) : Prop :=
  (∀ z∈T, z.2≠0) ∧ (∃ p∈T, ∃ z∈T, Transcendental ℚ (p.2/z.2)) ∧
    (∃ p∈T, ∃ z∈T, ∃ w∈T, determinant p z w ≠ 0)

theorem trans_infinite {q : ℂ} (ht : Transcendental ℚ q) : Infinite q := by
  intro n hn he
  have hv := (transcendental_iff_injective.mp ht) (a₁:=(Polynomial.X:Polynomial ℚ)^n)
    (a₂:=1) (by simp [he])
  have hd := congrArg Polynomial.natDegree hv
  simp [hn.ne'] at hd

theorem transverse_active {T : Finset Point} (ht : Transverse T) :
    ∃ p∈T, ∃ g∈T.image (chart p), Active (T.image (chart p)) ∧ Transcendental ℚ g.1 := by
  obtain ⟨he,⟨p,hp,z,hz,hi⟩,hd⟩ := ht
  have ha : Admissible T := ⟨he,⟨p,hp,z,hz,trans_infinite hi⟩,hd⟩
  have hn := he p hp
  obtain ⟨u,hu,v,hv,h⟩ := triangle_at ha p
  refine ⟨p,hp,chart p z,mem_image_of_mem _ hz,?_,hi⟩
  refine ⟨?_,?_,⟨_,mem_image_of_mem _ hz,trans_infinite hi⟩,
    ⟨_,mem_image_of_mem _ hu,_,mem_image_of_mem _ hv,?_⟩⟩
  · intro t h₀
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h₀
    exact div_ne_zero hn (he w hw)
  · exact mem_image.mpr ⟨p,hp,by simp [chart,hn]⟩
  · rw [bracket_formula _ _ _ (he u hu) (he v hv)]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hn) h) (mul_ne_zero (he u hu) (he v hv))

theorem strong_lower {T : Finset Point} {A : Finset ℂ} (ht : Transverse T) (ha : 2≤A.card)
    (hl : 1≤log (log A.card)) :
    (A.card:ℝ)*(log (log A.card)-log (log (log A.card))-2-log 4) ≤
      (excess A T:ℝ)*log A.card := by
  obtain ⟨p,hp,g,hg,hs,hq⟩ := transverse_active ht
  obtain ⟨he,hu⟩ := chart_lower (card_pos.mp (by omega : 0<A.card)) hs
    (e:=excess A T) (by
      intro w hw
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
      exact transversal_near ha ht.1 hp hz) hg hq
  have hk : 1<(A.card:ℝ) := by exact_mod_cast (show 1<A.card by omega)
  exact inverse hk hl (Nat.cast_pos.mpr he) (by norm_num) hu

end Fibres

end ComplexGap

end Directions.Critical
