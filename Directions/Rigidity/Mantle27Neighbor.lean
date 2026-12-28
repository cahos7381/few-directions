module

public import Directions.Rigidity.Trace27EntropyGrid

/-!
# Uniform neighbor growth on a strictly subharmonic compact square
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Wolff


open Complex Metric
variable {u f g : ℂ → ℝ} {z v w : ℂ} {a b c d h δ r t R M C x y : ℝ}

theorem gain_along (hu : ContDiff ℝ 2 u) (hv : ‖v‖ = 1)
    (hp : ∀ x ∈ ball z δ, 0 < partialAlong (partialAlong u v) v x)
    (hh : h ∈ Ioo 0 δ) : u z < u (z-v*h) ∨ u z < u (z+v*h) := by
  obtain ⟨t,ht,s,hs,he⟩ := mean_corner hu (z-v*h) v v hh.1
  have hm : z-v*h+v*t+v*s ∈ ball z δ := by
    rw [mem_ball,dist_eq_norm,show z-v*h+v*t+v*s-z = v*((↑(t+s-h):ℂ)) from by
      push_cast; ring,norm_mul,hv,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith only [ht.1,ht.2,hs.1,hs.2,hh.2]
  have hg : 0 < corner u (z-v*h) v v h :=
    (div_pos_iff_of_pos_right (pow_pos hh.1 2 : 0 < h^2)).mp (he ▸ hp _ hm)
  rw [corner,sub_add_cancel] at hg
  by_cases hc : u z < u (z-v*h)
  · exact Or.inl hc
  right
  linarith only [hg,hc]

theorem neighbor_gain (_hR : 0 < R) (hu : ContDiff ℝ 2 u)
    (hl : ∀ z ∈ Q (R+2), 0 < lap u z) :
    ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), ∀ z ∈ Q (R+2),
      u z < u (z-h) ∨ u z < u (z+h) ∨ u z < u (z-I*h) ∨ u z < u (z+I*h) := by
  let D := {v : ℂ // v = 1 ∨ v = I}
  let P (v : D) : Set ℂ := {z | 0 < partialAlong (partialAlong u v.1) v.1 z}
  have ho (v : D) : IsOpen (P v) := isOpen_lt continuous_const (mixed_cont hu v.1 v.1)
  have he : Q (R+2) ⊆ ⋃ v, P v := by
    intro z hz
    have h := hl z hz
    rw [lap] at h
    by_cases hp : 0 < dx (dx u) z
    · exact mem_iUnion.mpr ⟨⟨1,Or.inl rfl⟩,hp⟩
    exact mem_iUnion.mpr ⟨⟨I,Or.inr rfl⟩,show 0 < dy (dy u) z by linarith only [h,hp]⟩
  obtain ⟨δ,hδ,hs⟩ := lebesgue_number_lemma_of_metric (entropy_Q_compact _) ho he
  filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
  intro z hz
  obtain ⟨⟨v,hv⟩,hp⟩ := hs z hz
  rcases hv with h₁|h₁
  · subst v
    have hg := gain_along hu (norm_one (α := ℂ)) (z := z) (fun _ hx => hp hx) hh
    rw [one_mul] at hg
    exact hg.imp_right Or.inl
  subst v
  exact Or.inr (Or.inr (gain_along hu Complex.norm_I (fun _ hx => hp hx) hh))

end Directions.Wolff
