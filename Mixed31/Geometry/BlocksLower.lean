/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Geometry.BlocksSharp

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label

namespace Blocks

open Fibres Real Label.General
open scoped Pointwise Topology
variable {d k e m M H N J : ℕ}
variable {B U W : Finset (Grid d)} {A : Finset ℂ}
variable {α β ρ y c κ t a b p D X C Y Z : ℝ}

private theorem coefficient (hd : 0 < d) (hp : 0 < ρ) (hκ : 0 < κ)
    (ha : a < ρ*(d:ℝ)^d*κ) :
    ∃ c : ℝ, 0 < c ∧ c < d*Lattice.root d κ ∧ a < ρ*c^d := by
  have hd' : 0 < (d:ℝ) := by positivity
  obtain ⟨u, hu, hu'⟩ := exists_between
    (show max 0 a < ρ*(d*Lattice.root d κ)^d by
      rw [mul_pow, Lattice.root_pow hd hκ.le, ← mul_assoc]
      exact max_lt (by positivity) ha)
  have hu₀ := lt_of_le_of_lt (le_max_left _ _) hu
  let c := Lattice.root d (u/ρ)
  have hc : 0 < c := Lattice.root_pos _ (by positivity)
  have he : ρ*c^d = u := by
    unfold c
    rw [Lattice.root_pow hd (by positivity), mul_div_cancel₀ _ hp.ne']
  refine ⟨c,hc,?_,by rw [he]; exact (le_max_right _ _).trans_lt hu⟩
  by_contra! hh
  have hh' := pow_le_pow_left₀ (mul_pos hd' (Lattice.root_pos d hκ)).le hh d
  exact hu'.not_ge ((mul_le_mul_of_nonneg_left hh' hp.le).trans_eq he)

/-- Uniform sharp lower bound for entropy profiles with linear block
capacity, bounded transport, and small expected deficit. -/
theorem lower_growth (hd : 0 < d) (hp : 0 < ρ) (hC : 0 ≤ C)
    (h₀ : 0 ∈ B) (hgen : AddSubgroup.closure (B : Set (Grid d)) = ⊤)
    (hκ : 0 < κ) (hg : Lattice.UpperGrowth B κ)
    (ha : a < ρ*(d:ℝ)^d*κ) :
    ∀ᶠ k : ℕ in atTop, ∀ {A : Finset ℂ} {e : ℕ}, A.card=k →
      (∀ m : ℕ, 0<m → Nonempty (Certificate B A e m C ρ)) →
        a < ((e:ℝ)/k)^d * log k := by
  obtain ⟨c,hc,hc',ha'⟩ := coefficient hd hp hκ ha
  obtain ⟨Y,hY,ht⟩ := hg.weighted hd h₀ hgen hκ hc.le hc'
  obtain ⟨H,hH,hB⟩ := bounded_exists B
  filter_upwards [sharp (J:=B.card) (Y:=Y) hd hH hc hC hp ha'] with k hk A e hA h
  exact hk _ (hA ▸ estimate h hB hc.le hY ht)

theorem lower (hd : 0 < d) (hp : 0 < ρ) (hC : 0 ≤ C)
    (h₀ : 0 ∈ B) (hgen : AddSubgroup.closure (B : Set (Grid d)) = ⊤)
    (hκ : 0 < κ)
    (hg : Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^d) atTop (𝓝 κ))
    (ha : a < ρ*(d:ℝ)^d*κ) :
    ∀ᶠ k : ℕ in atTop, ∀ {A : Finset ℂ} {e : ℕ}, A.card=k →
      (∀ m : ℕ, 0<m → Nonempty (Certificate B A e m C ρ)) →
        a < ((e:ℝ)/k)^d * log k :=
  lower_growth hd hp hC h₀ hgen hκ (Lattice.upperGrowth_of_tendsto hg) ha


end Blocks

end Label

end ComplexGap

end Directions.Critical
