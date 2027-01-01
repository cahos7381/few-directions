/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Entropy.GLSharp

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label.General

open Fibres Real
open scoped Pointwise Topology
variable {d r C L k e m M H N : ℕ}
variable {q : Fin d → ℂ} {v : Fin r → ℂ}
variable {B U W : Finset (Grid d)} {A : Finset ℂ}
variable {α β ρ y c κ t a b p D X ℓ : ℝ}

variable {J : ℕ} {Y Z : ℝ}

private theorem coefficient (hd : 0 < d) (hr : 0 < r) (hκ : 0 < κ)
    (ha : a < (r:ℝ)*d^(d-1)*κ) :
    ∃ c : ℝ, 0 < c ∧ c < d*Lattice.root d κ ∧ a < r*c^d/d := by
  have hd' : 0 < (d:ℝ) := by positivity
  have hr' : 0 < (r:ℝ) := by positivity
  have hcap : (r:ℝ)*(d*Lattice.root d κ)^d/d = r*d^(d-1)*κ := by
    rw [mul_pow, Lattice.root_pow hd hκ.le]
    rw [show (d:ℝ)^d = (d:ℝ)^(d-1)*d by rw [← pow_succ, Nat.sub_add_cancel hd]]
    field_simp
  obtain ⟨u, hu, hu'⟩ := exists_between
    (show max 0 a < (r:ℝ)*(d*Lattice.root d κ)^d/d by
      rw [hcap]
      exact max_lt (by positivity) ha)
  have hu₀ := lt_of_le_of_lt (le_max_left _ _) hu
  let c := Lattice.root d (u*d/r)
  have hc : 0 < c := Lattice.root_pos _ (by positivity)
  have he : (r:ℝ)*c^d/d = u := by
    unfold c
    rw [Lattice.root_pow hd (by positivity)]
    field_simp
  refine ⟨c,hc,?_,by rw [he]; exact (le_max_right _ _).trans_lt hu⟩
  by_contra! hh
  have hh' := pow_le_pow_left₀ (mul_pos hd' (Lattice.root_pos d hκ)).le hh d
  exact hu'.not_ge ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh' hr'.le) hd'.le).trans_eq he)

/-- Arbitrary finite Laurent generators with invertible twists on the
rational translation space. Uniform over all input frames. -/
theorem lower_twisted_growth (hd : 0 < d) (hr : 0 < r) (C L : ℕ)
    (h₀ : 0 ∈ B) (hgen : AddSubgroup.closure (B : Set (Grid d)) = ⊤)
    (hκ : 0 < κ) (hg : Lattice.UpperGrowth B κ)
    (ha : a < (r:ℝ)*d^(d-1)*κ) :
    ∀ᶠ k : ℕ in atTop, ∀ {q : Fin d → ℂ} {v : Fin r → ℂ} {A : Finset ℂ} {e : ℕ},
      A.card=k → Twisted B q v A C L e →
        a < ((e:ℝ)/k)^d*log k/log (log k) := by
  obtain ⟨c,hc,hc',ha'⟩ := coefficient hd hr hκ ha
  obtain ⟨Y,hY,ht⟩ := hg.weighted hd h₀ hgen hκ hc.le hc'
  obtain ⟨H,hH,hB⟩ := bounded_exists B
  filter_upwards [sharp (C:=C) (L:=L) (J:=B.card) (Y:=Y) hd hr hH hc ha'] with k hk q v A e hA h
  exact hk _ (hA ▸ h.estimate hr hB hc.le hY ht)

theorem lower_twisted (hd : 0 < d) (hr : 0 < r) (C L : ℕ)
    (h₀ : 0 ∈ B) (hgen : AddSubgroup.closure (B : Set (Grid d)) = ⊤)
    (hκ : 0 < κ)
    (hg : Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^d) atTop (𝓝 κ))
    (ha : a < (r:ℝ)*d^(d-1)*κ) :
    ∀ᶠ k : ℕ in atTop, ∀ {q : Fin d → ℂ} {v : Fin r → ℂ} {A : Finset ℂ} {e : ℕ},
      A.card=k → Twisted B q v A C L e →
        a < ((e:ℝ)/k)^d*log k/log (log k) :=
  lower_twisted_growth hd hr C L h₀ hgen hκ (Lattice.upperGrowth_of_tendsto hg) ha

theorem lower (hd : 0 < d) (hr : 0 < r) (C L : ℕ)
    (h₀ : 0 ∈ B) (hgen : AddSubgroup.closure (B : Set (Grid d)) = ⊤)
    (hκ : 0 < κ)
    (hg : Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^d) atTop (𝓝 κ))
    (ha : a < (r:ℝ)*d^(d-1)*κ) :
    ∀ᶠ k : ℕ in atTop, ∀ {q : Fin d → ℂ} {v : Fin r → ℂ} {A : Finset ℂ} {e : ℕ},
      A.card=k → Frame B q v A C L e →
        a < ((e:ℝ)/k)^d*log k/log (log k) := by
  filter_upwards [lower_twisted hd hr C L h₀ hgen hκ hg ha] with k hk q v A e hA h
  exact hk hA h.twisted

end Label.General

end ComplexGap


end Directions.Critical
