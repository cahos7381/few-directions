/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Simplex.MixedStarUpper

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Mixed

open Real Label
open scoped Pointwise Topology
variable {d r b k e C L : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}
  {B : Finset (Grid (d+1))} {A : Finset ℂ} {a κ ρ : ℝ}

open Two
variable {u x : ℂ} {S : Finset Chart} {W : Finset ℂ} {w : ℕ}

/-- The uniform version permits different multipliers, translations and
marks at each cardinality. -/
theorem limit (hr : 0<r) (hb : 2 ≤ b)
    {Q : ℕ → Fin d → ℂ} {V : ℕ → Fin r → ℂ} {W : ℕ → Finset ℂ}
    (hi : ∀ᶠ k in atTop, AlgebraicIndependent ℚ (Q k))
    (hv : ∀ᶠ k in atTop, LinearIndependent (Label.field (Q k)) (V k))
    (hw : ∀ᶠ k in atTop, (W k).card≤w) :
    Tendsto (fun k => score (d+1) k (best (star b (Q k) (V k)) (W k) k))
      atTop (𝓝 (MixedSharp.rate d r b)) := by
  apply best_limit
  · filter_upwards [hw,eventually_ge_atTop w] with k h hk using h.trans hk
  · intro x hx
    filter_upwards [star_lower d hr hb hx,hi,hv] with k hk hq hl A hA
    exact hk hq hl hA
  intro y hy
  filter_upwards [star_upper d r w hb hy,hi,hw] with k hk hq hm
  exact hk _ (Label.base_ne hq) hm

theorem limit_formula (hr : 0<r) (hb : 2≤b)
    (hi : AlgebraicIndependent ℚ q) (hv : LinearIndependent (Label.field q) v)
    (W : Finset ℂ) :
    Tendsto (fun k : ℕ => ((best (star b q v) W k:ℝ)/k)^(d+1)*log k)
      atTop (𝓝 (r*log b*((d:ℝ)+1)^(d+1)/(d+1).factorial)) := by
  have he : MixedSharp.rate d r b = r*log b*((d:ℝ)+1)^(d+1)/(d+1).factorial := by
    unfold MixedSharp.rate MixedSharp.coefficient
    push_cast
    ring
  rw [←he]
  exact limit (Q:=fun _ => q) (V:=fun _ => v) (W:=fun _ => W) (w:=W.card) hr hb
    (.of_forall fun _ => hi) (.of_forall fun _ => hv) (.of_forall fun _ => le_rfl)

def two (u : ℂ) (W : Finset ℂ) (k : ℕ) :=
  sInf {n : ℕ | ∃ A : Finset ℂ, W⊆A ∧ A.card=k ∧
    ((A.image (·+1) ∪ A.image ((2:ℂ)*·) ∪ A.image (u*·)) \ A).card=n}

theorem doubling {Q : ℕ → ℂ} {W : ℕ → Finset ℂ}
    (hi : ∀ᶠ k in atTop, Transcendental ℚ (Q k)) (hw : ∀ᶠ k in atTop, (W k).card≤w) :
    Tendsto (fun k : ℕ => ((two (Q k) (W k) k:ℝ)/k)^2*log k)
      atTop (𝓝 (2*log 2)) := by
  let U := fun (k : ℕ) (_ : Fin 1) => Q k
  let V := fun (_ : ℕ) (_ : Fin 1) => (1:ℂ)
  have hu : ∀ᶠ k in atTop, AlgebraicIndependent ℚ (U k) :=
    hi.mono fun _ h => algebraicIndependent_unique_type_iff.mpr h
  have hv : ∀ᶠ k in atTop, LinearIndependent (Label.field (U k)) (V k) :=
    .of_forall fun _ => linearIndependent_unique_iff.mpr one_ne_zero
  have he : MixedSharp.rate 1 1 2=2*log 2 := by
    rw [MixedSharp.one_rate]
    norm_num [MixedSharp.constant,Nat.factorial]
    ring
  have h := limit one_pos (le_refl 2) hu hv hw
  rw [he] at h
  refine h.congr fun k => ?_
  have hf : best (star 2 (U k) (V k)) (W k) k = two (Q k) (W k) k := by
    unfold best two V
    simp_rw [show (2:ℂ) = ((2:ℕ):ℂ) by norm_num, ← boundary_eq]
    simp [MixedSharp.boundary,U]
  unfold score
  rw [Nat.cast_ofNat,hf]


end Mixed

end ComplexGap

end Directions.Critical
