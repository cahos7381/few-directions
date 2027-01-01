/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Phases.MPInput
public import Mixed31.Boundary.MNWords

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Mixed.Neigh

/-! Twists along words multiply. To produce a prescribed translation
after conjugation, begin with the inverse image of the desired basis. -/

open Real
open Label (Grid mono unit corner)
variable {d r C L e m c D H : ℕ} {q : Fin d → ℂ} {ι : Type*} {v : ι → Fin r → ℂ} {τ γ : ℂ}
  {B : Finset (Grid (d+1))} {A T : Finset ℂ}
  {K : IntermediateField ℚ ℂ} {u : ℂ} {ρ σ R : ℝ}

theorem Phase.one (v : ι → Fin r → ℂ) : Phase v 1 :=
  ⟨one_ne_zero,Equiv.refl _,by simp⟩

theorem Phase.mul (h : Phase v τ) (g : Phase v γ) : Phase v (τ*γ) := by
  obtain ⟨ht,E,hE⟩ := h
  obtain ⟨hg,F,hF⟩ := g
  exact ⟨mul_ne_zero ht hg,F.trans E,fun i j => by rw [mul_assoc,hF,hE];rfl⟩

theorem Phase.pow (h : Phase v τ) (m : ℕ) : Phase v (τ^m) := by
  induction m with
  | zero => simpa using Phase.one v
  | succ m ih => rw [pow_succ];exact ih.mul h

theorem Phase.before (h : Phase v τ) (i : ι) : ∃ l, ∀ j, τ*v l j=v i j := by
  obtain ⟨_,E,hE⟩ := h
  exact ⟨E.symm i,fun j => by rw [hE,E.apply_symm_apply]⟩

theorem Phase.translate {w a : ℂ} {g : ℕ} (h : Phase v τ)
    (ha : Action A g (τ*w)) (hs : ∀ i j, Step A e (v i j*a)) (i : ι) (j : Fin r) :
    Step A (e+2*g) (w*v i j*a) := by
  obtain ⟨l,hl⟩ := h.before i
  have hh := ha.scale (hs l j)
  rw [show τ*w*(v l j*a)=w*(τ*v l j)*a by ring,hl] at hh
  exact hh

namespace PhaseFrame

variable (h : PhaseFrame B K u q v A C L e)

include h in
theorem close (hm : 0<m) (n : Grid (d+1)) :
    ∃ γ, Phase v γ ∧ Action A ((d+1)*m*(L*e)) (γ*mono (factors u q) (n-corner m n)) := by
  let s : Fin (d+1) → Fin (m+1) := fun i => ⟨(n i % m).toNat,by
    have := Int.emod_lt_of_pos (n i) (show 0<(m:ℤ) by positivity)
    omega⟩
  have he : mono (factors u q) (n-corner m n)=Dimension.word (factors u q) s := by
    refine prod_congr rfl fun i _ => ?_
    rw [←zpow_natCast]
    congr 1
    simp only [Pi.sub_apply,corner,Label.outer,Label.part,←Int.emod_def,s]
    exact (Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))).symm
  choose τ ht ha using h.cheap
  refine ⟨Dimension.word τ s,?_,?_⟩
  · exact prod_induction _ (Phase v) (fun _ _ => Phase.mul)
      (Phase.one v) (fun i _ => (ht i).pow _)
  rw [he]
  simpa only [Dimension.word,mul_pow,prod_mul_distrib] using Dimension.word_action ha s

include h in
theorem base_action : ∃ γ, Phase v γ ∧ Action A (L*e) (γ*u) := h.cheap 0

end PhaseFrame

end Directions.Critical.ComplexGap.Mixed.Neigh
