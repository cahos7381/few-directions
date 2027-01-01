/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Simplex.SimplexBound

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Simplex
open Real
open scoped Pointwise
variable {d k n m : ℕ} {x y z h : ℝ}

variable {V : Type*} [AddCommGroup V]
variable {A E : Finset V} {v : Fin d → V}

/-- Embed the translation graph by an integer-independent family in a
rational vector space. A coset label retains distinct components even if
the ambient additive group has torsion. -/
theorem rationalize (hv : LinearIndependent ℤ v) :
    ∃ (f : V → (V → ℚ) × (Fin d → ℚ)) (w : Fin d → (V → ℚ) × (Fin d → ℚ)),
      Function.Injective f ∧ LinearIndependent ℚ w ∧ ∀ x i, f (x + v i) = f x + w i := by
  let L := Fintype.linearCombination ℤ v
  have hi : Function.Injective L := by
    intro x y h
    rw [show L = Fintype.linearCombination ℤ v by rfl,
      Fintype.linearCombination_apply, Fintype.linearCombination_apply] at h
    exact funext (Fintype.linearIndependent_iffₛ.mp hv x y h)
  have hl : ∀ i, L (Pi.single i 1) = v i := by
    intro i
    simp [L, Fintype.linearCombination_apply, Pi.single_apply, ite_smul]
  let O := fun x => Set.range fun a => L a + x
  have ho : ∀ x i, O (x + v i) = O x := by
    intro x i
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a + Pi.single i 1, by dsimp only; rw [map_add, hl, add_assoc, add_comm (v i)]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a - Pi.single i 1, by dsimp only; rw [map_sub, hl, add_comm x, ← add_assoc, sub_add_cancel]⟩
  let r := fun x => Classical.epsilon (fun z => z ∈ O x)
  have hr : ∀ x i, r (x + v i) = r x := by
    intro x i
    simp only [r, ho x i]
  have hc : ∀ x, ∃ c, L c + r x = x := by
    intro x
    have hm : r x ∈ O x := Classical.epsilon_spec
      (show ∃ z, z ∈ O x from ⟨L 0 + x, 0, rfl⟩)
    obtain ⟨c, he⟩ := hm
    dsimp only at he
    exact ⟨-c, by rw [← he, map_neg, neg_add_cancel_left]⟩
  choose c hc using hc
  have hc' : ∀ x i, c (x + v i) = c x + Pi.single i 1 := by
    intro x i
    apply hi
    apply add_right_cancel (b := r x)
    conv_lhs => rw [← hr x i, hc]
    rw [map_add, hl, add_right_comm, hc]
  let f : V → (V → ℚ) × (Fin d → ℚ) := fun x =>
    (fun z => if z = r x then 1 else 0, fun j => (c x j : ℚ))
  let w : Fin d → (V → ℚ) × (Fin d → ℚ) := fun i => (0, (Pi.basisFun ℚ (Fin d)) i)
  refine ⟨f, w, ?_, ?_, ?_⟩
  · intro x y he
    have h₁ := congrFun (congrArg Prod.fst he) (r x)
    have hr' : r x = r y := by
      by_contra hn
      simp [f, hn] at h₁
    have h₂ : c x = c y := by
      funext i
      exact Int.cast_injective (α := ℚ) (congrFun (congrArg Prod.snd he) i)
    exact (hc x).symm.trans (by rw [h₂, hr', hc])
  · apply LinearIndependent.of_comp (LinearMap.snd ℚ (V → ℚ) (Fin d → ℚ))
    exact (Pi.basisFun ℚ (Fin d)).linearIndependent
  · intro x i
    apply Prod.ext
    · simp [f, w, hr]
    · funext j
      simp [f, w, hc', Pi.basisFun_apply, Pi.single_apply, apply_ite]

theorem Covers.image {W : Type*} [AddCommGroup W] [DecidableEq W]
    {w : Fin d → W} {f : V → W} (h : Covers A E v)
    (hf : ∀ x i, f (x + v i) = f x + w i) : Covers (A.image f) (E.image f) w := by
  intro a ha i
  obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
  rw [← hf]
  exact (h b hb i).imp (mem_image_of_mem _) (mem_image_of_mem _)

theorem Covers.power_int (h : Covers A E v) (hd : 0 < d) (hv : LinearIndependent ℤ v)
    (ha : A.Nonempty) : d^d * A.card^(d-1) ≤ d.factorial * E.card^d := by
  obtain ⟨f, w, hi, hw, hf⟩ := rationalize hv
  simpa only [card_image_of_injective _ hi] using
    (h.image hf).power hd hw (ha.image f)

end Simplex

end ComplexGap


end Directions.Critical
