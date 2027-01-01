/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Simplex.SimplexRigid
public import Facets31.Simplex.SimplexWeight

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

variable {V : Type*} [AddCommGroup V] {A E : Finset V} {v : Fin d → V}

theorem Covers.binomial_int (h : Covers A E v) (hd : 0 < d) (hv : LinearIndependent ℤ v)
    (hx : 1 ≤ x) (ha : rise d x ≤ (A.card:ℝ)) :
    rise d (x+1) - rise d x ≤ (E.card:ℝ) := by
  obtain ⟨f, w, hi, hw, hf⟩ := rationalize hv
  simpa only [card_image_of_injective _ hi] using
    (h.image hf).binomial hd hw hx (by rwa [card_image_of_injective _ hi])

variable [DecidableEq V]

private theorem image_moves {W : Type*} [AddCommGroup W] [DecidableEq W]
    {w : Fin d → W} {f : V → W} (hf : ∀ a i, f (a + v i) = f a + w i) :
    (A + moves v).image f = A.image f + moves w := by
  ext z
  constructor
  · intro hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    obtain ⟨b, hb, t, ht, rfl⟩ := mem_add.mp ha
    rcases mem_moves.mp ht with rfl | ⟨i, rfl⟩
    · rw [add_zero]
      exact mem_add.mpr ⟨f b, mem_image_of_mem _ hb, 0, mem_moves.mpr (Or.inl rfl), add_zero _⟩
    · rw [hf]
      exact add_mem_add (mem_image_of_mem _ hb) (mem_moves.mpr (Or.inr ⟨i, rfl⟩))
  · intro hz
    obtain ⟨b, hb, t, ht, rfl⟩ := mem_add.mp hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    rcases mem_moves.mp ht with rfl | ⟨i, rfl⟩
    · rw [add_zero]
      exact mem_image_of_mem _ (mem_add.mpr ⟨a, ha, 0, mem_moves.mpr (Or.inl rfl), add_zero _⟩)
    · rw [← hf]
      exact mem_image_of_mem _ (add_mem_add ha (mem_moves.mpr (Or.inr ⟨i, rfl⟩)))

private theorem image_solid {W : Type*} [AddCommGroup W] [DecidableEq W]
    {w : Fin d → W} {f : V → W} (hf : ∀ a i, f (a + v i) = f a + w i) (n : ℕ) (o : V) :
    (solid v n + {o}).image f = solid w n + {f o} := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [solid_succ, add_right_comm, image_moves hf, ih, solid_succ, add_right_comm]

theorem card_solid_int (hv : LinearIndependent ℤ v) (n : ℕ) :
    (solid v n).card = (n+d).choose d := by
  obtain ⟨f, w, hi, hw, hf⟩ := rationalize hv
  have h := congrArg Finset.card (image_solid hf n 0)
  rwa [card_image_of_injective _ hi, card_add_singleton, card_add_singleton, card_solid hw] at h

theorem Covers.rigid_int (h : Covers A E v) (hd : 0 < d) (hv : LinearIndependent ℤ v)
    (hx : 1 ≤ x) (ha : rise d x = (A.card:ℝ))
    (he : (E.card:ℝ) ≤ rise d (x+1) - rise d x) :
    ∃ (n : ℕ) (o : V), x = n + 1 ∧ A = solid v n + {o} := by
  obtain ⟨f, w, hi, hw, hf⟩ := rationalize hv
  obtain ⟨n, o, hx', hA⟩ := (h.image hf).rigid hd hw hx
    (by rwa [card_image_of_injective _ hi]) (by rwa [card_image_of_injective _ hi])
  have ho : o ∈ A.image f := by
    rw [hA]
    exact mem_add.mpr ⟨0, zero_mem_nsmul (mem_moves.mpr (Or.inl rfl)),
      o, mem_singleton_self o, zero_add o⟩
  obtain ⟨a, _, rfl⟩ := mem_image.mp ho
  exact ⟨n, a, hx', image_injective hi (hA.trans (image_solid hf n a).symm)⟩

/-- The complete continuous statement for integer-independent generators in
any additive abelian group, with equality characterized by translates. -/
theorem sharp_int (hd : 0 < d) (hv : LinearIndependent ℤ v) (hx : 1 ≤ x)
    (ha : rise d x = (A.card:ℝ)) :
    rise d (x+1) ≤ ((A + moves v).card:ℝ) ∧
    (((A + moves v).card:ℝ) = rise d (x+1) ↔
      ∃ (n : ℕ) (o : V), x = n + 1 ∧ A = solid v n + {o}) := by
  have hsub : A ⊆ A + moves v := by
    intro a hm
    exact mem_add.mpr ⟨a, hm, 0, mem_moves.mpr (Or.inl rfl), add_zero _⟩
  obtain ⟨hh, he⟩ := external A v
  have hE : (((A + moves v) \ A).card:ℝ) = ((A + moves v).card:ℝ) - A.card := by
    unfold moves at *
    rw [he, Nat.cast_sub (card_le_card hsub)]
  have hc : Covers A ((A + moves v) \ A) v := hh
  constructor
  · have h := hc.binomial_int hd hv hx ha.le
    rw [hE, ha] at h
    exact (sub_le_sub_iff_right _).mp h
  constructor
  · intro heq
    apply hc.rigid_int hd hv hx ha
    rw [hE, heq, ha]
  · rintro ⟨n, o, rfl, rfl⟩
    rw [add_right_comm, card_add_singleton, ← solid_succ, card_solid_int hv,
      ← Nat.cast_succ, rise_nat]

end Simplex

end ComplexGap


end Directions.Critical
