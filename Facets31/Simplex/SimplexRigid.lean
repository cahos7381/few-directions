/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Simplex.SimplexClimb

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

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {A E : Finset V} {v : Fin d → V}

variable [DecidableEq V] {w : Fin 1 → V} {o : V} {f : V →ₗ[ℚ] ℚ}

/-- A finite directed chain with just one possible initial point fills a
complete interval. -/
theorem chain (hf : f (w 0) = 1) (hA : A.card = n+1)
    (ho : o ∈ A) (h : ∀ a ∈ A, a ≠ o → ∃ b ∈ A, b + w 0 = a) :
    A = solid w n + {o} := by
  induction n generalizing o A with
  | zero =>
    rw [solid_zero, zero_add]
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr ho) (by simp [hA])).symm
  | succ n ih =>
    have hr : (A.erase o).card = n+1 := by rw [card_erase_of_mem ho, hA, Nat.add_sub_cancel]
    obtain ⟨a, ha, hmin⟩ := (A.erase o).exists_min_image f (card_pos.mp (by omega))
    have ha' := mem_erase.mp ha
    obtain ⟨b, hb, rfl⟩ := h a ha'.2 ha'.1
    have he : b = o := by
      by_contra hn
      have hm := hmin b (mem_erase.mpr ⟨hn, hb⟩)
      rw [map_add, hf] at hm
      linarith
    subst b
    have hi : A.erase o = solid w n + {o + w 0} := by
      apply ih hr ha
      intro a ha hn
      obtain ⟨ha₁, ha₂⟩ := mem_erase.mp ha
      obtain ⟨b, hb, he⟩ := h a ha₂ ha₁
      exact ⟨b, mem_erase.mpr ⟨fun h' => hn (by rw [← h', ← he]), hb⟩, he⟩
    have hempty : moves (w ∘ @Fin.succ 0) = 0 := by
      ext a
      simp only [Finset.mem_zero, mem_moves]
      simp
    have hz : solid (w ∘ @Fin.succ 0) (n+1) = 0 := by simp [solid, hempty]
    conv_lhs => rw [← insert_erase ho, hi]
    rw [solid_split (d := 0), hz, union_add, zero_add, add_assoc, singleton_add_singleton,
      add_comm (w 0), singleton_union]

/-- Translational rigidity at every equality point of the real binomial
bound, with integrality of the radius as part of the conclusion. -/
theorem Covers.rigid (h : Covers A E v) (hd : 0 < d) (hv : LinearIndependent ℚ v)
    (hx : 1 ≤ x) (ha : rise d x = (A.card:ℝ))
    (he : (E.card:ℝ) ≤ rise d (x+1) - rise d x) :
    ∃ (n : ℕ) (o : V), x = n + 1 ∧ A = solid v n + {o} := by
  induction d, hd using Nat.le_induction generalizing A E with
  | base =>
    rw [rise_diff (d := 0)] at he
    obtain ⟨g, L, B, hg, _, hL, hl, _, _, hp⟩ := h.peel hv hx ha he
    have hl₁ : L.card = 1 := by
      rw [rise_zero] at hl
      exact_mod_cast hl.symm
    obtain ⟨o, rfl⟩ := card_eq_one.mp hl₁
    have ho := singleton_subset_iff.mp hL
    have hn : A.card = (A.card - 1) + 1 := (Nat.sub_add_cancel (card_pos.mpr ⟨o, ho⟩)).symm
    refine ⟨A.card - 1, o, ?_, chain hg hn ho ?_⟩
    · rw [rise_one] at ha
      rw [ha]
      exact_mod_cast hn
    · intro a ha hn
      obtain ⟨b, hb, h, _⟩ := hp a ha (by simpa using hn)
      exact ⟨b, hb, h⟩
  | succ d hd ih =>
    rw [rise_diff] at he
    obtain ⟨g, L, B, hg, hi, _, hl, hb, hL, hp⟩ := h.peel hv hx ha he
    obtain ⟨n, o, rfl, ho⟩ := ih hL (hv.comp _ (Fin.succ_injective d)) hl hb.ge
    refine ⟨n, o, rfl, climb hd hv hg hi ?_ ?_⟩
    · rw [rise_nat] at ha
      exact_mod_cast ha.symm
    · rwa [ho] at hp

theorem equality_iff (hd : 0 < d) (hv : LinearIndependent ℚ v) (hx : 1 ≤ x)
    (ha : rise d x = (A.card:ℝ)) :
    ((A + moves v).card:ℝ) = rise d (x+1) ↔
      ∃ (n : ℕ) (o : V), x = n + 1 ∧ A = solid v n + {o} := by
  constructor
  · intro he
    apply (external A v).1.rigid hd hv hx ha
    have hsub : A ⊆ A + moves v := by
      intro a hm
      exact mem_add.mpr ⟨a, hm, 0, mem_moves.mpr (Or.inl rfl), add_zero _⟩
    rw [(external A v).2]
    unfold moves at hsub he
    rw [Nat.cast_sub (card_le_card hsub), ha, ← he]
  · rintro ⟨n, o, rfl, rfl⟩
    rw [add_right_comm, card_add_singleton, card_solid_next hv, ← Nat.cast_succ, rise_nat]

end Simplex

end ComplexGap


end Directions.Critical
