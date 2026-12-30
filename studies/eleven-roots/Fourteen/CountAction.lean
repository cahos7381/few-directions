/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.CountTable

/-!
# All four projective symmetries in label coordinates
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


open Complex _root_.Fourteen.Torsion Chord

namespace Count
variable {w : ℂ} {n : ℕ} {i : Fin 5}

theorem bow_eq (hw : IsPrimitiveRoot w 60) (hn : n ∈ labels i) :
    partner (radius w i) (w^n) = w^bow i n := by
  obtain ⟨a,ha⟩ := in_block i n hn
  have h₁ := mate_eq hw i a
  have hh := action_chord hw i
  have h₂ : partner (radius w i) (w^mate i a) = w^pin i a := by
    rw [←h₁]
    exact hh.twice hw _ (pin_model w i a)
  have h₃ : w^mate i a ∈ model w i := h₁ ▸ hh.closed _ (pin_model w i a)
  have h₄ : (w^pin i a)⁻¹ = w^neg (pin i a) := phase_inv hw (labels_range i _ (pin_mem i a))
  have h₅ : (w^mate i a)⁻¹ = w^neg (mate i a) :=
    phase_inv hw (Nat.mod_lt _ (by decide : 0 < 60))
  obtain ⟨hb,hc,hd,he⟩ := turns i a
  unfold neg at h₄ h₅ hd he
  simp only [block,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · rwa [hb]
  · rw [hd,←h₄,←h₅]
    exact (hh.commutes hw (action_inv hw i) _ (pin_model w i a)).trans (by rw [h₁])
  · rwa [hc]
  rw [he,←h₄,←h₅]
  exact (hh.commutes hw (action_inv hw i) _ h₃).trans (by rw [h₂])

def move (w : ℂ) (i : Fin 5) (j : Fin 4) (x : ℂ) : ℂ :=
  if j=0 then x else if j=1 then x⁻¹ else
    if j=2 then partner (radius w i) x else partner (radius w i) x⁻¹

theorem action_iff (hw : IsPrimitiveRoot w 60) {f : ℂ → ℂ} :
    Action (model w i) f ↔ ∃ j, ∀ x ∈ model w i, f x = move w i j x := by
  rw [symmetries hw]
  constructor
  · rintro (h|h|h|h)
    · exact ⟨0,by simpa [move] using h⟩
    · exact ⟨1,by simpa [move] using h⟩
    · exact ⟨2,by simpa [move] using h⟩
    exact ⟨3,by simpa [move] using h⟩
  rintro ⟨j,h⟩
  fin_cases j
  · exact .inl (by simpa [move] using h)
  · exact .inr (.inl (by simpa [move] using h))
  · exact .inr (.inr (.inl (by simpa [move] using h)))
  exact .inr (.inr (.inr (by simpa [move] using h)))

theorem move_action (hw : IsPrimitiveRoot w 60) (i : Fin 5) (j : Fin 4) :
    Action (model w i) (move w i j) := (action_iff hw).mpr ⟨j,fun _ _ => rfl⟩

set_option maxHeartbeats 2000000 in
theorem perm_mem (i : Fin 5) (j : Fin 4) :
    ∀ n ∈ labels i, perm i j n ∈ labels i := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem move_eq (hw : IsPrimitiveRoot w 60) (hn : n ∈ labels i) (j : Fin 4) :
    move w i j (w^n) = w^perm i j n := by
  have he : (w^n)⁻¹ = w^neg n := phase_inv hw (labels_range i _ hn)
  have hu : neg n ∈ labels i := labels_neg i _ hn
  unfold move perm
  split_ifs
  · rfl
  · exact he
  · exact bow_eq hw hn
  rw [he,bow_eq hw hu]

end Count

end Fourteen
