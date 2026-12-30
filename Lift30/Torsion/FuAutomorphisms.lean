/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuSymmetries

/-!
# Counting the projective automorphisms
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord
open scoped ComplexConjugate

variable {A B C : Finset ℂ} {w u v p q : ℂ} {F : Form} {h : ℕ} {i j : Fin 5}

/-- Automorphisms are counted by their action on the set. -/
def automorphisms (A : Finset ℂ) : Set (A → ℂ) :=
  {g | ∃ f : ℂ → ℂ, Action A f ∧ ∀ a : A, g a = f a}

theorem four_automorphisms (hw : IsPrimitiveRoot w 60) (i : Fin 5) :
    (automorphisms (model w i)).Finite ∧ (automorphisms (model w i)).ncard = 4 := by
  let A := model w i
  let j := partner (radius w i)
  let e : A → ℂ := fun a => a.val
  let l : A → ℂ := fun a => a.val⁻¹
  let u : A → ℂ := fun a => j a.val
  let v : A → ℂ := fun a => j a.val⁻¹
  let T : Finset (A → ℂ) := {e,l,u,v}
  have hT : automorphisms A = (T : Set (A → ℂ)) := by
    ext g
    simp only [automorphisms,Set.mem_ofPred,mem_coe,T,mem_insert,mem_singleton]
    constructor
    · rintro ⟨f,hf,he⟩
      rcases (symmetries hw).mp hf with h|h|h|h
      · exact Or.inl (funext (fun x => (he x).trans (h _ x.property)))
      · exact Or.inr (Or.inl (funext (fun x => (he x).trans (h _ x.property))))
      · exact Or.inr (Or.inr (Or.inl (funext (fun x => (he x).trans (h _ x.property)))))
      exact Or.inr (Or.inr (Or.inr (funext (fun x => (he x).trans (h _ x.property)))))
    rintro (rfl|rfl|rfl|rfl)
    · exact ⟨id,(symmetries hw).mpr (Or.inl (fun _ _ => rfl)), fun _ => rfl⟩
    · exact ⟨_,action_inv hw i,fun _ => rfl⟩
    · exact ⟨_,action_chord hw i,fun _ => rfl⟩
    exact ⟨_,(action_chord hw i).comp (action_inv hw i),fun _ => rfl⟩
  have hn : ¬ A ⊆ {1,-1} := by
    intro h
    have ht : A.card ≤ 2 := (card_le_card h).trans card_le_two
    exact absurd (model_card hw i) (by change A.card ≠ 14; omega)
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hn
  rw [mem_insert,mem_singleton] at hx'
  have hne : x ≠ x⁻¹ := by
    intro h
    apply hx'
    have hn := unit_ne (roots_unit (by decide) (model_roots hw i hx))
    exact sq_eq_one_iff.mp (by rw [sq]; exact (congrArg (x*·) h).trans (mul_inv_cancel₀ hn))
  have hel : e ≠ l := fun h => hne (congrFun h ⟨x,hx⟩)
  have huv : u ≠ v := fun h => hne ((action_chord hw i).inj hx (model_inv hw hx)
    (congrFun h ⟨x,hx⟩))
  let a : A := ⟨1,model_one w i⟩
  have he : e a = 1 := rfl
  have hl : l a = 1 := inv_one
  have hu : u a = -1 := chord_one hw i
  have hv : v a = -1 := by change j (1:ℂ)⁻¹ = -1; rw [inv_one]; exact hu
  have diff (f g : A → ℂ) (hf : f a = 1) (hg : g a = -1) : f ≠ g := by
    intro h
    rw [h,hg] at hf
    norm_num at hf
  have hc : T.card = 4 := card_eq_four.mpr ⟨e,l,u,v,hel,diff e u he hu,diff e v he hv,
    diff l u hl hu,diff l v hl hv,huv,rfl⟩
  rw [hT,Set.ncard_coe_finset]
  exact ⟨T.finite_toSet,hc⟩

end Directions.BandGap.Lift.Fu
