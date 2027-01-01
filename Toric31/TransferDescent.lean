/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.TransferGeometry

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Transfer

/-! Descent of every finite configuration to the field of definition
of the template. This includes rational minimizers for rational templates. -/

open Fibres

variable {I J K R : Type*} [Field K] [CommRing R] [Fintype I] [Fintype J]

theorem Form.eval_map (σ : K →+* ℂ) (φ : R →+* K) (x : I → K) (L : Form R I) :
    Form.eval (σ.comp φ) (σ ∘ x) L=σ (Form.eval φ x L) := by
  simp only [eval,Function.comp_apply,RingHom.comp_apply,map_add,map_sum,map_mul]

theorem Agrees.map {C : Finset (Form R I)} {ψ : R →+* ℂ} {φ : R →+* K}
    {x : I → ℂ} {y : I → K} (h : Agrees C ψ φ x y) (σ : K →+* ℂ) :
    Agrees C ψ (σ.comp φ) x (σ ∘ y) := by
  intro L hL
  rw [Form.eval_map,h L hL,map_eq_zero_iff σ σ.injective]

variable [_root_.Infinite K]

theorem descend_tests (σ : K →+* ℂ) (C : Finset (Form K I)) (x : I → ℂ) :
    ∃ y : I → K, Agrees C σ σ x (σ ∘ y) := by
  have hc : Compatible C σ (RingHom.id K) := compatible_kernel C σ _ (by
    intro a
    simp [map_eq_zero_iff σ σ.injective])
  obtain ⟨y,hy⟩ := hc.copy x
  exact ⟨y,hy.map σ⟩

theorem replay_model (σ : K →+* ℂ) (X Y : J → K) (A : Finset ℂ) :
    ∃ B : Finset K, Replay (template σ X Y) (template σ X Y) A (B.image σ) := by
  obtain ⟨x,hx⟩ := enumerate (rfl : A.card=A.card)
  obtain ⟨y,hy⟩ := descend_tests σ (board (Fin A.card) X Y) x
  refine ⟨univ.image y,?_⟩
  rw [image_image]
  have hv := hy.replay
  rw [hx] at hv
  exact hv

theorem replay_field (σ : K →+* ℂ) (T : Finset Point)
    (ht : ∀ p∈T, ∃ x y : K, p=(σ x,σ y)) (A : Finset ℂ) :
    ∃ B : Finset K, Replay T T A (B.image σ) := by
  choose X Y h using fun p : ↥T => ht p.val p.property
  have he : T=template σ X Y := by
    ext p
    constructor
    · exact fun hp => mem_image.mpr ⟨⟨p,hp⟩,mem_univ _,(h ⟨p,hp⟩).symm⟩
    intro hp
    obtain ⟨z,_,rfl⟩ := mem_image.mp hp
    exact h z ▸ z.property
  exact he ▸ replay_model σ X Y A

theorem field_minimum (σ : K →+* ℂ) (T : Finset Point)
    (ht : ∀ p∈T, ∃ x y : K, p=(σ x,σ y)) {k : ℕ} (hk : 2≤k) (mark : Bool) :
    ∃ B : Finset K, B.card=k ∧ (mark=true → 0∈B ∧ 1∈B) ∧
      excess (B.image σ) T=leastExcess T k mark := by
  obtain ⟨A,ha,he⟩ := minimum_attained T hk mark
  obtain ⟨B,hb⟩ := replay_field σ T ht A
  have ha' := hb.eligible_iff.mp ha
  rw [eligible,card_image_of_injective _ σ.injective] at ha'
  refine ⟨B,ha'.1,fun hm => ?_,hb.price.symm.trans he⟩
  obtain ⟨h₀,h₁⟩ := ha'.2 hm
  obtain ⟨u,hu,heu⟩ := mem_image.mp h₀
  obtain ⟨v,hv,hev⟩ := mem_image.mp h₁
  exact ⟨σ.injective (heu.trans (map_zero σ).symm) ▸ hu,
    σ.injective (hev.trans (map_one σ).symm) ▸ hv⟩

theorem rational_replay (T : Finset Point)
    (ht : ∀ p∈T, ∃ x y : ℚ, p=((x:ℂ),(y:ℂ))) (A : Finset ℂ) :
    ∃ B : Finset ℚ, Replay T T A (B.image ((↑) : ℚ → ℂ)) :=
  replay_field (Rat.castHom ℂ) T ht A

theorem rational_minimum (T : Finset Point)
    (ht : ∀ p∈T, ∃ x y : ℚ, p=((x:ℂ),(y:ℂ))) {k : ℕ} (hk : 2≤k) (mark : Bool) :
    ∃ B : Finset ℚ, B.card=k ∧ (mark=true → 0∈B ∧ 1∈B) ∧
      excess (B.image ((↑) : ℚ → ℂ)) T=leastExcess T k mark :=
  field_minimum (Rat.castHom ℂ) T ht hk mark

end Directions.Critical.ComplexGap.Transfer
