module

public import Directions.NearMinimum.PhaseRigid

/-!
# The full symmetry group of a template

The chosen hole is fixed up to the h rotations. The global sign is
fixed by the presence of 1. Indirect symmetries are precisely the
compositions with reflection in the chosen bisector.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Phase

open Symmetry Complex
open scoped ComplexConjugate

variable {N h : ℕ} {S T D E : Finset ℂ} {c x : ℂ} {F G : PlaneMap}

theorem Template.target_unit (hS : Template S N h) : ‖target N‖ = 1 :=
  roots_unit hS.twice (mem_sdiff.mp hS.gap).1

theorem Template.rotate_image (hS : Template S N h) (hc : c ∈ roots h) :
    S.image (rotation c) = S := by
  refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) ?_
  · intro x hx
    rw [rotation_apply (unit_ne (roots_unit hS.properties.1.pos hc))]
    exact hS.stable hc hx
  rw [card_image_of_injective _ (rotation c).injective]

theorem Template.flip_image (hS : Template S N h) (hc : c ∈ layer h (-target N)) :
    S.image (reflection c) = S := by
  have hn := unit_ne (layer_unit hS.properties.1.pos (by rw [norm_neg,hS.target_unit]) hc)
  refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) ?_
  · intro x hx
    rw [reflection_apply hn]
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
    have ht := hS.stable hv (hS.reflect hS.gap hx)
    rw [div_eq_mul_inv,inv_eq_of_mul_eq_one_right (unit_conj (hS.units _ hx))] at ht
    convert ht using 1
    ring
  rw [card_image_of_injective _ (reflection c).injective]

theorem Template.rotation_rigid (hS : Template S N h) (hT : Template T N h) (hn : c ≠ 0)
    (he : S.image (rotation c) = T) : c ∈ roots h := by
  have hc : c ∈ T := by rw [← he];exact mem_image.mpr ⟨_,hS.base,by rw [rotation_apply hn,mul_one]⟩
  have hv : c^2 ∈ roots (2*N) := by
    rw [pow_two]
    exact mul_mem_roots hS.twice (hT.sub hc) (hT.sub hc)
  have hp := hT.gap
  have hp' : target N / c^2 ∈ holes S N := by
    refine mem_sdiff.mpr ⟨?_,?_⟩
    · rw [div_eq_mul_inv]
      exact mul_mem_roots hS.twice (mem_sdiff.mp hp).1 (inv_mem_roots hS.twice hv)
    intro hm
    have hi : S.image (c*·) = T := by
      rw [← he]
      exact image_congr (fun _ _ => (rotation_apply hn _).symm)
    have hh := (mem_sdiff.mp hp).2
    rw [← hi,image_product] at hh
    exact hh (mem_image.mpr ⟨_,hm,mul_div_cancel₀ _ (pow_ne_zero _ hn)⟩)
  have hi := hS.ratio hp' hS.gap
  rw [div_div_cancel₀ (hS.nz hS.gap),hS.period,mem_roots hS.properties.1.pos,
    ← pow_mul,mul_comm 2,pow_mul] at hi
  rcases sq_eq_one_iff.mp hi with h1|h1
  · exact (mem_roots hS.properties.1.pos).mpr h1
  have ht : -c ∈ roots h := by rw [mem_roots hS.properties.1.pos,hS.properties.1.neg_pow,h1,neg_neg]
  exact (hT.free _ hc (by simpa using hT.stable ht hT.base)).elim

open scoped Classical in
def actions (N h : ℕ) : Finset PlaneMap :=
  (roots h).image rotation ∪ (layer h (-target N)).image reflection

theorem mem_actions :
    F ∈ actions N h ↔ (∃ c ∈ roots h, rotation c = F) ∨
      (∃ c ∈ layer h (-target N), reflection c = F) := by
  classical
  simp only [actions,mem_union,mem_image]

theorem Template.action (hS : Template S N h) (hf : F ∈ actions N h) :
    F 0 = 0 ∧ S.image F = S := by
  rcases mem_actions.mp hf with ⟨c,hc,rfl⟩|⟨c,hc,rfl⟩
  · exact ⟨by rw [rotation_apply (unit_ne (roots_unit hS.properties.1.pos hc)),mul_zero],
      hS.rotate_image hc⟩
  have hn := unit_ne (layer_unit hS.properties.1.pos (by rw [norm_neg,hS.target_unit]) hc)
  exact ⟨by rw [reflection_apply hn,map_zero,mul_zero],hS.flip_image hc⟩

theorem Template.action_of (hS : Template S N h) (hT : Template T N h) (hh : 3 ≤ h)
    (h0 : F 0 = 0) (he : S.image F = T) : F ∈ actions N h := by
  have h5 := hS.enough (empty_subset S) (by simpa using hh)
  rw [sdiff_empty] at h5
  have hc : F 1 ≠ 0 := h0 ▸ F.injective.ne one_ne_zero
  have ht : ∀ z ∈ S, ‖F z‖ = 1 :=
    fun _ hx => hT.units _ (by rw [← he];exact mem_image_of_mem _ hx)
  apply mem_actions.mpr
  rcases orthogonal F h0 h5 hS.units ht with h|hRef
  · rw [h] at he
    exact Or.inl ⟨_,hS.rotation_rigid hT hc he,h.symm⟩
  have hn := neg_ne_zero.mpr (hS.nz hS.gap)
  have hr := div_ne_zero hc hn
  have hv : S.image (rotation (F 1 / -target N)) = T := by
    have hp : -target N ∈ layer h (-target N) :=
      mem_image.mpr ⟨1,one_mem_roots hS.properties.1.pos,mul_one _⟩
    conv_lhs => rw [← hS.flip_image hp,image_image]
    rw [← he]
    apply image_congr
    intro z _
    rw [Function.comp_apply,reflection_apply hn,rotation_apply hr,← mul_assoc,div_mul_cancel₀ _ hn]
    exact (reflection_apply hc z).symm.trans (congrArg (fun G : PlaneMap => G z) hRef.symm)
  exact Or.inr ⟨_,mem_image.mpr ⟨_,hS.rotation_rigid hT hr hv,mul_div_cancel₀ _ hn⟩,hRef.symm⟩

theorem Template.action_iff (hS : Template S N h) (hh : 3 ≤ h) :
    F ∈ actions N h ↔ F 0 = 0 ∧ S.image F = S :=
  ⟨hS.action,fun he => hS.action_of hS hh he.1 he.2⟩

theorem Template.trans (hS : Template S N h) (hh : 3 ≤ h)
    (hf : F ∈ actions N h) (hg : G ∈ actions N h) : F.trans G ∈ actions N h := by
  rw [hS.action_iff hh]
  change G (F 0) = 0 ∧ S.image (G ∘ F) = S
  rw [(hS.action hf).1,(hS.action hg).1,← image_image,(hS.action hf).2,(hS.action hg).2]
  exact ⟨rfl,rfl⟩

theorem Template.inverse_action (hS : Template S N h) (hh : 3 ≤ h)
    (hf : F ∈ actions N h) : F.symm ∈ actions N h := by
  rw [hS.action_iff hh]
  obtain ⟨h0,hs⟩ := hS.action hf
  exact ⟨F.symm_apply_eq.mpr h0.symm,by have := image_affine_symm F S; rwa [hs] at this⟩

def classOf (S D : Finset ℂ) := affineClass (trimmed S D)

theorem Template.distinct {M k : ℕ} (hS : Template S N h) (hT : Template T M k)
    (hd : D ⊆ S) (he : E ⊆ T) (ht : 2*D.card+3 ≤ h) (hv : 2*E.card+3 ≤ k)
    (hf : classOf S D = classOf T E) : h = k ∧ N = M ∧ S = T := by
  obtain ⟨F,hF⟩ := affineClass_eq_iff.mp hf
  obtain ⟨rfl,rfl,h0,hs,_⟩ := hS.rigid hT hd he ht hv hF
  have hg := hS.action_of hT (by omega) h0 hs
  exact ⟨rfl,rfl,(hS.action hg).2.symm.trans hs⟩

theorem Template.class_iff (hS : Template S N h)
    (hd : D ⊆ S) (he : E ⊆ S) (ht : 2*D.card+3 ≤ h) (hv : 2*E.card+3 ≤ h) :
    classOf S D = classOf S E ↔ ∃ F ∈ actions N h, D.image F = E := by
  rw [classOf,classOf,affineClass_eq_iff]
  constructor
  · rintro ⟨F,hF⟩
    obtain ⟨_,_,h0,hs,he'⟩ := hS.rigid hS hd he ht hv hF
    exact ⟨F,hS.action_of hS (by omega) h0 hs,he'⟩
  rintro ⟨F,hf,rfl⟩
  obtain ⟨h0,hs⟩ := hS.action hf
  exact ⟨F,by rw [trimmed,trimmed,image_insert,h0,image_sdiff _ _ F.injective,hs]⟩

end Phase

end Directions
