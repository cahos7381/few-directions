/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichTranslations

/-!
# Commutator fibers lie over lines
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {A X P Q U : Finset ℂ} {K n L M C B s b t u : ℕ} {d x y : ℂ}

open Motion Quotients
variable {H F : Finset Motion} {a g h f : Motion}

def displacement (g h : Motion) :=
  g.scale • h.offset + g.offset - (h.scale • g.offset + h.offset)

theorem displacement_mem (hs : ∀ h ∈ H, h⁻¹ ∈ H) (hg : g ∈ H) (hh : h ∈ H) :
    displacement g h ∈ shifts (H^4) := by
  rw [mem_shifts,displacement,←Motion.commutator,mul_inv_rev,show (4:ℕ) = 2+2 by decide,
    pow_add,sq]
  exact mul_mem_mul (mul_mem_mul hg hh) (mul_mem_mul (hs _ hg) (hs _ hh))

theorem displacement_eq (hg : g.scale ≠ 1) (he : displacement g h = displacement g f)
    (a : Motion) : ∃ r : ℝ, (a*h).offset-(a*f).offset = r • g.offset := by
  have ht : (g.scale-1) • (h.offset-f.offset) = (h.scale-f.scale) • g.offset := by
    unfold displacement at he
    rw [sub_smul,one_smul,smul_sub,sub_smul]
    apply sub_eq_zero.mp
    calc
      _ = (g.scale • h.offset + g.offset - (h.scale • g.offset + h.offset)) -
        (g.scale • f.offset + g.offset - (f.scale • g.offset + f.offset)) := by abel
      _ = 0 := sub_eq_zero.mpr he
  refine ⟨a.scale*((h.scale-f.scale)/(g.scale-1)),?_⟩
  rw [offset_mul,offset_mul,add_sub_add_right_eq_sub,←smul_sub,mul_smul]
  congr 1
  apply smul_right_injective ℂ (sub_ne_zero.mpr hg)
  dsimp only
  rw [ht,smul_smul,mul_div_cancel₀ _ (sub_ne_zero.mpr hg)]

theorem coset_bound (hs : ∀ h ∈ H, h⁻¹ ∈ H) (hg : g ∈ H) (hn : g.scale ≠ 1)
    (ha : ∀ f ∈ F, a⁻¹*f ∈ H) (hi : Set.InjOn offset ↑F)
    (hp : F.image offset ⊆ P) (hl : LineBound P B) :
    F.card ≤ B*(shifts (H^4)).card := by
  let φ := fun f : Motion => displacement g (a⁻¹*f)
  apply card_le_mul_card_image_of_maps_to (f:=φ)
    (fun f hf => displacement_mem hs hg (ha f hf))
  intro x _
  let V := F.filter fun f => φ f = x
  have hv : V ⊆ F := filter_subset ..
  change V.card ≤ B
  rcases V.eq_empty_or_nonempty with he|⟨u,hu⟩
  · simp [he]
  rw [←card_image_of_injOn (hi.mono (coe_subset.mpr hv))]
  apply hl.by_diff ((image_mono _ hv).trans hp) (p:=u.offset) (v:=g.offset)
  intro y hy
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
  have hh := (mem_filter.mp hf).2.trans (mem_filter.mp hu).2.symm
  simpa only [mul_inv_cancel_left] using
    (displacement_eq (h:=a⁻¹*f) (f:=a⁻¹*u) hn hh a)

def cut (C : ℕ) := 290*C^3

/-- Either the scale set is bounded or a bounded family of parallel lines
covers all offsets in the indicated injective coset slice. -/
theorem scales_or_lines (hs : ∀ h ∈ H, h⁻¹ ∈ H) (hh : H.Nonempty) (hc : 0 < C)
    (he : (H^7).card ≤ C*H.card) (he' : (H^5).card ≤ C*H.card)
    (ha : ∀ f ∈ F, a⁻¹*f ∈ H) (hi : Set.InjOn offset ↑F)
    (hp : F.image offset ⊆ P) (hl : LineBound P B) :
    (F.image scale).card ≤ cut C ∨ F.card ≤ B*(6*C*C) := by
  by_cases ht : (H.image scale).card ≤ cut C
  · left
    have hv : F.image scale ⊆ (H.image scale).image (a.scale*·) := by
      apply image_subset_iff.mpr
      intro f hf
      exact mem_image.mpr ⟨_,mem_image_of_mem _ (ha f hf), by
        simp only [←scale_mul,mul_inv_cancel_left]⟩
    exact ((card_le_card hv).trans card_image_le).trans ht
  right
  have hu := (scales_or_shifts hs hh hc he).resolve_left ht
  have hg : ∃ g ∈ H, g.scale ≠ 1 := by
    by_contra! hk
    have hy : H.image scale ⊆ {1} := image_subset_iff.mpr
      (fun g hg => mem_singleton.mpr (hk g hg))
    have hw := card_le_card hy
    rw [card_singleton] at hw
    exact ht (hw.trans (show 0 < 290*C^3 by positivity))
  obtain ⟨g,hg,hg'⟩ := hg
  apply (coset_bound hs hg hg' ha hi hp hl).trans
  apply Nat.mul_le_mul_left
  apply Nat.le_of_mul_le_mul_right _ (scales_pos hh)
  have hu' := (shifts_lower hs).trans (Nat.mul_le_mul_right _ hu.le)
  exact ((shifts_upper H 4).trans he').trans
    ((Nat.mul_le_mul_left C hu').trans_eq (by ring))

end Directions.BandGap.Lift.Rich
