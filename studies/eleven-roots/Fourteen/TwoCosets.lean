/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.CoreMap

/-!
# Sharp restriction to two independently chosen regular polygons
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


open Complex _root_.Fourteen.Torsion
variable {F : Form} {A B : Finset ℂ} {a b x y : ℂ} {h k : ℕ}

/-- With nonzero parameters these two tests cut out cosets of the two root groups.
It is convenient to allow all complex parameters. -/
def restriction (F : Form) (A : Finset ℂ) (h k : ℕ) (a b : ℂ) : Finset ℂ :=
  {x ∈ A | x^h=a ∧ (value F x)^k=b}

theorem Carries.fibers (g : Carries F A B)
    (hc : 8 ≤ (restriction F A h k a b).card) :
    8 ≤ (fiber A h a).card ∧ 8 ≤ (fiber B k b).card := by
  have hx : restriction F A h k a b ⊆ A := filter_subset ..
  obtain ⟨hs,he⟩ := g.image_mem hx
  constructor
  · exact hc.trans (card_le_card fun _ h => mem_filter.mpr ⟨hx h,(mem_filter.mp h).2.1⟩)
  rw [←he] at hc
  apply hc.trans
  apply card_le_card
  intro y hy
  refine mem_filter.mpr ⟨hs hy,?_⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact (mem_filter.mp hx).2.2

theorem Carries.eight (g : Carries F A B) (hm : F.Mixed) (ha : Extremal A) (hb : Extremal B)
    (hc : 8 ≤ (restriction F A h k a b).card) :
    30 ∣ h ∧ 30 ∣ k ∧
      ((restriction F A h k a b = A ∧ (restriction F A h k a b).card = 14) ∨
      (restriction F A h k a b = core A ∧ (restriction F A h k a b).card = 12 ∧ ¬(60∣h ∧ 60∣k))) := by
  obtain ⟨hl,hr⟩ := g.fibers hc
  obtain ⟨hh,h₁⟩ := ha.fiber_split hl
  obtain ⟨hk,h₂⟩ := hb.fiber_split hr
  have hs : core A ⊆ restriction F A h k a b := by
    intro x hx
    have ht := core_sub A hx
    obtain ⟨hy,he⟩ := g.eval_mem ht
    have hw := (g.core_iff hm ha hb ht hy he).mp hx
    have h₃ : x ∈ fiber A h a := h₁.elim (fun e => e.symm ▸ ht) (fun e => e.1.symm ▸ hx)
    have h₄ : value F x ∈ fiber B k b := h₂.elim (fun e => e.symm ▸ hy) (fun e => e.1.symm ▸ hw)
    exact mem_filter.mpr ⟨ht,(mem_filter.mp h₃).2,(mem_filter.mp h₄).2⟩
  have ht : restriction F A h k a b ⊆ A := filter_subset ..
  refine ⟨hh,hk,?_⟩
  rcases h₁ with h₁|⟨h₁,hn⟩
  · rcases h₂ with h₂|⟨h₂,hn⟩
    · have hv : restriction F A h k a b = A := by
        apply Subset.antisymm ht
        intro x hx
        have hw := (g.eval_mem hx).1
        exact mem_filter.mpr ⟨hx,(mem_filter.mp (h₁.symm ▸ hx : x ∈ fiber A h a)).2,
          (mem_filter.mp (h₂.symm ▸ hw : value F x ∈ fiber B k b)).2⟩
      exact .inl ⟨hv,by rw [hv,ha.1]⟩
    have hv : restriction F A h k a b = core A := by
      apply Subset.antisymm _ hs
      intro x hx
      obtain ⟨hy,he⟩ := g.eval_mem (ht hx)
      apply (g.core_iff hm ha hb (ht hx) hy he).mpr
      rw [←h₂]
      exact mem_filter.mpr ⟨hy,(mem_filter.mp hx).2.2⟩
    exact .inr ⟨hv,by rw [hv,ha.core_card],fun h => hn h.2⟩
  have hv : restriction F A h k a b = core A := by
    apply Subset.antisymm _ hs
    rw [←h₁]
    exact fun _ hx => mem_filter.mpr ⟨ht hx,(mem_filter.mp hx).2.1⟩
  exact .inr ⟨hv,by rw [hv,ha.core_card],fun h => hn h.1⟩

end Fourteen
