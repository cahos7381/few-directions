/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatNarrow

/-!
# Signed length bounds on every pair in the product
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.TwoObserver.Selection

open Wiring Rank.Projection


variable {P X Y U V : Finset ℂ} {E F G Z U₀ V₀ : Finset (ℂ × ℂ)} {e f g : ℂ × ℂ}
  {K D C S N A d J B W I b c k L T H R M i j t q l m a s : ℕ} {r : ℤ} {x y u v p w : ℂ}

open Angles Shelves
variable {α β : Type*} {z : ℂ} {r₀ : ℝ}

def lhs (F : Finset (ℂ × ℂ)) := F.image Prod.fst
def rhs (F : Finset (ℂ × ℂ)) := F.image Prod.snd

theorem endpoints (F : Finset (ℂ × ℂ)) : F ⊆ lhs F ×ˢ rhs F :=
  fun _ h => mem_product.mpr ⟨mem_image_of_mem _ h,mem_image_of_mem _ h⟩

theorem Narrow.mono (h : Narrow P F K z r₀) (hs : G ⊆ F) : Narrow P G K z r₀ where
  short := fun _ hg => h.short _ (hs hg)
  left := fun _ hg => h.left _ (hs hg)
  right := fun _ hg => h.right _ (hs hg)
  sign := h.sign.imp (fun hl _ hg => hl _ (hs hg)) (fun hr _ hg => hr _ (hs hg))

theorem Narrow.inputs (h : Narrow P F K z r₀) : lhs F ⊆ P := by
  intro x hx
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  exact (mem_offDiag.mp (h.short _ he).1).1

theorem Narrow.outputs (h : Narrow P F K z r₀) : rhs F ⊆ P := by
  intro x hx
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  exact (mem_offDiag.mp (h.short _ he).1).2.1

theorem Narrow.tiny (h : Narrow P F K z r₀) (hx : x ∈ lhs F) : horizontal z x ≤ r₀ := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  exact h.left _ he

theorem Narrow.wide (h : Narrow P F K z r₀) (hy : y ∈ rhs F) : 15*r₀ ≤ horizontal z y := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hy
  exact h.right _ he

theorem Narrow.away (h : Narrow P F K z r₀) (hy : y ∈ rhs F) : 0 < horizontal z y := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hy
  rcases h.sign with h'|h'
  · exact abs_pos.mpr (sub_ne_zero.mpr (h' _ he).ne')
  exact abs_pos.mpr (sub_ne_zero.mpr (h' _ he).ne)

theorem Narrow.signed (h : Narrow P F K z r₀) :
    (∀ x ∈ lhs F, ∀ y ∈ rhs F, x.re < y.re) ∨ (∀ x ∈ lhs F, ∀ y ∈ rhs F, y.re < x.re) := by
  rcases h.sign with h'|h'
  · left
    intro x hx y hy
    have ha := h.wide hy
    have hb := (abs_le.mp (h.tiny hx)).2
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    have hh := h' e he
    rw [horizontal,abs_of_pos (sub_pos.mpr hh)] at ha
    linarith only [ha,hb,hh]
  right
  intro x hx y hy
  have ha := h.wide hy
  have hb := (abs_le.mp (h.tiny hx)).1
  obtain ⟨e,he,rfl⟩ := mem_image.mp hy
  have hh := h' e he
  rw [horizontal,abs_of_neg (sub_neg.mpr hh)] at ha
  linarith only [ha,hb,hh]

theorem Narrow.edge (h : Narrow P F K z r₀) (hx : x ∈ lhs F) (hy : y ∈ rhs F) :
    Wiring.Edge P (tick P x y) x y := by
  refine ⟨h.inputs hx,h.outputs hy,?_,rfl⟩
  apply ne_of_apply_ne Complex.re
  rcases h.signed with hl|hr
  · exact (hl x hx y hy).ne
  exact (hr x hx y hy).ne'

theorem Narrow.small (h : Narrow P F K z r₀) (hx : x ∈ lhs F) (hu : u ∈ lhs F) :
    horizontal x u ≤ 2*r₀ := by
  have hh := abs_sub_le u.re z.re x.re
  rw [abs_sub_comm z.re] at hh
  have h₁ := h.tiny hx
  have h₂ := h.tiny hu
  unfold horizontal at *
  linarith only [hh,h₁,h₂]

theorem Narrow.band (h : Narrow P F K z r₀) (hx : x ∈ lhs F) (hy : y ∈ rhs F) :
    3*horizontal z y ≤ 4*horizontal x y ∧ 4*horizontal x y ≤ 5*horizontal z y := by
  have h₁ := h.tiny hx
  have h₂ := h.wide hy
  have h₃ := abs_sub_le y.re z.re x.re
  have h₄ := abs_sub_le y.re x.re z.re
  rw [abs_sub_comm z.re x.re] at h₃
  unfold horizontal at *
  constructor <;> linarith only [h₁,h₂,h₃,h₄,abs_nonneg (x.re-z.re)]

theorem Narrow.block (h : Narrow P F K z r₀) (hs : G ⊆ F) (ho : Oriented E G) :
    Block P (lhs F) (rhs F) E G K := by
  refine ⟨h.inputs,h.outputs,h.signed,?_,hs.trans (endpoints _),fun _ he => h.short _ (hs he),ho⟩
  intro x hx u hu y hy
  linarith only [h.small hx hu,h.wide hy,(h.band hx hy).1,h.away hy]

end Directions.BandGap.Lift.TwoObserver.Selection
