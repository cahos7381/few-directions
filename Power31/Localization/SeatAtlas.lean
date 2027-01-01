/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatPatch

/-!
# An atlas in either orientation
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
variable {α β : Type*} {z : ℂ} {r₀ w₀ : ℝ} {p₀ : ℂ → ℝ}

namespace Geometry

variable (h : Geometry P F K) {a₁ b₁ a₂ b₂ : ℤ} {c₁ c₂ : ℤ × ℤ}

theorem atlas (hh : h.Refit C W G) (hm : C^2 ≤ M) (hp : 0 < M) :
    Atlas P G (h.family G) W M := by
  refine ⟨h.family_patch hh hm,(h.family_weight hh.sub).trans (Nat.le_mul_of_pos_left _ hp),
    hh.width,?_⟩
  intro x y he
  obtain ⟨hx,hy⟩ := mem_product.mp (h.owned (hh.sub he))
  refine ⟨_,h.family_member he,hx,hy,?_⟩
  intro p hf ht
  have heq := h.shared (hh.sub he) (hh.sub hf) (hh.interior _ he) ht (Or.inl rfl)
  rw [heq]
  exact (mem_product.mp (h.owned (hh.sub hf))).2

theorem atlas_rev (hh : h.Refit C W G) (hm : C^2 ≤ M) (hp : 0 < M) :
    Atlas P (G.image Prod.swap) ((h.family G).image Prod.swap) W M := by
  refine ⟨?_,?_,hh.width,?_⟩
  · intro z hz
    obtain ⟨z',hz',rfl⟩ := mem_image.mp hz
    exact transpose_patch (h.family_patch hh hm _ hz')
  · rw [sum_image Prod.swap_injective.injOn]
    simp only [Prod.fst_swap,Prod.snd_swap]
    apply le_trans _ ((h.family_weight hh.sub).trans (Nat.le_mul_of_pos_left _ hp))
    exact le_of_eq (sum_congr rfl (fun _ _ => mul_comm ..))
  intro y x he
  have he' : (x,y) ∈ G := by
    obtain ⟨f,hf,hf'⟩ := mem_image.mp he
    have h₁ := congrArg Prod.swap hf'
    rw [Prod.swap_swap] at h₁
    rw [h₁] at hf
    exact hf
  obtain ⟨hx,hy⟩ := mem_product.mp (h.owned (hh.sub he'))
  refine ⟨_,mem_image_of_mem _ (h.family_member he'),hy,hx,?_⟩
  intro u hf ht
  have hf' : (u,y) ∈ G := by
    obtain ⟨f,hf,hf'⟩ := mem_image.mp hf
    have h₁ := congrArg Prod.swap hf'
    rw [Prod.swap_swap] at h₁
    rw [h₁] at hf
    exact hf
  rw [tick_symm P y x,tick_symm P y u] at ht
  have heq := h.shared (hh.sub he') (hh.sub hf') (hh.interior _ he') ht (Or.inr rfl)
  rw [heq]
  exact (mem_product.mp (h.owned (hh.sub hf'))).1

theorem hasAtlas (ho : Oriented E F) (hd : Dense P d G) (hh : h.Refit C W G)
    (hm : C^2 ≤ M) (hp : 0 < M) (hd' : d ≤ M) : HasAtlas P E M := by
  have hd₀ : P.card^2 ≤ M*G.card := hd.trans (Nat.mul_le_mul_right _ hd')
  rcases ho with ho|ho
  · exact ⟨G,hh.sub.trans ho,hd₀,_,_,h.atlas hh hm hp⟩
  refine ⟨G.image Prod.swap,?_,?_,_,_,h.atlas_rev hh hm hp⟩
  · intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    obtain ⟨f',hf',rfl⟩ := mem_image.mp (ho (hh.sub hf))
    rw [Prod.swap_swap]
    exact hf'
  rw [card_image_of_injective _ Prod.swap_injective]
  exact hd₀

end Geometry

end Directions.BandGap.Lift.TwoObserver.Selection
