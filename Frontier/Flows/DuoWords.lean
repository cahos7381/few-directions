/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.DuoAnchors

/-!
# An angular dictionary for short three-ray records
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

open Bands _root_.Directions.BandGap.Lift.Duo Views.Spread Observers

variable {P : Flow Ω} {ω : Ω} {N R H T J : ℕ} {Q D : ℤ → ℂ} {G : Set ℂ}
  {x y z u v t : ℤ} {X Y : Finset ℤ} {E : Finset (ℤ × ℤ)}
  {a b c d : ℂ} {u₁ u₂ : ℤ → ℤ} {F : Finset (ℂ × ℂ)} {f g : ℂ → ℂ}

def raysCode (f g : ℂ → ℂ) (p : ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (code (p.2-p.1),code (p.2-f p.1),code (p.2-g p.1))

theorem code_to_ray (ha : b ≠ a) (hc : d ≠ c) (h : code (b-a) = code (d-c)) :
    Directions.ray (a-b) = Directions.ray (c-d) := by
  rw [ray_swap a b ha.symm,ray_swap c d hc.symm]
  exact (det_iff_ray ha hc).mp ((code_eq_iff_det (sub_ne_zero.mpr ha)
    (sub_ne_zero.mpr hc)).mp h)

theorem rays_count (h : Sample F f g) :
    (F.image (word f g)).card ≤ (F.image (raysCode f g)).card := by
  convert! Sift.codebook (X:=F) (f:=word f g) (Q:=F.image (raysCode f g)) (fun p q => raysCode f g p = q) (by
    exact fun p hp => ⟨_,mem_image_of_mem _ hp,rfl⟩) (by
    rintro ⟨a,b⟩ hp ⟨c,d⟩ hq i _ ha hb
    obtain ⟨h₁,h₂,h₃⟩ := Tri.outside (h.legal hp)
    obtain ⟨u₁,u₂,u₃⟩ := Tri.outside (h.legal hq)
    have he := ha.trans hb.symm
    simp only [raysCode,Prod.mk.injEq] at he
    exact Prod.ext (code_to_ray h₁ u₁ he.1) (Prod.ext
      (code_to_ray h₂ u₂ he.2.1) (code_to_ray h₃ u₃ he.2.2))) using 1
  congr! 2

def book (D : ℤ → ℂ) (T H : ℕ) :=
  (Tail.axis T ×ˢ Tail.axis H ×ˢ Tail.axis H).image fun p =>
    (D p.1,D (p.1+p.2.1),D (p.1+p.2.2))

theorem book_card (ht : 0<T) : (book D T H).card ≤ 3*(2*H+1)^2*T := by
  apply card_image_le.trans
  rw [card_product,card_product,Tail.size_axis,Tail.size_axis,sq,mul_right_comm 3]
  exact (Nat.mul_le_mul_right _ (show 2*T+1 ≤ 3*T by omega)).trans_eq (by ring)

theorem RayPlot.words (h : P.RayPlot ω J N Q D G) (he : P.Separated ω)
    (hd : P.Travelling ω) (ht : 0<T) (hs : E ⊆ P.exchanges ω N T)
    (hr : P.LocalRow ω N R u₁ u₂)
    (hf : ∀ p ∈ E, P.Screen ω N R H p.1 p.2) :
    ((E.image (paired Q)).image (word (branch Q N u₁) (branch Q N u₂))).card ≤ 3*(2*H+1)^2*T := by
  apply (rays_count (h.record he hs hr hf)).trans
  apply le_trans _ (book_card (D:=D) ht)
  apply card_le_card
  intro w hw
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hp
  obtain ⟨hm,hv,ht'⟩ := mem_filter.mp (hs hxy)
  obtain ⟨hx,hy⟩ := mem_product.mp hm
  obtain ⟨hu,hz,_⟩ := hr x (hf _ hxy).1
  obtain ⟨hu,hu',hu''⟩ := mem_filter.mp hu
  obtain ⟨hz,hz',hz''⟩ := mem_filter.mp hz
  dsimp only at hx hy hv ht'
  have hx' := h.reads hx hy (hd.contacts hv)
  have h₁ := h.reads hu hy (hd.contacts (hu'.trans_ne hv))
  have h₂ := h.reads hz hy (hd.contacts (hz'.trans_ne hv))
  have hq : Quick (P.speed ω) (P.contact ω) R H x y := (hf _ hxy).2
  have h₃ := hq hu' rfl hu'' (by simp)
  have h₄ := hq hz' rfl hz'' (by simp)
  refine mem_image.mpr ⟨(P.contact ω x y,P.contact ω (u₁ x) y-P.contact ω x y,
    P.contact ω (u₂ x) y-P.contact ω x y),mem_product.mpr
    ⟨ht',mem_product.mpr ⟨mem_Icc.mpr (by dsimp only;omega),mem_Icc.mpr (by dsimp only;omega)⟩⟩,?_⟩
  simp only [raysCode,paired,h.branch_at u₁ hx,h.branch_at u₂ hx,add_sub_cancel,hx',h₁,h₂]

end Flow

end Directions.BandGap.Lift.Rank.Wild
