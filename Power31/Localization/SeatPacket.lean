/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatLonely

/-!
# Six isolated edges in a calm group would form a remote packet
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

theorem portion_row (h : 5 < (portion P G H e true).card) :
    ∃ U : Finset ℂ, 6 ≤ U.card ∧ ∀ x ∈ U,
      (x,e.2) ∈ G ∧ tick P x e.2/H=time P e/H := by
  let V := portion P G H e true
  have hv : (V.image Prod.fst).card=V.card := by
    apply card_image_iff.mpr
    intro f hf g hg hfg
    exact Prod.ext hfg ((mem_filter.mp hf).2.1.trans (mem_filter.mp hg).2.1.symm)
  refine ⟨V.image Prod.fst,hv.symm ▸ h,?_⟩
  intro x hx
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
  obtain ⟨hf',hy,ht,_⟩ := mem_filter.mp hf
  rw [←hy] at *
  exact ⟨hf',ht⟩

theorem row_close (hs : 0 < H) (ht : tick P x e.2/H=time P e/H) :
    Close H (time P e) (tick P x e.2) := by
  have hh := same_block hs ht
  unfold delta at hh
  unfold Close
  omega

namespace Geometry

variable (h : Geometry P F K)

theorem lonely_packet (hs : G ⊆ F) (hc : ∀ e ∈ G, Calm P K C H e)
    (hl : ∀ e ∈ G, Bracket P F (2*R) e ∧ h.Lonely R e)
    (hh : 0 < H) (hr : H ≤ R) (hw : width C*H ≤ L)
    (he : e ∈ G) (hp : Plentiful P G H 5 e) : e ∈ packets P L L (R-1) := by
  obtain ⟨U,hu,hu'⟩ := portion_row (hp true)
  have hL := (Nat.le_mul_of_pos_left H (show 0 < width C from Nat.succ_pos _)).trans hw
  have hm (x) (hx : x ∈ U) : x ∈ lhs F := mem_image_of_mem Prod.fst (hs (hu' x hx).1)
  refine mem_filter.mpr ⟨(hc _ he).short.1,U,fun _ hx => h.narrow.inputs (hm _ hx),hu,?_,?_⟩
  · intro x hx
    refine ⟨(mem_offDiag.mp (hc _ (hu' x hx).1).short.1).2.2,?_⟩
    have ht := row_close hh (hu' x hx).2
    unfold Close time at *
    omega
  intro x hx u hU hn
  obtain ⟨hx',ht⟩ := hu' _ hx
  obtain ⟨hu',ht'⟩ := hu' _ hU
  constructor
  · intro hp'
    obtain ⟨ha,hb⟩ := hl _ hx'
    apply h.lonely_clear (hs hx') ha hb (hm _ hU) hn
    have hs' := row_close hh ht
    unfold Close time at *
    dsimp only
    omega
  refine ⟨time P e,⟨Nat.le_add_right ..,Nat.le_add_right ..⟩,?_⟩
  have hg := lane_of (e:=(u,e.2)) (f:=(x,e.2)) rfl (ht'.trans ht.symm)
  exact (Calm.distance h.clean hh (hc _ hu') (hc _ hx') hg ht.symm
    (Or.inl rfl) (Or.inl rfl)).trans (Int.ofNat_le.mpr hw)

end Geometry

end Directions.BandGap.Lift.TwoObserver.Selection
