/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.SeatPacket

/-!
# An exclusion criterion uniform in the observation family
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

def groupLength (D K q : ℕ) := 2*(4*(2*q))*(5+K)*(D+1)+1

structure Ready (P : Finset ℂ) (D K q L R : ℕ) : Prop where
  ambient : (lines P).card ≤ D*P.card
  short : 0 < K
  small : (4*q*(K*(2*(2*R)+1)))^2 ≤ P.card
  length : groupLength D K q ≤ R
  room : groupLength D K q ≤ P.card
  ranks : width (control K q)*groupLength D K q ≤ L
  rare : 4*(2*q)*(packets P L L (R-1)).card ≤ P.card^2

namespace Geometry

variable (h : Geometry P F K)

theorem small_bins (hr : Ready P D K q L R) (hs : E ⊆ F)
    (hb : ∀ e ∈ E, Bracket P F (2*R) e) :
    Saves P q E (fun e => h.Large (h.xi e.1)) := by
  let V := E.filter fun e => ¬h.Large (h.xi e.1)
  have hv : V ⊆ E := filter_subset _ _
  change q*V.card ≤ P.card^2
  by_contra! ht
  have hd : Dense P q V := ht.le
  let H := groupLength D K q
  have hh : 0 < H := Nat.succ_pos _
  have he (e) (he : e ∈ V) := h.narrow.short e (hs (hv he))
  obtain ⟨G,hg,hd',hg'⟩ := hd.select
    (h.lonely_trim (hv.trans hs) (fun _ h' => (mem_filter.mp h').2) hr.small)
    (saves_calm h.clean hh he hr.short _)
  have hp : Saves P (4*(2*q)) G (Plentiful P G H 5) :=
    plentiful_bound h.clean (fun _ h' => he _ (hg h')) hr.ambient hh hr.room
      (Nat.le_succ _)
  obtain ⟨U,hu,hd'',hu'⟩ := hd'.select hp (Saves.outside hr.rare G)
  obtain ⟨e,he'⟩ := card_pos.mp (Nat.pos_of_mul_pos_left
    ((pow_pos (hh.trans_le hr.room) 2).trans_le hd''))
  exact (hu' _ he').2 (h.lonely_packet ((hg.trans hv).trans hs) (fun _ h' => (hg' _ h').2)
    (fun _ h' => ⟨hb _ (hv (hg h')),(hg' _ h').1⟩) hh hr.length hr.ranks
    (hu he') (hu' _ he').1)

theorem large_bins (hd : Dense P d E) (hs : E ⊆ F) (hr : Ready P D K (4*(2*d)) L R) :
    ∃ G ⊆ E, Dense P (2*(2*d)) G ∧ ∀ e ∈ G, h.Large (h.xi e.1) := by
  have hh : 4*d*fringe K (2*R) ≤ P.card := by
    apply le_trans _ ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hr.small)
    unfold fringe
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨V,hv,hd',hb⟩ := dense_trim hd _ (h.pin_trim hs hh)
  obtain ⟨G,hg,hd'',hg'⟩ := dense_trim hd' _ (h.small_bins hr (hv.trans hs) hb)
  exact ⟨G,hg.trans hv,hd'',hg'⟩

end Geometry

end Directions.BandGap.Lift.TwoObserver.Selection
