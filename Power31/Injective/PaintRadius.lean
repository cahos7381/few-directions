/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.PaintTrial

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open _root_.Lift30
open Rich.Witness

namespace Bands
variable {L : ℝ} {d m n K : ℕ} {J : Finset ℤ}
  {a b : labels x L} {p q r : people x L} {P : Finset (people x L)}

variable {Z S : ℝ}

namespace Kit
variable {D : Kit x L} {n : ℕ}

variable {W : Set (labels x L)} {Y : Set (people x L)} {C : Fin 6 → Finset (people x L)}
  {i₀ i₁ i₂ : Fin 6} {f : Fin 6 → people x L}

variable {A U : people x L → ℝ} {c : labels x L → ℝ} {H R : ℝ}

variable {δ ε : ℝ}

attribute [local irreducible] velocity
namespace Packet
variable {F : Packet D} {π : ProbabilityMeasure MacroPoint}

open Walking
variable {j k i t a₀ : ℤ} {y : Scene B} {ν : ProbabilityMeasure (Scene B)}

theorem squash_le {s H : ℝ} (h : |s| ≤ H) : |squash s| ≤ squash H := by
  have h₁ := squash_strict.monotone h
  rw [squash,abs_div,abs_of_pos (show 0 < 1+|s| by positivity)]
  rwa [squash,abs_abs] at h₁

def cavity (B H : ℝ) : Set (Scene B) :=
  {y | |hue y 0 0| ≤ squash (8*H) ∧ |hue y 0 1| ≤ squash (8*H)}

theorem cavity_closed (B H : ℝ) : IsClosed (cavity B H) :=
  (isClosed_le (hue_cont (B:=B) 0 0).abs continuous_const).inter
    (isClosed_le (hue_cont (B:=B) 0 1).abs continuous_const)

theorem cavity_inside (hy : y ∈ cavity B H) : Walking.regular y 0 := by
  have hh : squash (8*H) < 1 := (le_abs_self _).trans_lt (squash_bound _)
  exact ⟨hy.1.trans_lt hh,hy.2.trans_lt hh⟩

def scatter (F : Packet D) (n : ℕ) (E : Finset (people x L)) :=
  (F.span n ×ˢ E).image fun w => (w.1,(system B).rank x w.1 w.2)

theorem scatter_small (F : Packet D) (n : ℕ) {E : Finset (people x L)} (he : 0 < ε)
    (hE : (E.card:ℝ) ≤ ε*F.size n) :
    ((F.scatter n E).card:ℝ) ≤ ε*(Tail.box (5*F.N n)).card := by
  have h₁ : (F.scatter n E).card ≤ (F.span n).card*E.card :=
    (card_image_le.trans (le_of_eq (card_product ..)))
  have hh : F.size n ≤ ((F.span n).card:ℝ) := by
    unfold span size
    rw [Tail.size_axis]
    exact_mod_cast (show F.N n ≤ 2*(5*F.N n)+1 by omega)
  have hh' := hE.trans (mul_le_mul_of_nonneg_left hh he.le)
  rw [Tail.box,card_product,Nat.cast_mul]
  have hm : ((F.scatter n E).card:ℝ) ≤ (F.span n).card * (E.card:ℝ) := by exact_mod_cast h₁
  exact (hm.trans (mul_le_mul_of_nonneg_left hh' (by positivity))).trans
    (le_of_eq (mul_left_comm ..))

theorem cavity_in (h : F.Screen n) (hH : 1 ≤ H) {E : Finset (people x L)}
    (he : ∀ p : people x L, |high x L p| ≤ 13*F.N n → p ∉ E →
      MarkBound (F.A n) (F.U n) H p) (hj : j ∈ F.span n) (hk : k ∈ F.span n)
    (hw : (j,k) ∉ F.scatter n E) :
    (move B).root (decorate L x (F.paint n)) j k ∈ cavity B H := by
  change |hue _ _ _| ≤ _ ∧ |hue _ _ _| ≤ _
  rw [dec_hue,dec_hue,add_zero,paint_amp,paint_level]
  apply And.intro <;> apply squash_le
  all_goals
    by_cases hi : source x j k ∈ people x L
    · let p : people x L := ⟨_,hi⟩
      have hp : (system B).rank x j p = k := rank_source x j k
      have hs := h.on (p:=p) hj (by rwa [hp])
      have hn : p ∉ E := by
        intro hE
        exact hw (mem_image.mpr ⟨(j,p),mem_product.mpr ⟨hj,hE⟩,Prod.ext rfl hp⟩)
      obtain ⟨ha,hu⟩ := he p (by unfold screened at hs; linarith [F.size_pos n]) hn
      first
      | change |F.amp n p| ≤ 8*H
        rw [amp_in]
        linarith
      | change |F.levelAt n j p| ≤ 8*H
        rw [level_in]
        have hh := abs_sub (F.U n p) (F.stamp n j * F.A n p)
        rw [abs_mul] at hh
        linarith only [hh,hu,hH,mul_le_mul (h.stamp_le hj) ha (abs_nonneg _) (by norm_num)]
    · simp [levelAt,topMark,amp,hi]
      linarith

end Packet

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
