/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Scales.TransferAtlas
public import Power31.Scales.ScaleChoice

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# Common scales from a localized cover
-/

open Wiring Angles Rank.Wild.Drawing

variable {P X Y : Finset ℂ} {A C B D m q x y i j d h H k M N u v w b r s T S J a : ℕ}
  {G E : Finset ℕ} {F Λ : ℝ} {Z : Table} {f : ℕ → ℝ} {L W Q : ℕ} {U V : Finset (ℂ × ℂ)} {Zs : Products} {R : ℝ}


def cut (C A B H t : ℕ) := max (B^2) (max (A*(H*t)) (precision C*(12*t)))

structure Adequate (n C A a B H k M b m L : ℕ) : Prop where
  target : (B+1)^M < b
  lower : A*(B+1) ≤ b
  depth : frame A a H k ≤ 2^m
  top : factor A a*k*stride b m L ≤ n
  cover : (H*stride b m L)^4 ≤ n
  spare : C*(cut C A B H (stride b m L))^2 < n

theorem Adequate.selected (h : Adequate P.card C A a B H k M b m L)
    (hall : Allocation C (precision C) A R)
    (hc : Rank.Projection.Clean P) (hl : LineBound P B)
    (hat : Atlas P U Zs W C) (hu : P.card^2 ≤ C*U.card)
    (hF : 1 ≤ F) (ha : F ≤ a) (hA : 0 < A) (hk : 0 < k)
    (hL : 0 < L) (hR : precision C*R ≤ L) :
    ∃ V ⊆ U, P.card^2 ≤ 2*(C+1)*V.card ∧ ∃ T S, (B+1)^M < S ∧ S ≤ P.card ∧
      S ≤ factor A a*k*T ∧ Gate P V H T S k F 4 := by
  have hb : 0 < b := (Nat.zero_le _).trans_lt h.target
  have hp : 0 < P.card := (Nat.zero_le _).trans_lt h.spare
  have hr (Z : Finset ℂ × Finset ℂ) (hz : Z ∈ Zs) :
      ∃ V, Run P Z.1 Z.2 H b m L k A a (precision C) F V := by
    have hpatch := hat.patch Z hz
    have hh : cut C A B H (stride b m L) ≤ min Z.1.card Z.2.card := by
      by_contra! hn
      have hle := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hn.le 2)
      exact h.spare.not_ge (hpatch.large.trans hle)
    rw [cut,max_le_iff,max_le_iff] at hh
    exact patch_run hall hpatch hc hl hh.1 hb h.lower h.depth hh.2.1 hh.2.2 hF ha hA hk hR
  have hw : H*stride b m L ≤ W := by
    by_contra! hn
    exact (Nat.pow_lt_pow_left hn (by decide : 4 ≠ 0)).not_ge (h.cover.trans hat.width)
  have hJ := factor_pos (show 0 < a by
    exact_mod_cast (show (0:ℝ) < a by linarith)) hA
  obtain ⟨V,hv,hd,T,ht,ht',hg⟩ := atlas_selection hat hu hr hp hb hL hJ hk hw
  have hs : b ≤ factor A a*k*T := ht.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hJ hk))
  exact ⟨V,hv,hd,T,_,h.target.trans_le hs,(Nat.mul_le_mul_left _ ht').trans h.top,le_rfl,hg⟩

theorem Adequate.choice (h : Adequate P.card C A a B H k M b m L)
    (hall : Allocation C (precision C) A R)
    (hc : Rank.Projection.Clean P) (hl : LineBound P B)
    (hlocal : ∀ E ⊆ P.offDiag, P.card^2 ≤ q*E.card → HasAtlas P E C)
    (hF : 1 ≤ F) (ha : F ≤ a) (hA : 0 < A) (hk : 0 < k)
    (hL : 0 < L) (hR : precision C*R ≤ L) :
    ChoiceAt P H B q (2*(C+1)) (factor A a) k M F := by
  intro E he hd
  obtain ⟨U,hU,hu,Zs,W,hat⟩ := hlocal E he hd
  obtain ⟨V,hv,hv',hr⟩ := h.selected hall hc hl hat hu hF ha hA hk hL hR
  exact ⟨V,hv.trans hU,hv',hr⟩

end Directions.BandGap.Lift.Polar
