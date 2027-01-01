/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Limit.PowerLimit
public import Frontier.Windows.DiffuseAtoms

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild.Drawing

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw Wiring
open Projection (spot point point_place place_live live Wide pairs Clean pair_iff)

/- From failure of a polynomial line alternative to a nonconstant Wild limit.
The normalization preserves the true column order in the chosen closed chart. -/

open Turn28 Wiring.Sectors

def PowerChief (D : ℕ) : Prop :=
  ∃ k N : ℕ, 0 < k ∧ ∀ P : Finset ℂ, N ≤ P.card → (lines P).card ≤ D * P.card →
    ArbitraryChief P D ∨
      ∃ X ⊆ P, Collinear ℝ (X : Set ℂ) ∧ P.card ≤ X.card ^ k

def SmallGP (P : Finset ℂ) (J : ℕ) : Prop :=
  ∀ X ⊆ P, General X → J*X.card ≤ P.card

variable {D b J : ℕ} {P : Finset ℂ}

theorem SmallGP.affine (hg : SmallGP P J) (F : PlaneMap) : SmallGP (P.image F) J := by
  intro X hx hX
  have hi := image_mono F.symm hx
  rw [image_affine_symm] at hi
  have hh := hg _ hi (hX.image_affine F.symm)
  rwa [card_image_of_injective _ F.symm.injective,
    ←card_image_of_injective P F.injective] at hh

theorem normalize_gp (hb : LineBound P b) (hg : SmallGP P J) :
    ∃ S : Finset ℂ, S.card = P.card ∧ (lines S).card = (lines P).card ∧
      SmallGP S J ∧ Projection.Clean S ∧ LineBound S b ∧ Wide S ∧ ∀ y ∈ S, ‖y‖ ≤ 1 := by
  obtain ⟨F,hF⟩ := Projection.shrink P
  obtain ⟨u,hu,hr,hw⟩ := Projection.rotate_once (P.image F)
  refine ⟨_,(Turn28.card hu _).trans (card_image_of_injective _ F.injective),
    (lines_card hu _).trans (card_lines_affine F P),?_,hr,
    (hb.image_affine F).image_affine (multiplyBy u (ne_zero hu)),hw,Turn28.bounded hu hF⟩
  exact (hg.affine F).affine (multiplyBy u (ne_zero hu))

theorem counter_sheet (hd : 2 ≤ D) (hf : ¬PowerChief D) (j : ℕ) :
    ∃ P : Finset ℂ, ∃ b : ℕ, j+2 ≤ P.card ∧ (lines P).card ≤ D*P.card ∧
      Projection.Clean P ∧ Wide P ∧ (∀ y ∈ P, ‖y‖ ≤ 1) ∧ SmallGP P (j+1) ∧
      LineBound P b ∧ 144*b ≤ P.card ∧ b^(j+2) < P.card := by
  obtain ⟨M,hM⟩ := linear_chief.dense hd (Nat.succ_pos j)
  unfold PowerChief at hf
  push Not at hf
  obtain ⟨P,hn,hm,ha,hx⟩ := hf (j+2) (M+j+144^2+2) (by omega)
  have hg : SmallGP P (j+1) := by
    intro X hs hX
    exact (lt_of_not_ge fun hh => ha (hM _ (by omega) hm X hs hX hh)).le
  let b := rootBound (j+1) P.card - 1
  have hp : 0 < rootBound (j+1) P.card := by
    have hi := Nat.find_spec (exists_root (j+1) P.card)
    change P.card ≤ rootBound (j+1) P.card ^ (j+1+1) at hi
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh, zero_pow (by omega : j+1+1 ≠ 0)] at hi
    omega
  have ht : b^(j+2) < P.card := small_root (L:=j+1) (by unfold b; omega)
  have hb : LineBound P b := by
    intro X hs hX
    by_contra! h
    have hh : rootBound (j+1) P.card ≤ X.card := by unfold b at h; omega
    have hi : P.card ≤ rootBound (j+1) P.card ^ (j+2) :=
      Nat.find_spec (exists_root (j+1) P.card)
    exact (hx X hs hX).not_ge (hi.trans (Nat.pow_le_pow_left hh _))
  have hs : 144*b ≤ P.card := by
    rcases le_or_gt b 144 with he|he
    · exact (Nat.mul_le_mul_left 144 he).trans (by omega)
    apply le_trans (Nat.mul_le_mul_right b he.le)
    rw [←pow_two]
    exact (Nat.pow_le_pow_right (by omega) (show 2 ≤ j+2 by omega)).trans ht.le
  obtain ⟨S,he,hl,hg',hc,hb',hw,hS⟩ := normalize_gp hb hg
  exact ⟨S,b,by omega,by rwa [hl,he],hc,hw,hS,hg',hb',by omega,by omega⟩

theorem counter_boards (hd : 2 ≤ D) (hf : ¬PowerChief D) :
    ∃ P : ℕ → Finset ℂ, Boards P 524288 ∧ SlowLines P D ∧
      ThinTraces P ∧ (∀ n, Wide (P n)) := by
  choose P b hn hm hc hw hB hg hb hs ht using counter_sheet hd hf
  have hy : Tendsto (fun n => (P n).card) atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_add_right i 2).trans (hn i)) tendsto_id
  have h₂ (n : ℕ) : 2 ≤ (P n).card := by have := hn n; omega
  have hr (n : ℕ) : (P n).card ≤ 524288*count (P n) :=
    (Sheet.mk _ (hc n) (hB n)).count_supply (h₂ n) (hs n) (hb n) (hw n)
  have hp (n : ℕ) : 0 < count (P n) := by have := hr n; have := h₂ n; omega
  have hy' : Tendsto (fun n => count (P n)) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [hy.eventually (eventually_ge_atTop (524288*N))] with n hh
    have := hr n
    omega
  have hh : Subpower b (fun n => (P n).card) := by
    intro k
    filter_upwards [eventually_ge_atTop k] with n hkn
    by_cases he : b n = 0
    · have hu := Nat.pow_le_pow_left (show b n ≤ 1 by omega) k
      rw [one_pow] at hu
      exact hu.trans_lt (h₂ n)
    exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero he) (show k ≤ n+2 by omega)).trans_lt (ht n)
  refine ⟨P,⟨h₂,hc,?_,hy,hp,hy',?_⟩,⟨⟨b,hb,subpower_shift hy hh 1
    (Eventually.of_forall fun _ => le_rfl)⟩,hm⟩,?_,hw⟩
  · exact fun n y hy => (hB n y hy).trans (by norm_num)
  · intro n
    rw [abs_of_pos (by norm_num)]
    exact_mod_cast hr n
  intro r
  filter_upwards [eventually_ge_atTop r] with n hnr X hx hx'
  exact (Nat.mul_le_mul_right _ (show r ≤ n+1 by omega)).trans (hg n X hx.sub hx')

end Directions.BandGap.Lift.Rank.Wild.Drawing
