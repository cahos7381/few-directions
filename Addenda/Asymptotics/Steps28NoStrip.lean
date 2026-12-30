module

public import Addenda.Asymptotics.Steps28Strip

/-!
# No dispersed strip with a fixed finite set of real steps

Choose the finite family of anchors before separating the target velocities
from the anchor velocities. The constant in the final count may depend on
that separation. Only then do we select the finite list of cheap velocities.
-/

@[expose] public section
noncomputable section

open Finset Filter

namespace Directions.BandGap.Escape28.Clock.Steps

variable {α : Type} [Fintype α] {g : α → ℝ} {x y : ℕ → ℝ}

theorem ProperStrip.impossible (h : ProperStrip x y) (hs : Expressed g x y) : False := by
  classical
  obtain ⟨I,A,a,C,hc,hm,hobs⟩ := h.profile g
  obtain ⟨δ,hd,ha⟩ := h.spread (I.image x)
  obtain ⟨B,hB,hb⟩ := h.bound
  obtain ⟨D,hD⟩ := exists_nat_gt (2*B/δ)
  have hD' := ((div_lt_iff₀ hd).mp hD).le
  let M := C*2^a*3
  let Q := 2*(M*D)+1
  obtain ⟨U,hU⟩ := hc.scarce hm Q
  obtain ⟨ε,he,hz⟩ := h.spread U
  obtain ⟨N,⟨h₁,h₂⟩,hn⟩ := ((ha.and hz).and (eventually_gt_atTop (I.sup id))).exists
  obtain ⟨V,hV,hv,hfar⟩ := h₁
  obtain ⟨W,hW,hw,hw'⟩ := h₂
  let T := V ∩ W
  have hsize : N ≤ 2*T.card := by
    have hu := card_le_card (union_subset hV hW)
    rw [card_range] at hu
    have ht := card_union_add_card_inter V W
    unfold T
    omega
  have hi (i) (hit : i ∈ T) : i < N :=
    mem_range.mp (hV (mem_inter.mp hit).1)
  have hx (i) (hit : i ∈ T) (j) (hj : j ∈ I) : δ ≤ |x i-x j| :=
    hfar i (mem_inter.mp hit).1 _ (mem_image_of_mem _ hj)
  have hf (i) (hit : i ∈ T) := far_bound hB hd (fun j => (hb j).2) hD' (hi i hit)
  have hu (i) (hit : i ∈ T) : x i ∉ U := by
    intro hu
    have hp := hw' i (mem_inter.mp hit).2 _ hu
    rw [sub_self,abs_zero] at hp
    exact he.not_ge hp
  let z (i : ℕ) := ⌊y i/δ⌋
  have hq : Q*T.card ≤ M*(D*N) := by
    apply hU T x z (D*N) hu (fun i hit => (hf i hit).1)
    · intro i hit t ht
      apply hobs
      apply observation hs hd (hx i hit)
      intro j hj
      have hj' := (show j ≤ I.sup id from le_sup (f := id) hj).trans_lt hn
      exact ((hf i hit).2 j hj').trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hd.le)
    intro i hit j _ hij hne t ht
    have hdiff : y i ≠ y j := fun h' => hne (h.distinct i j hij h')
    exact hobs _ _ (difference hs hd (hx i hit) hij hdiff (same_bin _ _ ht hd))
  have ht : 0 < T.card := by omega
  unfold Q at hq
  linarith only [hq,ht,Nat.mul_le_mul_left (M*D) hsize]

theorem Strip.impossible (h : Strip x y) (hs : Expressed g x y) : False :=
  h.proper.impossible hs

end Directions.BandGap.Escape28.Clock.Steps
