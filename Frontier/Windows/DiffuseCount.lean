/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.DiffusePlot

/-!
# Subquadratic frequency of every rooted sparse-target diagram
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

variable {P : Flow Ω} {ω : Ω}

theorem HasRayPlots.count (hp : P.HasRayPlots ω) (hs : P.Single ω) (he : P.Separated ω)
    (hr : ∀ t a i, P.Sparse (P.root ω t a) (P.renumber ω t a i) ↔ P.Sparse ω i)
    (ht : Rich.TightClasses (P.together ω)) (hm : P.SmallPeers ω) (L C q : ℕ) :
    ∀ᶠ T in atTop, q * #{w ∈ range T ×ˢ range T | P.Diagram (P.root ω w.1 w.2) L C} < T^2 := by
  let D := C+1
  obtain ⟨J,b,hb⟩ := ht.ray_grid q (2*L+1) D
  have hD : Tendsto (fun n : ℕ => D*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by unfold D; rw [add_mul,one_mul]; exact Nat.le_add_left ..)
      tendsto_id
  filter_upwards [hb,hD.eventually (hm b),eventually_gt_atTop 0] with T hT hB hT'
  let I := (range T ×ˢ range T).filter fun w => P.Diagram (P.root ω w.1 w.2) L C
  have ha (w) (h : w ∈ I) : w.1 < T ∧ w.2 < T := by
    simpa only [mem_product,mem_range] using (mem_filter.mp h).1
  choose! x u y z hx hc hy hi using fun w (h : w ∈ I) =>
    Diagram.unpack (mem_filter.mp h).2 he hr (ha w h).1 (ha w h).2
  obtain ⟨Q,F,G,hg⟩ := hp J (D*T)
  let p (w : ℕ × ℕ) := (Q (x w),Q (y w))
  have hj : Set.InjOn p ↑I := by
    intro a ha' b hb' heq
    have h₁ : x a = x b :=
      hg.injective (hi _ ha').1 (hi _ hb').1 (congrArg Prod.fst heq)
    have h₂ : y a = y b :=
      hg.injective (hi _ ha').2.2.1 (hi _ hb').2.2.1 (congrArg Prod.snd heq)
    have hh := (hc a ha').1.2.1
    rw [h₁,h₂] at hh
    have h₃ := hs hh (hc b hb').1.2.1
    have hh' := hx a ha'
    rw [h₁,h₃,hx b hb'] at hh'
    exact Prod.ext (Int.ofNat_injective h₃) (Int.ofNat_injective hh'.symm)
  let Y := (Tail.axis (D*T)).image Q
  have hY : Y.card ≤ (2*D+1)*T := by
    apply card_image_le.trans
    rw [Tail.size_axis,add_mul (2*D),one_mul,mul_assoc]
    omega
  have hS : P.targets ω (D*T) ⊆ Tail.axis (D*T) := filter_subset ..
  have hB' := hg.open_targets (B:=((D+1)*T)/(b+1)) fun i hi =>
    (hB i hi).trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  have hG (t : ℕ) (_ : t < T) : (labels L F t).card ≤ 2*L+1 :=
    card_image_le.trans (Tail.size_axis _).le
  refine hT (Y:=Y) (s:=P.partner ω (D*T) Q) hS (hg.injective.mono (coe_subset.mpr hS))
    hg.trace_targets hB' (hg.free.mono (image_mono _ hS)) hY hG
    (fun w hw => (ha w hw).1) hj ?_
  intro w hw
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hi w hw
  exact ⟨mem_image_of_mem Q h₁,mem_image_of_mem Q (mem_filter.mpr ⟨h₃,hy w hw⟩),
    hg.clear_column he (hc w hw) h₁ h₂ h₃ h₄⟩

end Flow

end Directions.BandGap.Lift.Rank.Wild
