module

public import Directions.Margin.Mantle27TorusIntegralPhase

/-!
# A second sign coincidence is necessary to exceed thirty-six
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

variable {A : Frame} {F : Fibre} {S : Finset (ℂ × ℂ)} {h : ℕ} {d e f D : ℂ}

theorem twin_separated36 (hh : 0 < h)
    (ha : A.r = 0) (hp : A.R = twin)
    (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (h₀ : A.R.eval 0 ≠ 0) (hr : A.Rigid) (hc : A.price = 8)
    (heq : twinEquation A.F d e f D)
    (hArc : Arcs S Prod.fst Prod.snd h)
    (he : ∀ p ∈ S, A.F.Holds p.1 p.2) (hn : ¬ A.F.Splits)
    (hno : ∀ p ∈ S, ∀ q ∈ S, p.1 ≠ q.1⁻¹)
    (hqt : ∀ p ∈ S, p.1^2 ≠ -1)
    (hcut : ¬ ((signSet A.F S 1 (-1)).Nonempty ∧ (signSet A.F S (-1) (-1)).Nonempty)) :
    S.card ≤ 36 := by
  have hx : ∀ p ∈ S, p.1 ≠ 0 := fun p hp => unit_ne (hArc.left p hp)
  have hy : ∀ p ∈ S, p.2 ≠ 0 := fun p hp => unit_ne (hArc.right p hp)
  have hw {s t : ℂ} (hs : Sign s) :
      let U := signSet A.F S s t
      let W := U ∪ U.image mirror
      W.card = U.card*2 ∧
        ∀ p ∈ W, A.F.Holds p.1 p.2 ∧ A.F.Holds (s*p.1) (t*p.2) ∧
          p.1 ≠ 0 ∧ p.2 ≠ 0 := by
    intro U W
    have hu : U ⊆ S := filter_subset ..
    refine ⟨mirror_double (fun p hp q hq => hno p (hu hp) q (hu hq)),?_⟩
    intro p hp
    have hv := close_sign heq (fun p hp => he p (hu hp)) (fun p hp => hx p (hu hp))
      (t:=t) hs (fun _ hp => (mem_filter.mp hp).2) p hp
    refine ⟨hv.1,hv.2,?_⟩
    rcases mem_union.mp hp with hp|hp
    · exact ⟨hx p (hu hp),hy p (hu hp)⟩
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact ⟨inv_ne_zero (hx q (hu hq)),hy q (hu hq)⟩
  have h₁ : (signSet A.F S (-1) 1).card ≤ 0 := by
    suffices signSet A.F S (-1) 1 = ∅ by simp [this]
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp,hg⟩ := mem_filter.mp hp
    apply hqt p hp
    have ht := flip_axis (by norm_num : (-1:ℂ) ≠ 0) hD (hx p hp) (hy p hp)
      ((heq _ _).mp (he p hp)) ((heq _ _).mp (by simpa using hg))
    simpa using ht
  have h₂ : (signSet A.F S 1 (-1)).card ≤ 2 := by
    obtain ⟨hcard,hall⟩ := hw (s:=1) (t:=-1) (.inl rfl)
    have h := second_axis_card (by norm_num : (-1:ℂ) ≠ 0)
      (by norm_num : (-1:ℂ) ≠ 0) hd hf hD (b:=2) (e:=e) (.inl (by norm_num))
      (fun p hp => (hall p hp).2.2.1) (fun p hp => (hall p hp).2.2.2)
      (fun p hp => (heq _ _).mp (hall p hp).1)
      (fun p hp => (heq _ _).mp (by simpa using (hall p hp).2.1))
    omega
  have h₃ : (signSet A.F S (-1) (-1)).card ≤ 4 := by
    obtain ⟨hcard,hall⟩ := hw (s:=-1) (t:=-1) (.inr rfl)
    have h := Frame.signed_card h₀ hr hn (fun p hp => (hall p hp).1)
      (fun p hp => (hall p hp).2.2.2) (s:=-1) (t:=-1) (.inr rfl) (.inr rfl)
      (by norm_num) (fun p hp => (hall p hp).2.1)
    omega
  obtain ⟨u,v,hu,hv,hsc⟩ := hArc.scales
  let U := signSet A.F S 1 (-1)
  let V := signSet A.F S (-1) (-1)
  have hsum : U.card+V.card ≤ 4 := by
    change U.card ≤ 2 at h₂
    change V.card ≤ 4 at h₃
    by_cases ht : 0 < U.card
    · have hv : ¬0 < V.card := fun h => hcut ⟨card_pos.mp ht,card_pos.mp h⟩
      omega
    omega
  have hb := sum_signs (n:=32) h₁ (show U.card ≤ U.card from le_rfl)
    (show V.card ≤ V.card from le_rfl) (fun _ hs hs' =>
      Frame.free32 hh ha hp hd hf hD heq (fun p h => he p (hs h)) hs' hu hv
        (fun p h => hsc p (hs h)))
  omega

end Directions.Biquad
