/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.DropTwin
public import Directions.Occupancy.GapFive

/-!
# Exact spectra over arbitrary real subfields through 2n−5

The last two direction counts require a third geometric family only at
2n−6. Its basic polygon has n−2 vertices and the poles add no field cost.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Phase Corona Literal

def Five : Prop :=
  ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
    (lines P).card ≤ 2*P.card → ∃ F : PlaneMap, Alternatives (P.image F)

def SpectrumFive (K : IntermediateField ℚ ℝ) (n m : ℕ) : Prop :=
  SpectrumTest K n m ∨ (m+6=2*n ∧ Even n ∧ Admissible K (n-2))

def OrderFive (n m t : ℕ) : Prop :=
  SpectralOrder n m t ∨ (m+6=2*n ∧ Even n ∧ t=n-2)

variable {P : Finset ℂ} {n m t d : ℕ} {K : IntermediateField ℚ ℝ}

theorem spectrum_disc (hp : Over K P) (hg : General P) (he : EllipseOrCentre P)
    (hn : 147 ≤ P.card) (hm : (lines P).card+5 ≤ 2*P.card) :
    SpectrumTest K P.card (lines P).card := by
  rcases he.cases with ⟨F,hF⟩|⟨p,hp',e⟩
  · have hu : UnitSet (P.image F) := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact hF _ hy
    have hn' := card_image_of_injective P F.injective
    have hm' := card_lines_affine F P
    obtain ⟨h,k,hx,hl,hb,_⟩ := period_frame hu (by omega)
    rw [hn'] at hl
    rw [hm'] at hb
    have hk : 0<k := Nat.pos_of_ne_zero (fun hk => by rw [hk,zero_mul] at hl;omega)
    refine .inl ⟨k,h,hk,?_,hl,hb⟩
    apply hp.admissible F (by omega) hx.periodic (Subset.refl _)
    rw [card_codes_affine,←card_lines]
    have := directions_pos (P:=P) (by omega)
    omega
  obtain ⟨q,h,hs,ht⟩ := centred_cyclic_five hg hp' e hn hm
  obtain ⟨he,hq,ho,hu⟩ := hs.parameters
  exact .inr ⟨q,h,⟨he,hq,ho,hu,ht⟩,hp.pattern_order hs⟩

theorem spectrum_alternatives (hp : Over K P) (hg : General P)
    (hn : 10^6 ≤ P.card) (hm : (lines P).card+5 ≤ 2*P.card)
    (ha : ∃ F : PlaneMap, Alternatives (P.image F)) :
    SpectrumFive K P.card (lines P).card := by
  obtain ⟨F,hF⟩ := ha
  have hc := card_image_of_injective P F.injective
  have hl := card_lines_affine F P
  have hg' := hg.image_affine F
  rcases hF.five hg' (by omega) (by omega) with hd|⟨p,t,ho,_⟩
  · exact .inl (spectrum_disc hp hg ⟨F,fun _ hx => hd _ (mem_image_of_mem F hx)⟩ (by omega) hm)
  obtain ⟨he,hv⟩ := ho.twin hg' (by omega) (by omega)
  have h₁ := hv.direction_count
  have h₂ := hv.card
  rw [←he,hl,hc] at h₁
  rw [←he,hc] at h₂
  exact .inr ⟨h₁,by rw [h₂];exact hv.even.add (by decide),
    by rw [h₂,Nat.add_sub_cancel];exact twin_admissible hv (by omega) hp he⟩

theorem SpectrumFive.field (hs : SpectrumFive K n m) (hn : 9 ≤ n) (hm : m+5≤2*n) :
    FieldCount K n m := by
  rcases hs with h|⟨h₁,h₂,h₃⟩
  · exact h.field hm
  exact twin_field hn h₁ h₂ h₃

theorem SpectrumFive.order (hs : SpectrumFive K n m) :
    ∃ t, OrderFive n m t ∧ Admissible K t := by
  rcases hs with h|⟨h₁,h₂,h₃⟩
  · obtain ⟨t,ht,ha⟩ := h.order
    exact ⟨t,.inl ht,ha⟩
  exact ⟨_,.inr ⟨h₁,h₂,rfl⟩,h₃⟩

theorem OrderFive.realize (hs : OrderFive n m t) (hd : t.totient ≤ 2*d)
    (hn : 9 ≤ n) (hm : m+5≤2*n) : HasCount FieldCount n m d := by
  rcases hs with h|⟨h₁,h₂,rfl⟩
  · exact h.realize hd hm
  obtain ⟨K,hK,ha,he⟩ := least_trace_field (by omega : 4 ≤ n-2)
  exact ⟨K,hK,by omega,twin_field hn h₁ h₂ ha⟩

theorem Five.spectrum (h : Five) :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → m + 5 ≤ 2*n → ∀ K : IntermediateField ℚ ℝ,
      (FrameCount K n m ↔ SpectrumFive K n m) ∧
      (FieldCount K n m ↔ SpectrumFive K n m) := by
  obtain ⟨N,hN⟩ := h
  refine ⟨max N (10^6),?_⟩
  intro n m hn hm K
  have hf : FrameCount K n m → SpectrumFive K n m := by
    rintro ⟨P,rfl,hg,hp,rfl⟩
    rw [card_slopes] at hm ⊢
    have he := no_three_iff.mp hg
    exact spectrum_alternatives hp he (by omega) hm (hN P he (by omega) (by omega))
  have ht : SpectrumFive K n m → FieldCount K n m := fun hw => hw.field (by omega) hm
  exact ⟨⟨hf,fun hw => (ht hw).frame⟩,fun hw => hf hw.frame,ht⟩

theorem Five.degree_spectrum (h : Five) :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → m + 5 ≤ 2*n → ∀ d : ℕ,
      (HasCount FrameCount n m d ↔ ∃ t, OrderFive n m t ∧ t.totient ≤ 2*d) ∧
      (HasCount FieldCount n m d ↔ ∃ t, OrderFive n m t ∧ t.totient ≤ 2*d) := by
  obtain ⟨N,hN⟩ := h.spectrum
  refine ⟨max N 9,?_⟩
  intro n m hn hm d
  have hf : HasCount FrameCount n m d → ∃ t, OrderFive n m t ∧ t.totient ≤ 2*d := by
    rintro ⟨K,hK,hd,he⟩
    obtain ⟨t,ht,ha,w,hw,htrace⟩ := ((hN n m (by omega) hm K).1.mp he).order
    have hp := Nat.le_of_dvd (by have := Module.finrank_pos (R:=ℚ) (M:=K);omega)
      (degree_dvd K (by omega) hw htrace)
    exact ⟨t,ht,by omega⟩
  have ht : (∃ t, OrderFive n m t ∧ t.totient ≤ 2*d) → HasCount FieldCount n m d := by
    rintro ⟨t,ht,hφ⟩
    exact ht.realize hφ (by omega) hm
  exact ⟨⟨hf,fun he => (ht he).frame⟩,fun he => hf he.frame,ht⟩

end Directions.BandGap.Lift.Drop
