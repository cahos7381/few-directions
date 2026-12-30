/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.FixedSymmetry
/-!
# At two consecutive exceptional sizes deletion and completion preserve every direction
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q : Finset ℂ} {p : ℂ}

theorem Polar.mono (h : Polar P t) (hs : Q⊆P) : Polar Q t := by
  obtain ⟨F,p,hv,hh⟩ := h
  exact ⟨F,p,hv,(image_mono F hs).trans hh⟩

theorem Polar.over (h : Polar P t) (ha : Admissible K t) : General P ∧ Over K P := by
  obtain ⟨F,p,hv,hs⟩ := h
  have hg := (hv.general.mono hs).image_affine F.symm
  rw [image_affine_symm] at hg
  obtain ⟨T,hT⟩ := twin_chart hv ha
  have hf : ∀ z∈P.image (F.trans T), PointOver K z := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact hT _ (mem_image_of_mem T (hs (mem_image_of_mem F hx)))
  obtain ⟨G,hG⟩ := of_coordinates hf
  rw [image_image] at hG
  exact ⟨hg,(F.trans T).trans G,hG⟩

theorem Polar.symmetry (h : Polar P t) (hc : P.card=t+2) : ∃ c, Paired P c := by
  obtain ⟨F,p,hv,hs⟩ := h
  have he := eq_of_subset_of_card_le hs
    (by rw [card_image_of_injective _ F.injective,hc,hv.card])
  have hh := (twin_paired hv).image F.symm
  rw [←he,image_affine_symm] at hh
  exact ⟨_,hh⟩

theorem same_lines (hs : P⊆Q) (hm : (lines Q).card≤(lines P).card) : lines P=lines Q := by
  refine eq_of_subset_of_card_le (image_mono _ ?_) hm
  intro ab hab
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hab
  exact mem_offDiag.mpr ⟨hs hx,hs hy,hne⟩

theorem same_field (hp : Over K P) (hs : P⊆Q) (hm : (lines Q).card≤(lines P).card) : Over K Q := by
  obtain ⟨F,hF⟩ := hp
  have hh : slopes (P.image F)=slopes (Q.image F) := by
    refine eq_of_subset_of_card_le ?_ (by
      rw [card_slopes,card_slopes,card_lines_affine,card_lines_affine]
      exact hm)
    intro x hx
    obtain ⟨a,ha,b,hb,hn,he⟩ := mem_slopes.mp hx
    exact mem_slopes.mpr ⟨a,image_mono F hs ha,b,image_mono F hs hb,hn,he⟩
  rw [hh] at hF
  exact ⟨F,hF⟩

def LastWinner (K : IntermediateField ℚ ℝ) (t : ℕ) (P : Finset ℂ) : Prop :=
  General P ∧ Over K P ∧ (lines P).card=2*t-2

theorem Five.last_winner (h : Five) :
    ∃ N : ℕ, ∀ t : ℕ, N≤t → 6∣t → ∀ w : ℂ, IsPrimitiveRoot w t →
      ∀ r, 1≤r → r≤2 → ∀ P : Finset ℂ, P.card=t+r →
        (LastWinner (realCyclo w) t P ↔ Polar P t) := by
  obtain ⟨N,hN⟩ := h.last_polar
  refine ⟨max N 6,?_⟩
  intro t hn hd w hw r hr hr' P hc
  have hh := hN t (by omega) hd w hw r hr hr' P hc
  constructor
  · exact fun h => (hh h.1 h.2.1).mp h.2.2
  intro hp
  obtain ⟨hg,ho⟩ := hp.over (show Admissible (realCyclo w) t from
    ⟨by omega,w,hw,trace_mem (by omega) hw⟩)
  exact ⟨hg,ho,(hh hg ho).mpr hp⟩

theorem Five.last_delete (h : Five) :
    ∃ N : ℕ, ∀ t : ℕ, N≤t → 6∣t → ∀ w : ℂ, IsPrimitiveRoot w t →
      ∀ Q : Finset ℂ, Q.card=t+2 → LastWinner (realCyclo w) t Q → ∀ z∈Q,
        LastWinner (realCyclo w) t (Q.erase z) ∧ lines (Q.erase z)=lines Q := by
  obtain ⟨N,hN⟩ := h.last_winner
  refine ⟨N,?_⟩
  intro t hn hd w hw Q hc hh z hz
  have hq := (hN t hn hd w hw 2 (by decide) (by decide) Q hc).mp hh
  have he : (Q.erase z).card=t+1 := by rw [card_erase_of_mem hz,hc];omega
  have hp := (hN t hn hd w hw 1 (by decide) (by decide) _ he).mpr (hq.mono (erase_subset ..))
  exact ⟨hp,same_lines (erase_subset ..) (by rw [hh.2.2,hp.2.2])⟩

/-- The uniqueness quantifier ranges over all new real points. -/
theorem Five.last_repair (h : Five) :
    ∃ N : ℕ, ∀ t : ℕ, N≤t → 6∣t → ∀ w : ℂ, IsPrimitiveRoot w t →
      ∀ P : Finset ℂ, P.card=t+1 → LastWinner (realCyclo w) t P →
        ∃ z∉P, LastWinner (realCyclo w) t (insert z P) ∧ lines (insert z P)=lines P ∧
          (∃ x∈P, ∃ y∈P, ∃ a∈P, z=x+y-a) ∧
          ∀ y∉P, General (insert y P) → (lines (insert y P)).card≤(lines P).card → y=z := by
  obtain ⟨N,hN⟩ := h.last_winner
  refine ⟨max N 6,?_⟩
  intro t hn hd w hw P hc hh
  have hp := (hN t (by omega) hd w hw 1 (by decide) (by decide) P hc).mp hh
  obtain ⟨z,hz,hq⟩ := hp.complete hc
  have he : (insert z P).card=t+2 := by rw [card_insert_of_notMem hz.1,hc]
  have hQ := (hN t (by omega) hd w hw 2 (by decide) (by decide) _ he).mpr hq
  refine ⟨z,hz.1,hQ,(same_lines (subset_insert ..) (by rw [hQ.2.2,hh.2.2])).symm,
    hz.arithmetic (by omega),?_⟩
  intro y hy hg hm
  have hs := subset_insert y P
  have hw' : LastWinner (realCyclo w) t (insert y P) :=
    ⟨hg,same_field hh.2.1 hs hm,by rw [←same_lines hs hm,hh.2.2]⟩
  have hy' : (insert y P).card=t+2 := by rw [card_insert_of_notMem hy,hc]
  have ha := (hN t (by omega) hd w hw 2 (by decide) (by decide) _ hy').mp hw'
  exact Repairs.unique ⟨hy,ha.symmetry hy'⟩ hz hh.1 (by omega)

end Directions.BandGap.Lift.Drop
