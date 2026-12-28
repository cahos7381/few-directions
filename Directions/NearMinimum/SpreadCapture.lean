module

public import Directions.NearMinimum.SpreadDensity

/-!
# A conic containing many actual observations when only the recorded directions are few
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

namespace Spread

variable {I : Finset ℕ} {R : ℕ → Finset Key} {P S O X Y : Finset ℂ}
    {D : Finset ℝ} {i j n r k b q c m N H J K L T W s α β : ℕ}
    {A B : Shape} {z u : Coeff} {p l x y : ℂ} {w μ t : ℝ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {Q : ℕ × ℂ → Coeff}

    {U V : ℕ → Finset ℂ} {d : Tri} {G : ℕ × ℂ → Finset ℂ}
    {d₁ : ℕ → Tri} {h : ℕ} {f : Form} {wgt : ℂ → ℕ}
    {g : ℕ}

theorem Diagram.capture (a : Diagram P I) (ho : O ⊆ P) (hg : 0<g)
    (hn : 10^10*g^2 ≤ O.card) (hr : I.card ≤ O.card) (hm : O.card ≤ m)
    (ht : D.card ≤ m) (he : ∀ i ∈ I, V i ⊆ O) (hu : a.Clean V)
    (hs : ∀ i ∈ I, ∀ p ∈ V i, ∀ x ∈ (a.d i).pts, slope p x ∈ D)
    (hv : I.card*O.card ≤ g*mass I V) (hh : 0<h) (hc : Stabbing I a.d O h)
    (hl : Long I.card O.card m (g^2*h)) :
    ∃ X ⊆ P, OnConic X ∧ I.card*O.card < 1024*g^3*joint a V X := by
  have hn' := (Nat.le_mul_of_pos_right (10^10) (pow_pos hg 2)).trans hn
  obtain ⟨hr',hh',h₁,h₂⟩ := long_scale hn' hr hm (by positivity) hl
  have ht' : 16*g ≤ I.card := by
    by_cases h : g=1
    · omega
    have h' := Nat.le_mul_of_pos_right (g^2) hh
    nlinarith only [h',hh',show 2 ≤ g by omega]
  obtain ⟨L,hL,hb,hw⟩ := block_length (by omega : 0<I.card) (hr.trans hm)
    (show 0<g*h by positivity)
  let U := nearby D V a.d L
  have he' : ∀ i ∈ I, U i ⊆ V i := fun _ _ => filter_subset ..
  have hu' : a.Clean U := fun i hi p hp => hu _ hi _ (he' i hi hp)
  have hd : 4*(D.card/L)*(g*h) ≤ I.card :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.div_le_div_right ht))).trans hw
  have hmass := half_total hv hh' hg hd (a.enough ho hL he hu hs hc)
  rcases a.density ho hg hn ht' (fun i hi => (he' _ hi).trans (he _ hi)) hu' hmass with
    ⟨z,hz,hz'⟩|hspec
  · refine ⟨locus P z,locus_subset ..,on_conic.mpr ⟨z,hz,fun _ hx => (mem_filter.mp hx).2⟩,
      lt_of_lt_of_le hz' (Nat.mul_le_mul_left _ ?_)⟩
    exact sum_le_sum fun i hi => card_le_card (inter_subset_inter (he' _ (mem_filter.mp hi).1)
      (Subset.refl _))
  have hb' : g*L*I.card ≤ 8*m*(g^2*h) := by linarith only [Nat.mul_le_mul_left g hb]
  apply False.elim
  refine hl.contradiction hb' ?_ (hspec.middle h₁ h₂)
  have hp := (a.small_palette D V hL).trans (Nat.mul_le_mul_right _ ht)
  exact (Nat.mul_le_mul_left (g^2) hp).trans_eq (by ring)

theorem capture_sizes (a : Diagram P I) (hs : ∀ i ∈ I, V i ⊆ O)
    (hc : I.card*O.card < 1024*g^3*joint a V X) :
    O.card < 1024*g^3*(O ∩ X).card ∧ I.card < 1024*g^3*(support a X).card := by
  have he : joint a V X ≤ (support a X).card*(O ∩ X).card :=
    sum_le_card_nsmul _ _ _ (fun i hi => card_le_card (inter_subset_inter
      (hs i (mem_filter.mp hi).1) (Subset.refl _)))
  have hc' := hc.trans_le (Nat.mul_le_mul_left _ he)
  have hi : (support a X).card ≤ I.card := card_filter_le ..
  have ho : (O ∩ X).card ≤ O.card := card_le_card inter_subset_left
  constructor
  · by_contra! h
    linarith only [hc',Nat.mul_le_mul hi h]
  by_contra! h
  linarith only [hc',Nat.mul_le_mul h ho]

end Spread

end Views

end Directions
