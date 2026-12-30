/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuMatch

/-!
# Exact radii and exact endpoint sets at every order
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord
open scoped ComplexConjugate

variable {A B C : Finset ℂ} {w u v p q : ℂ} {F : Form} {h : ℕ} {i j : Fin 5}

theorem sign_unit (hu : Sign u) : ‖u‖ = 1 := by rcases hu with rfl|rfl <;> simp

theorem sign_in (hh : 0 < h) (he : Even h) (hu : Sign u) : u ∈ roots h := by
  rw [mem_roots hh]
  rcases hu with rfl|rfl
  · rw [one_pow]
  rw [he.neg_pow,one_pow]

theorem roots_mono {a : ℕ} (ha : 0 < a) (hh : 0 < h) (hd : a ∣ h) :
    roots a ⊆ roots h := by
  intro x hx
  obtain ⟨b,hb⟩ := hd
  rw [mem_roots hh,hb,pow_mul,(mem_roots ha).mp hx,one_pow]

theorem primary_roots (hw : IsPrimitiveRoot w 60) : model w 0 ⊆ roots 30 := by
  have he : ∀ k ∈ labels 0, 2 ∣ k := by decide
  apply image_subset_iff.mpr
  intro k hk
  obtain ⟨l,rfl⟩ := he k hk
  rw [mem_roots (by decide), ← pow_mul,show 2*l*30 = 60*l by ring,pow_mul,hw.pow_eq_one,one_pow]

theorem Companion.regular (ht : Companion p q) (hr : conj p = p) (hq : RealPole q) :
    RealPole p := by
  obtain ⟨s,hs,he|he⟩ := ht.polar
  · exact ⟨hr,by rw [he]; exact mul_ne_zero hs.ne hq.nz,by
      rw [he,norm_mul,sign_unit hs,one_mul]; exact hq.off⟩
  refine ⟨hr,left_ne_zero_of_mul (he.trans_ne hs.ne),?_⟩
  intro e
  have hn := congrArg norm he
  rw [norm_mul,e,one_mul,sign_unit hs] at hn
  exact hq.off hn

theorem companion_shape (hw : IsPrimitiveRoot w 60) (hh : 0 < h) (he : Even h)
    (ha : model w i ⊆ roots h) (hr : conj p = p) (ht : Companion p (radius w i)) :
    ∃ s : ℂ, Sign s ∧ (model w i).image (s*·) = ends h p := by
  have hq := radius_real hw i
  have hp := ht.regular hr hq
  obtain ⟨s,hs,hp'⟩ := ht.polar
  have hs' := sign_in hh he hs
  refine ⟨s,hs,eq_of_subset_of_card_le ?_ ?_⟩
  · apply image_subset_iff.mpr
    intro x hx
    obtain ⟨y,hy,hxy⟩ := radius_cover hw i x hx
    have hx' := mul_mem_roots hh hs' (ha hx)
    refine mem_filter.mpr ⟨hx',?_⟩
    rcases hp' with hb|hb
    · have hv : Through p (s*x) (s*y) := by rw [hb]; exact Solo.rotate_through (sign_unit hs) hxy
      rw [hv.partner_eq (roots_unit hh hx') hp.off]
      exact mul_mem_roots hh hs' (ha hy)
    have hv := dual_through hr hq.real hb (unit_ne (roots_unit hh (ha hy))) hxy hs
    rw [hv.partner_eq (roots_unit hh hx') hp.off]
    exact mul_mem_roots hh hs' (inv_root hh (ha hy))
  rw [card_image_of_injective _ (mul_right_injective₀ hs.ne),model_card hw]
  exact all_bound hh hp.nz hp.off

theorem real_shape (hw : IsPrimitiveRoot w 60) (hh : 0 < h) (hr : conj p = p)
    (hg : 30 ∣ h ∧ Golden p ∨ 60 ∣ h ∧ Secondary p) :
    ∃ i : Fin 5, ∃ s : ℂ, Sign s ∧ (model w i).image (s*·) = ends h p ∧
      (i = 0 ∧ 30 ∣ h ∨ i ≠ 0 ∧ 60 ∣ h) := by
  rcases hg with ⟨hd,hg⟩|⟨hd,hg⟩
  · have he := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 30) hd)
    have ha := (primary_roots hw).trans (roots_mono (by decide) hh hd)
    have ht : Companion p (radius w 0) := hg.companion (primary_golden hw)
    obtain ⟨s,hs,he'⟩ := companion_shape hw hh he ha hr ht
    exact ⟨0,s,hs,he',Or.inl ⟨rfl,hd⟩⟩
  have he := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 60) hd)
  obtain ⟨i,hi,ht⟩ := hg.companion hw
  have ha := (model_roots hw i).trans (roots_mono (by decide) hh hd)
  obtain ⟨s,hs,he'⟩ := companion_shape hw hh he ha hr ht
  exact ⟨i,s,hs,he',Or.inr ⟨hi,hd⟩⟩

theorem fourteen_real (hh : 0 < h) (hr : conj p = p)
    (hg : 30 ∣ h ∧ Golden p ∨ 60 ∣ h ∧ Secondary p) : (ends h p).card = 14 := by
  have hw := Apex.edge_root (by decide : 0 < 60)
  obtain ⟨i,s,hs,he,_⟩ := real_shape hw hh hr hg
  rw [← he, card_image_of_injective _ (mul_right_injective₀ hs.ne), model_card hw]

/-- Complete membership test for the extremal endpoint count. -/
theorem ends_iff (hh : 0 < h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    (ends h p).card = 14 ↔
    ∃ u ∈ roots h, ∃ r : ℂ, p = u*r ∧ conj r = r ∧
      (30 ∣ h ∧ Golden r ∨ 60 ∣ h ∧ Secondary r) := by
  refine ⟨ends_fourteen hh hp ho,?_⟩
  rintro ⟨u,hu,r,rfl,hr,hg⟩
  have hu' := roots_unit hh hu
  have hq : ‖r‖ ≠ 1 := by rw [norm_mul,hu',one_mul] at ho; exact ho
  have hl := rotate_ends hh hq hu
  rw [fourteen_real hh hr hg] at hl
  exact le_antisymm (all_bound hh hp ho) hl

end Directions.BandGap.Lift.Fu
