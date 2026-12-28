module

public import Directions.Reduction.HermiteTransfer

/-!
# Nontriviality and the obstruction to a unique edge in a direction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Hermite

open scoped Classical
open Wiring Jet Polynomial Vista
variable {P S A : Finset ℂ} {x y z p q a b : ℂ} {t u d h r : ℝ}
  {n m k i j : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]} {Q R : ℝ[X][X]}

theorem balances (hp : Regular P) (hq : Table P Q) (hn : 3 ≤ P.card)
    (hs : 2*(lines P).card+3 < 3*P.card) (hx : x ∈ P) :
    ∑ t ∈ slopeSet P, flux P Q t x = 0 := by
  have hh := Jet.count hp (by omega)
  rw [Turn.slope_count hp] at hh
  rw [flux_row hp hx]
  simpa only [pow_zero,one_mul] using vanish (k:=0) hp hq hx hn (by omega)

def force (P : Finset ℂ) (t : ℝ) (x y : ℂ) :=
   ∑ z ∈ (P.erase x).erase y, 1/(level t x-level t z)

theorem flow_ne (hp : Regular P) (hq : Table P Q) (hx : x ∈ P) (hy : y ∈ P)
    (hne : x ≠ y) (ht : slope x y = t) :
    flux P Q t x ≠ 0 ↔ force P t x y ≠ 0 := by
  have hw : (Jet.weight P x).eval t ≠ 0 := fun h =>
    (mem_sdiff.mp ((weight_root hp hx t).mp h)).2 (ht ▸ ray_mem hy hne)
  rw [flux_eq hp hx hy hne ht,flow,ht,ne_eq,div_eq_zero_iff,
    or_iff_left (scale_nonzero hp hx hy hne)]
  have h := log_derivative hp hq hx hy hne ht
  unfold force
  have he := congrArg (fun a : ℝ => a = 0) h
  simp only [div_eq_zero_iff,pow_eq_zero_iff (by decide : 2 ≠ 0),hw,or_false,mul_eq_zero,
    neg_eq_zero,OfNat.ofNat_ne_zero,false_or] at he
  rw [he]

theorem single (hp : Regular P) (hq : Table P Q) (hs : 2*(lines P).card+3 < 3*P.card)
    (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) (ht : slope x y = t)
    (hv : ∀ z ∈ (P.erase x).erase y, z ∈ vacancy P t) :
    force P t x y = 0 := by
  have hm : t ∈ slopeSet P := seen_sub hx (ht ▸ ray_mem hy hne)
  obtain ⟨ha,hb,-⟩ := flux_column hp hq hs hm
  have hey := mem_erase.mpr ⟨hne.symm,hy⟩
  have hz : ∑ z ∈ (P.erase x).erase y, flux P Q t z = 0 :=
    sum_eq_zero (fun z h => flux_vacant hp (hv z h) Q)
  have hz' : ∑ z ∈ (P.erase x).erase y, z.re * flux P Q t z = 0 :=
    sum_eq_zero (fun z h => by rw [flux_vacant hp (hv z h),mul_zero])
  rw [← sum_erase_add _ _ hx,← sum_erase_add _ _ hey,hz,zero_add] at ha
  rw [← sum_erase_add _ _ hx,← sum_erase_add _ _ hey,hz',zero_add] at hb
  by_contra h
  have hf := (flow_ne hp hq hx hy hne ht).mpr h
  apply mul_ne_zero (sub_ne_zero.mpr (hp.re_ne hx hy hne)) hf
  linear_combination hb - y.re * ha

theorem one_side (hn : 3 ≤ P.card)
    (hh : (∀ z ∈ (P.erase x).erase y, level t z < level t x) ∨
      (∀ z ∈ (P.erase x).erase y, level t x < level t z)) :
    force P t x y ≠ 0 := by
  have h : ((P.erase x).erase y).Nonempty := by
    apply card_pos.mp
    have hc (A : Finset ℂ) (x : ℂ) : A.card ≤ (A.erase x).card + 1 := by
      by_cases ha : x ∈ A
      · rw [card_erase_of_mem ha];omega
      · rw [erase_eq_of_notMem ha];omega
    have hx := hc P x
    have hy := hc (P.erase x) y
    omega
  rcases hh with hl|hr
  · exact (sum_pos (fun z hz => one_div_pos.mpr (sub_pos.mpr (hl z hz))) h).ne'
  · exact (sum_neg (fun z hz => one_div_neg.mpr (sub_neg.mpr (hr z hz))) h).ne

theorem companion (hp : Regular P)
    (hs : 2*(lines P).card+3 < 3*P.card)
    (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) (ht : slope x y = t)
    (hf : force P t x y ≠ 0) :
    ∃ z ∈ (P.erase x).erase y, ∃ a ∈ (P.erase x).erase y, z ≠ a ∧ slope z a = t := by
  obtain ⟨Q,hq⟩ := Vista.table hp
  have h := mt (single hp hq hs hx hy hne ht) hf
  push Not at h
  obtain ⟨z,hz,hv⟩ := h
  have hz' := (mem_erase.mp (mem_erase.mp hz).2).2
  have hm : t ∈ slopeSet P := seen_sub hx (ht ▸ ray_mem hy hne)
  have hv' : t ∈ seen P z := by
    by_contra hh
    exact hv (mem_filter.mpr ⟨hz',mem_sdiff.mpr ⟨hm,hh⟩⟩)
  obtain ⟨a,ha,he⟩ := mem_image.mp hv'
  obtain ⟨hne',ha⟩ := mem_erase.mp ha
  have ha' : a ≠ x ∧ a ≠ y := by
    have hf' : level t z ≠ level t x := by
      have hb := rest_nonzero hp hx hy hne ht
      rw [rest,eval_prod] at hb
      have hg := prod_ne_zero_iff.mp hb z hz
      rw [eval_sub] at hg
      exact (sub_ne_zero.mp hg).symm
    have hz'' := (collision (hp.re_ne hz' ha hne'.symm)).mpr he
    have hs' := (collision (hp.re_ne hx hy hne)).mpr ht
    exact ⟨fun e => hf' (by rw [e] at hz'';exact hz''),
      fun e => hf' (by rw [e] at hz'';exact hz''.trans hs'.symm)⟩
  exact ⟨z,hz,a,mem_erase.mpr ⟨ha'.2,mem_erase.mpr ⟨ha'.1,ha⟩⟩,hne'.symm,he⟩

end Hermite

end Directions
