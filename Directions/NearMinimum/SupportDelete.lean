module

public import Directions.NearMinimum.TwinClass

/-!
# Deleting a point without exposing a given interior point

A direction comparison with a retained point suffices to exclude a
new supporting line. In particular this applies at a deleted tangency.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Filter Topology
open Chord

variable {P Q : Finset ℂ} {x y p t : ℂ} {h : ℕ}

theorem support_excludes (f : ℂ →L[ℝ] ℝ) (hf : f ≠ 0)
    (hm : ∀ y ∈ P, f y ≤ f x) : x ∉ innerPoints P := by
  intro hx
  have hs : convexHull ℝ (P : Set ℂ) ⊆ {y | f y ≤ f x} :=
    convexHull_min (fun y hy => hm y hy) (convex_halfSpace_le f.isLinear _)
  have hh (y : ℂ) : f y ≤ 0 := by
    have hcont : Continuous (fun a : ℝ => x + a • y) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hm' : convexHull ℝ (P : Set ℂ) ∈ 𝓝 (x+(0:ℝ) • y) := by
      rw [zero_smul,add_zero]
      exact mem_interior_iff_mem_nhds.mp (mem_inner.mp hx).2
    have hi : ∀ᶠ a : ℝ in 𝓝[>] 0, x+a • y ∈ convexHull ℝ (P : Set ℂ) :=
      (hcont.continuousWithinAt (x := 0) (s := Set.Ioi 0)) hm'
    obtain ⟨a,ha,ha'⟩ := (hi.and (show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin)).exists
    have hle : f (x+a • y) ≤ f x := hs ha
    rw [map_add,map_smul,smul_eq_mul] at hle
    exact nonpos_of_mul_nonpos_right (by linarith : a * f y ≤ 0) ha'
  apply hf
  ext y
  exact le_antisymm (hh y) (by simpa using hh (-y))

theorem stays_inner (hg : General Q) (hn : 3 ≤ Q.card)
    (hs : P ⊆ insert t Q) (hx : x ∈ innerPoints P) (hx' : x ∈ Q)
    (hp : p ∈ Q) (hy : y ∈ Q) {a : ℝ} (ha : 0 < a)
    (he : x - y = a • (p - t)) : x ∈ innerPoints Q := by
  refine mem_inner.mpr ⟨hx',?_⟩
  by_contra h
  obtain ⟨f,hf,hm⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (convex_convexHull ℝ _) h (hg.hull_interior hn)
  have hle (z) (hz : z ∈ Q) := hm z (subset_convexHull ℝ (Q : Set ℂ) hz)
  refine support_excludes f hf ?_ hx
  intro z hz
  rcases mem_insert.mp (hs hz) with rfl|hz
  · have he' := congrArg f he
    rw [map_sub,map_smul,map_sub,smul_eq_mul] at he'
    have hl : 0 ≤ f p - f z :=
      nonneg_of_mul_nonneg_right (he' ▸ sub_nonneg.mpr (hle _ hy)) ha
    exact (sub_nonneg.mp hl).trans (hle _ hp)
  exact hle _ hz

theorem erase_inside (hg : General P) (hn : 4 ≤ P.card) (ht : t ∈ innerPoints P) :
    innerPoints (P.erase t) = (innerPoints P).erase t := by
  have htm := (mem_inner.mp ht).1
  ext x
  constructor
  · intro hx
    obtain ⟨hx,hi⟩ := mem_inner.mp hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    exact mem_erase.mpr ⟨hne,mem_inner.mpr ⟨hx,interior_mono
      (convexHull_mono (coe_subset.mpr (erase_subset ..))) hi⟩⟩
  intro hx
  obtain ⟨hne,hx⟩ := mem_erase.mp hx
  refine mem_inner.mpr ⟨mem_erase.mpr ⟨hne,(mem_inner.mp hx).1⟩,?_⟩
  by_contra h
  obtain ⟨f,hf,hm⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (convex_convexHull ℝ _) h ((hg.mono (erase_subset ..)).hull_interior
      (by rw [card_erase_of_mem htm];omega))
  have hle (z) (hz : z ∈ P) (hne : z ≠ t) :=
    hm z (subset_convexHull ℝ (↑(P.erase t) : Set ℂ) (mem_erase.mpr ⟨hne,hz⟩))
  rcases le_total (f t) (f x) with h|h
  · refine support_excludes f hf ?_ hx
    intro y hy
    by_cases e : y = t
    · rwa [e]
    exact hle _ hy e
  refine support_excludes f hf ?_ ht
  intro y hy
  by_cases e : y = t
  · rw [e]
  exact (hle _ hy e).trans h


theorem reflected_direction {d : ℂ} (hd : d ≠ 0) (hx : 0 < (x*conj d).re) :
    ∃ a : ℝ, 0 < a ∧ x + code d*conj x = a • d := by
  refine ⟨2*(x*conj d).re/‖d‖^2,by positivity,?_⟩
  rw [real_smul,ofReal_div,←add_conj,ofReal_pow,←Complex.mul_conj',map_mul,starRingEnd_self_apply,
    code]
  have hc : conj d ≠ 0 := by simpa using hd
  field_simp


theorem touch_reflection (hh : 0 < h) (ht : t ∈ roots h) (ht' : Touch p t)
    (ho : ‖p‖ ≠ 1) (hx : x ∈ Twin.arc h p) :
    ∃ y ∈ roots h, y ≠ t ∧ ∃ a : ℝ, 0 < a ∧ x-y = a • (p-t) := by
  obtain ⟨hx,hl⟩ := Twin.mem_arc.mp hx
  have ht1 := roots_unit hh ht
  have hx1 := roots_unit hh hx
  have hne : x ≠ t := by
    intro e
    rw [e,(contact ht1).mp ht'] at hl
    exact lt_irrefl _ hl
  have hd : p-t ≠ 0 := sub_ne_zero.mpr (fun e => ho (e.symm ▸ ht1))
  have hdot : 0 < (x*conj (p-t)).re := by
    rw [map_sub,mul_sub,sub_re]
    have hl' := (abs_le.mp (abs_re_le_norm (x*conj t))).2
    rw [norm_mul,norm_conj,ht1,hx1,one_mul] at hl'
    linarith
  obtain ⟨a,ha,he⟩ := reflected_direction hd hdot
  rw [code_sub_swap,←fan,ht'.fan_eq ht1 ho,neg_mul,←sub_eq_add_neg] at he
  have hm : conj x ∈ roots h := by rw [mem_roots hh,←map_pow,(mem_roots hh).mp hx,map_one]
  refine ⟨_,mul_mem_roots hh (mul_mem_roots hh ht ht) hm,?_,a,ha,he⟩
  intro eq
  have h' : t*conj x = 1 := by
    apply mul_left_cancel₀ (unit_ne ht1)
    rwa [←mul_assoc,mul_one]
  exact hne (mul_right_cancel₀ (show conj x ≠ 0 by simpa using (unit_ne hx1))
    ((unit_conj hx1).trans h'.symm))

theorem inner_erase_subset (P : Finset ℂ) (t : ℂ) :
    innerPoints (P.erase t) ⊆ (innerPoints P).erase t := by
  intro x hx
  obtain ⟨hx,hi⟩ := mem_inner.mp hx
  obtain ⟨hne,hx⟩ := mem_erase.mp hx
  exact mem_erase.mpr ⟨hne,mem_inner.mpr ⟨hx,interior_mono
    (convexHull_mono (coe_subset.mpr (erase_subset ..))) hi⟩⟩

theorem Twin.Valid.after_erase (v : Twin.Valid h p) (ht : t ∈ roots h) (hx : x ∈ Twin.arc h p)
    (hne : x ≠ t) : x ∈ innerPoints ((Twin.config h p).erase t) := by
  have htm : t ∈ Twin.config h p := Twin.sub ht
  have hp : p ∈ (Twin.config h p).erase t :=
    mem_erase.mpr ⟨fun e => v.not_mem (e.symm ▸ ht),Twin.pos_mem⟩
  have hx' : x ∈ (Twin.config h p).erase t :=
    mem_erase.mpr ⟨hne,Twin.sub (Twin.mem_arc.mp hx).1⟩
  have hg := v.general.mono (erase_subset t (Twin.config h p))
  have hn : 3 ≤ ((Twin.config h p).erase t).card := by
    rw [card_erase_of_mem htm,v.card]; have := v.size; omega
  by_cases htouch : Touch p t
  · obtain ⟨y,hy,hyt,a,ha,he⟩ := touch_reflection v.pos ht htouch v.off hx
    exact stays_inner hg hn (by rw [insert_erase htm]) (v.hidden hx) hx' hp
      (mem_erase.mpr ⟨hyt,Twin.sub hy⟩) ha he
  obtain ⟨u,hu,w,hw,hn',hu',hw'⟩ := v.contacts
  have huP : u ∈ (Twin.config h p).erase t := mem_erase.mpr ⟨fun e => htouch (e ▸ hu'),Twin.sub hu⟩
  have hwP : w ∈ (Twin.config h p).erase t := mem_erase.mpr ⟨fun e => htouch (e ▸ hw'),Twin.sub hw⟩
  obtain ⟨hx,hd⟩ := Twin.mem_arc.mp hx
  refine mem_inner.mpr ⟨hx',?_⟩
  by_contra h
  exact behind hu' hw' hn' (roots_unit v.pos hu) (roots_unit v.pos hw) (roots_unit v.pos hx)
    v.off hd hp huP hwP (hg.vertex_of_not_interior hx' h (hg.hull_interior hn))

theorem Twin.Valid.erase_eq (v : Twin.Valid h p) (ht : t ∈ roots h) :
    innerPoints ((Twin.config h p).erase t) = (innerPoints (Twin.config h p)).erase t := by
  apply Subset.antisymm (inner_erase_subset ..)
  intro x hx
  obtain ⟨hne,hx⟩ := mem_erase.mp hx
  rw [v.inner_eq] at hx
  rcases mem_union.mp hx with hhit|hhit
  · exact v.after_erase ht hhit hne
  have he : Twin.config h (-p) = Twin.config h p := by rw [Twin.config,Twin.config,neg_neg,insert_comm]
  rw [←he]
  exact v.opposite.after_erase ht hhit hne

end Directions
