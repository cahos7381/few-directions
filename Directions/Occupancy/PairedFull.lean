module

public import Directions.Occupancy.PairedCharges

/-!
# Opposite poles leave no holes

Once both contacts occur, a non-diametral secant and one through
the antipode cannot coexist. Reflection in the polar axis then rules
out the sole remaining possibility for a hole.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord

open Finset

variable {P A B : Finset ℂ} {p x y z t u w v : ℂ} {h : ℕ}

theorem no_opposite_secants (ho : ‖p‖ ≠ 1) (hy : ‖y‖ = 1)
    (hc : Through p x y) (hd : Through p (-x) z)
    (he : x^2+y^2 = 0) (hf : (-x)^2+z^2 = 0) : False := by
  have hh : y^2 = z^2 := by rw [neg_sq] at hf; linear_combination he-hf
  unfold Through at hc hd
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with e|e
  · rw [←e] at hd
    have hp : p = y := by linear_combination (hc+hd)/2
    exact ho (hp.symm ▸ hy)
  rw [show z = -y by rw [e,neg_neg]] at hd
  have hxy : x = -y := by linear_combination (hd-hc)/2
  rw [hxy,neg_sq,← two_mul] at he
  exact unit_ne hy (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left (by norm_num)))

/-- A secant through two roots cannot meet its reflection in a root. -/
theorem mirror_disjoint (hp : p ≠ 0) (hp' : 1 < ‖p‖)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hc : Through p x y) (he : x ≠ -y) :
    code p / x ≠ x ∧ code p / y ≠ x := by
  have h0 := unit_ne hx
  have h1 := unit_ne hy
  obtain ⟨_,ha⟩ := reflect_mul hp h0
  constructor
  · intro h
    have e := (div_eq_iff h0).mp h
    rw [e] at ha
    have hd : Through p x (-x) := by unfold Through;linear_combination -ha
    have eq := through_unique hp'.ne' hx hc hd
    exact he (by rw [eq,neg_neg])
  intro h
  have e := (div_eq_iff h1).mp h
  rw [e] at ha
  have hs : (2 : ℂ)*p = x+y := by unfold Through at hc;linear_combination hc-ha
  have hl := norm_add_le x y
  rw [←hs,norm_mul,Complex.norm_ofNat,hx,hy] at hl
  linarith

theorem antipode_miss (hh : 0 < h) (he : Even h)
    (hs : ∀ x ∈ A, -x ∈ A) (hx : x ∈ roots h \ A) : -x ∈ roots h \ A := by
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨by rwa [mem_roots hh,he.neg_pow,←mem_roots hh],
    fun h => hx' (by simpa only [neg_neg] using hs _ h)⟩

theorem paired_full (hg : General P) (hs : A ⊆ P) (hm : p ∈ P) (hn : -p ∈ P)
    (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) (hh : 0 < h) (he : Even h)
    (ha : OneLayer A h) (hl : (codes P).card+1 ≤ 2*A.card)
    (hsym : ∀ x ∈ A, -x ∈ A) :
    A = roots h ∧ ∃ t ∈ A, ∃ u ∈ A, t ≠ u ∧ Touch p t ∧ Touch p u := by
  obtain ⟨hct,B,hB,hb,h1⟩ := paired_charges hg hs hm hn hp ho hh he ha hl
  refine ⟨?_,hct⟩
  obtain ⟨t,ht,u,hu,hne,ht',hu'⟩ := hct
  have hr := ht'.outside (roots_unit hh (ha.sub ht)) ho
  have dich {x y : ℂ} (hx : x ∈ roots h) (hy : y ∈ roots h) (hxy : x ≠ y)
      (hneg : x ≠ -y) (hc : Through p x y) : x^2+y^2 = 0 :=
    ((ht'.dichotomy hu' hne hc hxy hh (ha.sub ht) (ha.sub hu) hx hy).resolve_left hneg).2
  have dne {x y : ℂ} (hx : x ∈ roots h \ A) (hy : y ∈ A) (hc : Through p x y) :
      x^2 + y^2 = 0 := by
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    exact dich hx (ha.sub hy) (fun e => hx' (e.symm ▸ hy))
      (fun e => hx' (e.symm ▸ hsym _ hy)) hc
  have uncharged (x) (hx : x ∈ B) : -x ∈ (roots h \ A) \ B := by
    refine mem_sdiff.mpr ⟨antipode_miss hh he hsym (hB hx),?_⟩
    intro hn
    obtain ⟨y,hy,hc⟩ := hb _ hx
    obtain ⟨z,hz,hd⟩ := hb _ hn
    exact no_opposite_secants ho (roots_unit hh (ha.sub hy)) hc hd
      (dne (hB hx) hy hc) (dne (hB hn) hz hd)
  apply Subset.antisymm ha.sub
  intro a ha'
  by_contra hmiss
  have hm' := mem_sdiff.mpr ⟨ha',hmiss⟩
  have hpos : B.Nonempty := by
    by_cases hb : a ∈ B
    · exact ⟨a,hb⟩
    by_cases hba : -a ∈ B
    · exact ⟨-a,hba⟩
    have eq := card_le_one.mp h1 _ (mem_sdiff.mpr ⟨antipode_miss hh he hsym hm',hba⟩)
      _ (mem_sdiff.mpr ⟨hm',hb⟩)
    exact (unit_ne (roots_unit hh ha') (neg_eq_self.mp eq)).elim
  obtain ⟨x,hx⟩ := hpos
  obtain ⟨y,hy,hc⟩ := hb _ hx
  obtain ⟨hxr,hxe⟩ := mem_sdiff.mp (hB hx)
  have hyr := ha.sub hy
  have hx1 := roots_unit hh hxr
  have hy1 := roots_unit hh hyr
  have hx0 := unit_ne hx1
  have hy0 := unit_ne hy1
  have hxy : x ≠ y := fun e => hxe (e.symm ▸ hy)
  have hneg : x ≠ -y := fun e => hxe (e.symm ▸ hsym _ hy)
  have must_mem (w v : ℂ) (hw : w ∈ roots h) (hv : v ∈ roots h) (hwv : w ≠ v)
      (hopp : w ≠ -v) (hsec : Through p w v) (hne : w ≠ x) : w ∈ A := by
    by_contra h
    by_cases hwb : w ∈ B
    · exact hne (neg_inj.mp (card_le_one.mp h1 _ (uncharged w hwb) _ (uncharged x hx)))
    have eq := card_le_one.mp h1 _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hw,h⟩,hwb⟩) _ (uncharged x hx)
    subst w
    exact no_opposite_secants ho hy1 hc hsec (dne (hB hx) hy hc) (dich hw hv hwv hopp hsec)
  have hax := axis_old hg hs hm hn hp ho hh he ha hl
  have hx' : code p/x ∈ roots h := by rw [div_eq_mul_inv];exact mul_mem_roots hh hax (inv_mem_roots hh hxr)
  have hy' : code p/y ∈ roots h := by rw [div_eq_mul_inv];exact mul_mem_roots hh hax (inv_mem_roots hh hyr)
  have hc0 := unit_ne (roots_unit hh hax)
  have hneq : code p/x ≠ code p/y := by
    intro e
    exact hxy ((mul_right_inj' hc0).mp ((div_eq_div_iff hx0 hy0).mp e).symm)
  have hnq : code p/x ≠ -(code p/y) := by
    intro e
    rw [←div_neg] at e
    exact hneg ((mul_right_inj' hc0).mp ((div_eq_div_iff hx0 (neg_ne_zero.mpr hy0)).mp e).symm)
  obtain ⟨hnx,hny⟩ := mirror_disjoint hp hr hx1 hy1 hc hneg
  have hmir := hc.reflect hp hx0 hy0
  have hxA := must_mem _ _ hx' hy' hneq hnq hmir hnx
  have hyA := must_mem _ _ hy' hx' hneq.symm (fun e => hnq (by rw [e,neg_neg])) hmir.swap hny
  exact hmir.forbidden hg hm (hs hxA) (hs hyA) (roots_unit hh hx') (roots_unit hh hy') ho hneq

end Chord

end Directions
