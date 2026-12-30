/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitraryMotion

/-!
# Numerical invariants separating the affine wheel classes
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Wheel

open LinearBound Chord
open scoped ComplexConjugate

open Symmetry

variable {h h' B : ℕ} {P Q : Finset ℂ} {p q x y : ℂ} {F : PlaneMap}

def folded (z : ℂ) : ℝ × ℝ := (|z.re|,|z.im|)

theorem folded_iff :
    folded y = folded x ↔ y = x ∨ y = -x ∨ y = conj x ∨ y = -conj x := by
  constructor
  · intro he
    obtain ⟨hr,hi⟩ := Prod.mk.inj he
    rcases abs_eq_abs.mp (show |y.re| = |x.re| from hr) with ha|ha <;>
      rcases abs_eq_abs.mp (show |y.im| = |x.im| from hi) with hb|hb
    · exact Or.inl (Complex.ext ha hb)
    · exact Or.inr (Or.inr (Or.inl (Complex.ext ha hb)))
    · exact Or.inr (Or.inr (Or.inr (Complex.ext ha (by simp [hb]))))
    exact Or.inr (Or.inl (Complex.ext ha hb))
  rintro (rfl|rfl|rfl|rfl) <;> simp [folded]

/-- The tag of an odd model is empty. For an even model with deleted
point x, this is the singleton containing the folded coordinates of x/p. -/
def tag (P : Finset ℂ) (h : ℕ) (p : ℂ) : Finset (ℝ × ℝ) :=
  (points h p \ P).image fun x => folded (x/p)

theorem Motion.fold (g : Motion h p q F) (v : Valid h p) (x : ℂ) :
    folded (F x / q) = folded (x / p) := by
  obtain ⟨u,hu,hf⟩ := g.form
  have hn := unit_ne (roots_unit v.pos hu)
  have ht : F x / F p = x / p ∨ F x / F p = conj (x / p) := by
    rcases hf with hf|hf
    · exact Or.inl (by rw [hf,hf,mul_div_mul_left _ _ hn])
    exact Or.inr (by rw [hf,hf,mul_div_mul_left _ _ hn,map_div₀])
  rw [folded_iff]
  rcases g.pole with h|h
  · rw [h] at ht
    exact ht.imp_right (fun h => Or.inr (Or.inl h))
  rw [h,div_neg,neg_eq_iff_eq_neg,neg_eq_iff_eq_neg] at ht
  exact Or.inr (ht.imp_right (fun h => Or.inr h))

theorem Motion.tag (g : Motion h p q F) (v : Near P h p) (w : Near Q h q)
    (he : P.image F = Q) : Wheel.tag P h p = Wheel.tag Q h q := by
  rw [Wheel.tag,Wheel.tag,← (g.image_iff v w).mp he,image_image]
  apply image_congr
  exact fun x _ => (g.fold v.toValid x).symm

theorem Valid.exists_motion (v : Valid h p) (w : Valid h q) (hp : p^h = q^h)
    (he : folded (y/q) = folded (x/p)) : ∃ F : PlaneMap, Motion h p q F ∧ F x = y := by
  let a := q / p
  let b := q / conj p
  have ha : a ∈ roots h := by
    rw [show a = q/p from rfl,mem_roots v.pos,div_pow,hp,div_self (pow_ne_zero _ w.nz)]
  have hb : b ∈ roots h := by
    rw [show b = q/conj p from rfl,mem_roots v.pos,div_pow,v.conj_pow,hp,
      div_self (pow_ne_zero _ w.nz)]
  have hap : a*p=q := div_mul_cancel₀ _ v.nz
  have hbp : b*conj p=q := div_mul_cancel₀ _ (by simpa using v.nz : conj p ≠ 0)
  have han := unit_ne (v.unit _ ha)
  have hbn := unit_ne (v.unit _ hb)
  have hax : a*x/q = x/p := by
    conv_lhs => rhs;rw [←hap]
    exact mul_div_mul_left _ _ han
  have hbx : b*conj x/q = conj (x/p) := by
    conv_lhs => rhs;rw [←hbp]
    rw [mul_div_mul_left _ _ hbn,map_div₀]
  rcases folded_iff.mp he with he|he|he|he
  · refine ⟨rotation a,⟨⟨a,ha,Or.inl (rotation_apply han)⟩,Or.inl (by
      rw [rotation_apply han,hap])⟩,?_⟩
    rw [rotation_apply han]
    exact (div_left_inj₀ w.nz).mp (hax.trans he.symm)
  · have hn := neg_ne_zero.mpr han
    refine ⟨rotation (-a),⟨⟨-a,Moving.neg_root v.pos v.even ha,Or.inl (rotation_apply hn)⟩,
      Or.inr (by rw [rotation_apply hn,neg_mul,hap])⟩,?_⟩
    apply (div_left_inj₀ w.nz).mp
    rw [rotation_apply hn,neg_mul,neg_div,hax,he]
  · refine ⟨reflection b,⟨⟨b,hb,Or.inr (reflection_apply hbn)⟩,Or.inl (by
      rw [reflection_apply hbn,hbp])⟩,?_⟩
    rw [reflection_apply hbn]
    exact (div_left_inj₀ w.nz).mp (hbx.trans he.symm)
  have hn := neg_ne_zero.mpr hbn
  refine ⟨reflection (-b),⟨⟨-b,Moving.neg_root v.pos v.even hb,Or.inr (reflection_apply hn)⟩,
    Or.inr (by rw [reflection_apply hn,neg_mul,hbp])⟩,?_⟩
  apply (div_left_inj₀ w.nz).mp
  rw [reflection_apply hn,neg_mul,neg_div,hbx,he]

theorem Near.class_iff (v : Near P h p) (w : Near Q h q) (hh : 9 ≤ h) :
    affineClass P = affineClass Q ↔ p^h = q^h ∧ tag P h p = tag Q h q := by
  rw [affineClass_eq_iff]
  constructor
  · rintro ⟨F,hF⟩
    have g := v.motion w hh hF
    exact ⟨g.invariant v.toValid,g.tag v w hF⟩
  rintro ⟨hp,ht⟩
  rcases eq_empty_or_nonempty (points h p \ P) with hx|⟨x,hx⟩
  · have hy : points h q \ Q = ∅ := by
      rw [tag,hx,image_empty,tag] at ht
      exact image_eq_empty.mp ht.symm
    obtain ⟨F,g,_⟩ := v.exists_motion w.toValid hp
      (x:=0) (y:=0) (by rw [zero_div,zero_div])
    exact ⟨F,(g.image_iff v w).mpr (by rw [hx,hy,image_empty])⟩
  have he : folded (x/p) ∈ tag Q h q := by
    rw [←ht]
    exact mem_image_of_mem (fun z => folded (z/p)) hx
  obtain ⟨y,hy,he⟩ := mem_image.mp he
  obtain ⟨F,g,hF⟩ := v.exists_motion w.toValid hp he
  have hs : points h p \ P = {x} := by
    ext z
    rw [mem_singleton]
    exact ⟨fun hz => card_le_one.mp v.missing _ hz _ hx,fun h => h.symm ▸ hx⟩
  have hu : points h q \ Q = {y} := by
    ext z
    rw [mem_singleton]
    exact ⟨fun hz => card_le_one.mp w.missing _ hz _ hy,fun h => h.symm ▸ hy⟩
  exact ⟨F,(g.image_iff v w).mpr (by rw [hs,hu,image_singleton,hF])⟩

theorem Marked.order (hm : Marked P B h p) : 30 ∣ h := by
  unfold Marked at hm
  split at hm
  · obtain ⟨_,_,_,_,_,⟨hd,_⟩|⟨hd,_⟩,_⟩ := hm
    · exact hd
    exact dvd_trans (by decide : 30 ∣ 60) hd
  obtain ⟨_,_,_,_,_,_,⟨k,hk,_⟩,_⟩ := hm
  exact ⟨k,hk⟩

theorem Marked.affine_iff (hm : Marked P B h p) (v : Near P h p) (w : Near Q h' q) :
    affineClass P = affineClass Q ↔
      h=h' ∧ p^h = q^h' ∧ tag P h p = tag Q h' q := by
  have hh : 9 ≤ h := by have := hm.order;have := v.pos;omega
  constructor
  · intro he
    obtain ⟨F,hF⟩ := affineClass_eq_iff.mp he
    have hc := card_image_of_injective P F.injective
    rw [hF] at hc
    have h : h=h' := by have := v.size_eq;have := w.size_eq;omega
    subst h'
    exact ⟨rfl,(v.class_iff w hh).mp he⟩
  rintro ⟨rfl,ha,hb⟩
  exact (v.class_iff w hh).mpr ⟨ha,hb⟩


end Wheel

end Directions.BandGap.Lift

