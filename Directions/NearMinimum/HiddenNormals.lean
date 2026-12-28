module

public import Directions.NearMinimum.BoundaryClosed

/-!
# Supporting lines lost to an exterior pole
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Hidden

variable {A : Finset ℂ} {h : ℕ} {x z p w : ℂ}

def Exposed (h : ℕ) (p w : ℂ) : Prop :=
  w ∈ roots (2*h) ∧ 0 < (p * conj w).re ∧
  ∀ y ∈ roots h, (y * conj w).re < (p * conj w).re

theorem large (hh : 0 < h) (ha : A ⊆ roots h) (hg : General (insert p A))
    (hk : 2 ≤ (innerPoints (insert p A)).card) : 1 < ‖p‖ := by
  by_contra! hsmall
  have he (u : ℂ) (hu : u ∈ innerPoints (insert p A)) : u = p := by
    rcases mem_insert.mp (mem_inner.mp hu).1 with rfl | hm
    · rfl
    have hunit := roots_unit hh (ha hm)
    refine False.elim (inner_not_vertex hu (Chord.furthest hg (mem_inner.mp hu).1
      (unit_ne hunit) ?_))
    intro y hy
    rw [hunit]
    rcases mem_insert.mp hy with rfl | hy
    · exact hsmall
    exact (roots_unit hh (ha hy)).le
  have : (innerPoints (insert p A)).card ≤ 1 := card_le_one.mpr fun u hu y hy =>
    (he u hu).trans (he y hy).symm
  omega

theorem in_polygon (hh : 0 < h) (ha : A ⊆ roots h) (hg : General (insert p A))
    (hp : 1 < ‖p‖) : innerPoints (insert p A) ⊆ A := by
  intro x hx
  rcases mem_insert.mp (mem_inner.mp hx).1 with rfl | hm
  · refine False.elim (inner_not_vertex hx (Chord.furthest hg (mem_inner.mp hx).1
      (norm_pos_iff.mp (by linarith)) ?_))
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact le_rfl
    exact (roots_unit hh (ha hy)).le.trans hp.le
  exact hm

theorem project (hh : 0 < h) (ha : A ⊆ roots h) (hg : General (insert p A))
    (hx : x ∈ innerPoints (insert p A)) (hw : w ∈ roots (2*h))
    (hpos : 0 < (x*conj w).re)
    (hmax : ∀ y ∈ roots h, (y*conj w).re ≤ (x*conj w).re) : Exposed h p w := by
  have hl : (x*conj w).re < (p*conj w).re := by
    by_contra! hall
    apply inner_not_vertex hx
    apply Chord.vertex_axis hg (mem_inner.mp hx).1 (unit_ne (roots_unit (by omega) hw))
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hall
    exact hmax y (ha hy)
  exact ⟨hw,hpos.trans hl,fun y hy => (hmax _ hy).trans_lt hl⟩

theorem twice (hh : 0 < h) (hx : x ∈ roots h) : x ∈ roots (2*h) := by
  rw [mul_comm]
  exact (mem_roots (by omega)).mpr (by rw [pow_mul,(mem_roots hh).mp hx,one_pow])

theorem normal (hh : 0 < h) (ha : A ⊆ roots h) (hg : General (insert p A))
    (hx : x ∈ innerPoints (insert p A)) (hr : x ∈ roots h) : Exposed h p x := by
  have hu := roots_unit hh hr
  apply project hh ha hg hx (twice hh hr)
  · simp [unit_conj hu]
  intro y hy
  rw [unit_conj hu,one_re]
  exact Moving.dot_le (roots_unit hh hy) hu


theorem outside (hh : 0 < h) (hz : z ∉ roots h) (hx : x ∈ roots h) :
    z*x ∉ roots h := by
  intro hy
  apply hz
  simpa [mul_assoc,unit_conj (roots_unit hh hx)] using
    mul_mem_roots hh hy (Phase.conj_root hh hx)

theorem edge (hh : 8 < h) (ha : A ⊆ roots h) (hg : General (insert p A))
    (hx : x ∈ innerPoints (insert p A)) (hr : x ∈ roots h)
    (hz : z ∈ roots (2*h)) (hn : z ∉ roots h) (hre : z.re = Apex.height (2*h)) :
    Exposed h p (z*x) := by
  have h0 : 0 < h := by omega
  have h2 : 0 < 2*h := by omega
  have hw := mul_mem_roots h2 hz (twice h0 hr)
  have hval : (x * conj (z*x)).re = Apex.height (2*h) := by
    rw [Chord.proj_swap,mul_assoc,unit_conj (roots_unit h0 hr),mul_one,hre]
  apply project h0 ha hg hx hw
  · rw [hval]
    exact (Apex.height_bounds (by omega)).1
  intro y hy
  rw [hval]
  apply Apex.max_re (by omega) (mul_mem_roots h2 (twice h0 hy) (Phase.conj_root h2 hw))
  intro he
  have : y = z*x := mul_right_cancel₀
    (show conj (z*x) ≠ 0 by simpa using unit_ne (roots_unit h2 hw))
    (he.trans (unit_conj (roots_unit h2 hw)).symm)
  exact outside h0 hn hr (this ▸ hy)

theorem gap (hh : 8 < h) {W : Finset ℂ} (hw : W.Nonempty) (hs : W ⊆ roots h)
    (hp : ∀ y ∈ W, Exposed h p y) : ∃ y ∈ W, Apex.edge h * y ∉ W := by
  have h0 : 0 < h := by omega
  let : NeZero h := ⟨h0.ne'⟩
  by_contra! hclosed
  obtain ⟨x,hx⟩ := hw
  have hi (i : ℕ) : Apex.edge h ^ i * x ∈ W := by
    induction i with
    | zero => simpa
    | succ i ih => rw [pow_succ',mul_assoc]; exact hclosed _ ih
  have hpos (y : ℂ) (hy : y ∈ roots h) : 0 < (y*conj p).re := by
    obtain ⟨i,_,he⟩ := (Apex.edge_root h0).eq_pow_of_pow_eq_one
      ((mem_roots h0).mp (mul_mem_roots h0 hy (Phase.conj_root h0 (hs hx))))
    rw [Chord.proj_swap]
    apply (hp y ?_).2.1
    have hconj : conj x * x = 1 := (mul_comm _ _).trans (unit_conj (roots_unit h0 (hs hx)))
    simpa only [he,mul_assoc,hconj,mul_one] using hi i
  have hsum := Finset.sum_pos hpos ⟨1,one_mem_roots h0⟩
  rw [← re_sum,← sum_mul,sum_roots (by omega),zero_mul,zero_re] at hsum
  exact lt_irrefl _ hsum


theorem normals (hh : 8 < h) (ha : A ⊆ roots h) (hg : General (insert p A))
    (hk : 2 ≤ (innerPoints (insert p A)).card) :
    ∃ Z : Finset ℂ, Z.card = 2*(innerPoints (insert p A)).card + 1 ∧
      ∀ w ∈ Z, Exposed h p w := by
  have h0 : 0 < h := by omega
  have h2 : 0 < 2*h := by omega
  let W := innerPoints (insert p A)
  change 2 ≤ W.card at hk
  have hs : W ⊆ roots h := (in_polygon h0 ha hg (large h0 ha hg hk)).trans ha
  have hf (x : ℂ) (hx : x ∈ W) := normal h0 ha hg hx (hs hx)
  obtain ⟨x,hx,hgap⟩ := gap hh (card_pos.mp (by omega : 0 < W.card)) hs hf
  let z := Apex.edge (2*h)
  have hz : z ∈ roots (2*h) := Moving.edge_mem (by omega)
  have hu := roots_unit h2 hz
  have hn : z ∉ roots h := fun h' =>
    (Apex.edge_root h2).pow_ne_one_of_pos_of_lt h0.ne' (by omega) ((mem_roots h0).mp h')
  have hc : conj z ∉ roots h := fun h' => hn (by simpa using Phase.conj_root h0 h')
  let U := W.image (conj z * ·)
  have hu' : U.card = W.card := card_image_of_injective _
    (mul_right_injective₀ (unit_ne (show ‖conj z‖ = 1 by simpa)))
  have hd : Disjoint W U := by
    apply disjoint_left.mpr
    intro y hy huy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp huy
    exact outside h0 hc (hs ht) (hs hy)
  have hex : z*x ∉ W ∪ U := by
    intro hm
    rcases mem_union.mp hm with hw|hw
    · exact outside h0 hn (hs hx) (hs hw)
    obtain ⟨t,ht,he⟩ := mem_image.mp hw
    have he' := congrArg (z * ·) he
    change z * (conj z * t) = z * (z * x) at he'
    rw [← mul_assoc,unit_conj hu,one_mul,← mul_assoc,← pow_two] at he'
    have hg' : z ^ 2 = Apex.edge h := Twin.square_edge h0
    rw [hg'] at he'
    exact hgap (he' ▸ ht)
  refine ⟨insert (z*x) (W ∪ U),?_,?_⟩
  · rw [card_insert_of_notMem hex,card_union_of_disjoint hd,hu',two_mul]
  intro y hy
  rcases mem_insert.mp hy with rfl | h
  · exact edge hh ha hg hx (hs hx) hz hn (Apex.edge_re _)
  rcases mem_union.mp h with hw|hw
  · exact hf _ hw
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hw
  exact edge hh ha hg ht (hs ht) (Phase.conj_root h2 hz) hc
    ((conj_re _).trans (Apex.edge_re _))


theorem Exposed.unique {v : ℂ} (hw : Exposed h p w) (hv : Exposed h p v)
    (he : -(w^2) = -(v^2)) : w = v := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (neg_inj.mp he) with h'|rfl
  · exact h'
  have hp := hw.2.1
  rw [map_neg,mul_neg,neg_re] at hp
  linarith [hv.2.1]

theorem Exposed.old (hh : 0 < h) (ha : OneLayer A h) (hw : Exposed h p w) :
    -(w^2) ∈ codes A := by
  rw [ha.dirs]
  apply mem_image.mpr
  exact ⟨w^2,(mem_roots hh).mpr (by rw [← pow_mul]; exact (mem_roots (by omega)).mp hw.1),
    neg_one_mul _⟩

theorem Exposed.missed (hh : 0 < h) (ha : A ⊆ roots h) (hn : p ∉ A)
    (hw : Exposed h p w) : -(w^2) ∉ A.image (fan p) := by
  intro he
  obtain ⟨y,hy,hy'⟩ := mem_image.mp he
  have hy0 : y - p ≠ 0 := sub_ne_zero.mpr (by rintro rfl; contradiction)
  have hu := unit_conj (roots_unit (by omega : 0 < 2*h) hw.1)
  have hu' := (div_eq_iff (show conj (y-p) ≠ 0 by
    exact fun h => hy0 (by simpa only [starRingEnd_self_apply,map_zero] using congrArg (starRingEnd ℂ) h))).mp hy'
  have hz : (y-p)*conj w = -conj ((y-p)*conj w) := by
    rw [map_mul,starRingEnd_self_apply]
    nth_rw 1 [hu',pow_two]
    linear_combination -w * conj (y-p) * hu
  have hr := congrArg Complex.re hz
  simp only [neg_re,conj_re,sub_mul,sub_re] at hr
  linarith [hw.2.2 _ (ha hy)]

/-- Each hidden vertex accounts for a tangent and a side. At least one
additional side lies at the end of a chain of hidden vertices. -/
theorem lower (hh : 8 < h) (ha : OneLayer A h) (hg : General (insert p A))
    (hk : 2 ≤ (innerPoints (insert p A)).card) :
    (insert p A).card + 2*(innerPoints (insert p A)).card ≤ (codes (insert p A)).card := by
  have h0 : 0 < h := by omega
  have hp := large h0 ha.sub hg hk
  have hn : p ∉ A := fun hm => hp.ne' (roots_unit h0 (ha.sub hm))
  obtain ⟨Z,hz,he⟩ := normals hh ha.sub hg hk
  let D := Z.image fun w => -(w^2)
  have hd : D.card = Z.card := card_image_of_injOn
    (fun w hw v hv h' => (he w hw).unique (he v hv) h')
  have hd' : D ⊆ codes A := by
    intro t ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    exact (he w hw).old h0 ha
  have hdis : Disjoint D (A.image (fan p)) := by
    apply disjoint_left.mpr
    intro t ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    exact (he _ hw).missed h0 ha.sub hn
  rw [codes_insert hn,card_insert_of_notMem hn]
  have hl := card_le_card (union_subset_union hd' (Subset.refl (A.image (fan p))))
  rw [card_union_of_disjoint hdis,hd,hz,
    card_image_of_injOn (hg.fan_injective (mem_insert_self _ _) (subset_insert p A) hn)] at hl
  omega

end Hidden

end Directions
