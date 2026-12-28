module

public import Directions.Occupancy.EvenFour

/-!
# Adding a point in new directions

Every forbidden direction through an old point eliminates at most two
members of any candidate set in general position. The same argument
works for a circle and for a small circle inside the convex hull.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {P T : Finset ℂ} {x y z p d : ℂ}

theorem codes_insert (hp : p ∉ P) :
    codes (insert p P) = codes P ∪ P.image (fan p) := by
  apply Subset.antisymm
  · intro d hd
    obtain ⟨x,hx0,y,hy0,hn,rfl⟩ := mem_codes.mp hd
    rcases mem_insert.mp hx0 with rfl|hx
    · rw [code_sub_swap]
      exact mem_union_right _ (mem_image_of_mem (fan x) ((mem_insert.mp hy0).resolve_left hn.symm))
    rcases mem_insert.mp hy0 with rfl|hy
    · exact mem_union_right _ (mem_image_of_mem (fan y) hx)
    exact mem_union_left _ (code_sub_mem hx hy hn)
  refine union_subset (codes_mono (subset_insert ..)) (image_subset_iff.mpr ?_)
  intro x hx
  exact code_sub_mem (mem_insert_of_mem hx) (mem_insert_self ..) (fun h => hp (h ▸ hx))

/-- The upper endpoint needs no general-position hypothesis. -/
theorem lines_le_choose (P : Finset ℂ) : (lines P).card ≤ P.card.choose 2 := by
  rw [card_lines]
  induction P using Finset.induction_on with
  | empty => simp [codes]
  | @insert p P hp ih =>
    rw [codes_insert hp,card_insert_of_notMem hp,Nat.choose_succ_succ,Nat.choose_one_right,
      Nat.add_comm P.card]
    exact (card_union_le ..).trans (Nat.add_le_add ih card_image_le)

theorem Phase.UnitSet.general (hu : Phase.UnitSet P) : General P := by
  intro x hx y hy z hz hxy hxz hyz
  rw [collinear_iff_code hxy hxz,code_chord (hu _ hy) (hu _ hx) hxy.symm,
    code_chord (hu _ hz) (hu _ hx) hxz.symm,neg_inj,mul_left_inj' (unit_ne (hu _ hx))]
  exact hyz

theorem fan_chord (hpx : p ≠ x) (hpy : p ≠ y) (hxy : x ≠ y)
    (he : fan p x = fan p y) : fan p x = code (y-x) := by
  have hcol : Collinear ℝ ({x,p,y} : Set ℂ) := by
    rw [Set.insert_comm]
    exact (collinear_iff_code hpx hpy).mpr he
  rw [fan,code_sub_swap]
  exact (collinear_iff_code hpx.symm hxy).mp hcol

def Fresh (P : Finset ℂ) (p : ℂ) : Prop :=
  p ∉ P ∧ ∀ x ∈ P, fan p x ∉ codes P

theorem Fresh.inj (h : Fresh P p) : Set.InjOn (fan p) (↑P : Set ℂ) := by
  intro x hx y hy he
  by_contra hn
  apply h.2 _ hx
  have hx' : p ≠ x := fun e => h.1 (e.symm ▸ hx)
  have hy' : p ≠ y := fun e => h.1 (e.symm ▸ hy)
  rw [fan_chord hx' hy' hn he]
  exact code_sub_mem hy hx (Ne.symm hn)

theorem Fresh.count (h : Fresh P p) :
    (lines (insert p P)).card = (lines P).card + P.card := by
  have hd : Disjoint (codes P) (P.image (fan p)) := by
    apply disjoint_left.mpr
    intro d hd hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact h.2 x hx hd
  rw [card_lines,card_lines,codes_insert h.1,card_union_of_disjoint hd,card_image_of_injOn h.inj]

theorem General.fibre_le_two (hg : General T) (p d : ℂ) :
    (T.filter (fun t => p ≠ t ∧ fan p t = d)).card ≤ 2 := by
  by_contra! h
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp h
  obtain ⟨hx,hpx,ex⟩ := mem_filter.mp hx
  obtain ⟨hy,hpy,ey⟩ := mem_filter.mp hy
  obtain ⟨hz,hpz,ez⟩ := mem_filter.mp hz
  apply hg _ hx _ hy _ hz hxy hxz hyz
  rw [collinear_iff_code hxy hxz,← fan_chord hpx hpy hxy (ex.trans ey.symm),
    ← fan_chord hpx hpz hxz (ex.trans ez.symm)]

def budget (P : Finset ℂ) := P.card + P.card * (codes P).card * 2

theorem General.fresh (hg : General T) (hl : budget P < T.card) : ∃ p ∈ T, Fresh P p := by
  let U := P ×ˢ codes P
  let B := fun q : ℂ × ℂ => T.filter (fun t => q.1 ≠ t ∧ fan q.1 t = q.2)
  have h := card_biUnion_le_card_mul U B 2 (fun q _ => hg.fibre_le_two q.1 q.2)
  have h' := (card_union_le P (U.biUnion B)).trans (Nat.add_le_add_left h P.card)
  simp only [U,card_product] at h'
  have hs : ¬ T ⊆ P ∪ U.biUnion B := fun he => (hl.not_ge ((card_le_card he).trans h'))
  obtain ⟨p,hp,hn⟩ := not_subset.mp hs
  have hnp : p ∉ P := fun h => hn (mem_union_left _ h)
  refine ⟨p,hp,hnp,?_⟩
  intro x hx hd
  apply hn
  refine mem_union_right _ (mem_biUnion.mpr ⟨(x,fan p x),mem_product.mpr ⟨hx,hd⟩,?_⟩)
  exact mem_filter.mpr ⟨hp,fun e => hnp (e ▸ hx),code_sub_swap ..⟩


theorem fresh_circle (P : Finset ℂ) : ∃ p, ‖p‖ = 1 ∧ Fresh P p := by
  let k := budget P + 1
  have hk : 0 < k := Nat.succ_pos _
  have hu : Phase.UnitSet (roots k) := fun _ => roots_unit hk
  obtain ⟨p,hp,hn⟩ := hu.general.fresh (P := P) (by rw [card_roots hk]; exact Nat.lt_succ_self _)
  exact ⟨p,hu p hp,hn⟩

/-- Any nonempty open region contains a point giving only new directions. -/
theorem fresh_open (P : Finset ℂ) {U : Set ℂ} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ p ∈ U, Fresh P p := by
  obtain ⟨c,hc⟩ := hu
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho c hc
  let k := budget P + 1
  have hk : 0 < k := Nat.succ_pos _
  have ht : Phase.UnitSet (roots k) := fun _ => roots_unit hk
  let s := r/2
  have hsp : 0 < s := half_pos hr
  let F := (multiplyBy (s : ℂ) (ofReal_ne_zero.mpr hsp.ne')).trans
    (AffineEquiv.constVAdd ℝ ℂ c)
  have hg := ht.general.image_affine F
  obtain ⟨p,hp,hn⟩ := hg.fresh (P := P) (by
    rw [card_image_of_injective _ F.injective,card_roots hk]
    exact Nat.lt_succ_self _)
  refine ⟨p,hs ?_,hn⟩
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
  change c + (s : ℂ)*z ∈ Metric.ball c r
  rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_of_nonneg hsp.le,
    ht _ hz,mul_one]
  exact half_lt_self hr

theorem Phase.UnitSet.interior_add (hu : Phase.UnitSet P) (hc : 3 ≤ P.card) :
    (lines P).card + P.card ∈ spectrum (P.card+1) := by
  obtain ⟨p,hp,hf⟩ := fresh_open P isOpen_interior (hu.general.hull_interior hc)
  have hg := Filling.general_fan hu hf.inj
  have hh : convexHull ℝ (↑(insert p P : Finset ℂ) : Set ℂ) =
      convexHull ℝ (P : Set ℂ) := by
    rw [coe_insert]
    exact Set.Subset.antisymm
      (convexHull_min (Set.insert_subset (interior_subset hp) (subset_convexHull ..))
        (convex_convexHull ..))
      (convexHull_mono (Set.subset_insert ..))
  refine ⟨_,p,card_insert_of_notMem hf.1,hg,(single_iff_unique hg).mpr ?_,hf.count⟩
  rw [UniqueInterior,hh]
  refine ⟨mem_insert_self ..,hp,?_⟩
  intro x hx hxi
  apply (mem_insert.mp hx).resolve_right
  intro h
  exact Set.disjoint_left.mp (disjoint_interior_extremePoints _) hxi
    (extreme_of_unit (fun t ht => (hu t ht).le) h (hu x h))

end Directions
