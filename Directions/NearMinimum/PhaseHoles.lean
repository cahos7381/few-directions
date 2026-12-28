module

public import Directions.Occupancy.CompleteLifts

/-!
# Missing products and rotational symmetries

On an antipodal transversal, each missing product determines a reflection,
and any pair of missing products determines a rotation. In particular the
missing products, if nonempty, form a single coset of the rotation group.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Phase

open Complex

variable {q h : ℕ} {S T : Finset ℂ} {p c x y : ℂ}

structure HalfSet (S : Finset ℂ) (q : ℕ) : Prop where
  even : Even q
  pos : 2 ≤ q
  sub : S ⊆ roots (2*q)
  size : S.card = q
  free : AntipodeFree S

def holes (S : Finset ℂ) (q : ℕ) := roots (2*q) \ (S*S)

def periods (S : Finset ℂ) (q : ℕ) := (roots (2*q)).filter fun c => ∀ x ∈ S, c*x ∈ S

structure Marked (S : Finset ℂ) (q : ℕ) (p : ℂ) : Prop extends HalfSet S q where
  base : 1 ∈ S
  gap : p ∈ holes S q

theorem Pattern.half (hs : Pattern S q) : HalfSet S q :=
  ⟨hs.even,hs.pos,hs.sub,hs.size,hs.free⟩

theorem HalfSet.twice (hs : HalfSet S q) : 0 < 2*q := by have := hs.pos; omega
theorem HalfSet.units (hs : HalfSet S q) : UnitSet S :=
  fun _ hx => roots_unit hs.twice (hs.sub hx)

theorem HalfSet.choice (hs : HalfSet S q) (hx : x ∈ roots (2*q)) : x ∈ S ∨ -x ∈ S := by
  have hp := hs.twice
  have ht : S.image (-·) ⊆ roots (2*q) := by
    apply image_subset_iff.mpr
    intro t ht
    rw [mem_roots hp,(even_two_mul q).neg_pow]
    exact (mem_roots hp).mp (hs.sub ht)
  have hd : Disjoint S (S.image (-·)) := by
    refine disjoint_left.mpr fun _ h h' => ?_
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h'
    exact hs.free _ hu h
  have he := eq_of_subset_of_card_le (union_subset hs.sub ht) (by
    rw [card_union_of_disjoint hd, card_image_of_injective _ neg_injective,
      card_roots hp,hs.size,two_mul])
  exact (mem_union.mp (he.symm.subset hx)).imp_right fun h => by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    rwa [neg_neg]

theorem HalfSet.sum (hs : HalfSet S q) :
    (holes S q).card + (S*S).card = 2*q := by
  have he : S*S ⊆ roots (2*q) := by
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hz
    exact mul_mem_roots hs.twice (hs.sub hu) (hs.sub hv)
  rw [holes,card_sdiff_add_card_eq_card he,card_roots hs.twice]

theorem Pattern.holes_card (hs : Pattern S q) : (holes S q).card = 1 := by
  have := hs.half.sum
  have := hs.products
  omega

theorem HalfSet.pattern (hs : HalfSet S q) (he : (holes S q).card = 1) : Pattern S q :=
  ⟨hs.even,hs.pos,hs.sub,hs.size,hs.free,by have := hs.sum; omega⟩

theorem HalfSet.negative (hs : HalfSet S q) (hp : p ∈ holes S q) : p^q = -1 := by
  have hu := (mem_roots hs.twice).mp (mem_sdiff.mp hp).1
  rw [mul_comm 2,pow_mul] at hu
  refine (sq_eq_one_iff.mp hu).resolve_left ?_
  intro he
  have hv := unit_ne (roots_unit hs.twice (mem_sdiff.mp hp).1)
  obtain ⟨t,ht⟩ := root_exists (by decide : 0 < 2) hv
  have ht' : t ∈ roots (2*q) := by rw [mem_roots hs.twice,pow_mul,ht,he]
  apply (mem_sdiff.mp hp).2
  rw [← ht]
  rcases hs.choice ht' with h|h
  · rw [pow_two];exact mul_mem_mul h h
  rw [← neg_sq,pow_two]
  exact mul_mem_mul h h

theorem HalfSet.nz (hs : HalfSet S q) (hp : p ∈ holes S q) : p ≠ 0 :=
  unit_ne (roots_unit hs.twice (mem_sdiff.mp hp).1)

theorem HalfSet.reflect (hs : HalfSet S q) (hp : p ∈ holes S q) (hx : x ∈ S) :
    -(p/x) ∈ S := by
  have hv : p/x ∈ roots (2*q) := by
    rw [div_eq_mul_inv]
    exact mul_mem_roots hs.twice (mem_sdiff.mp hp).1 (inv_mem_roots hs.twice (hs.sub hx))
  refine (hs.choice hv).resolve_left fun he => (mem_sdiff.mp hp).2 ?_
  exact mem_mul.mpr ⟨_,he,_,hx,div_mul_cancel₀ _ (unit_ne (hs.units _ hx))⟩

theorem HalfSet.identity (hs : HalfSet S q) : 1 ∈ periods S q :=
  mem_filter.mpr ⟨one_mem_roots hs.twice,fun _ hx => by rwa [one_mul]⟩

theorem HalfSet.inverse (hs : HalfSet S q) (hc : c ∈ periods S q) : c⁻¹ ∈ periods S q := by
  obtain ⟨hr,hc⟩ := mem_filter.mp hc
  have hn := unit_ne (roots_unit hs.twice hr)
  refine mem_filter.mpr ⟨inv_mem_roots hs.twice hr,?_⟩
  intro x hx
  have hu := mul_mem_roots hs.twice (inv_mem_roots hs.twice hr) (hs.sub hx)
  refine (hs.choice hu).resolve_right fun hh => hs.free _ hx ?_
  simpa [mul_inv_cancel_left₀ hn] using hc _ hh

theorem HalfSet.group (hs : HalfSet S q) : periods S q = roots (periods S q).card := by
  have hu : UnitSet (periods S q) := fun _ hx => roots_unit hs.twice (mem_filter.mp hx).1
  obtain ⟨A,ha⟩ := exists_lift hu
  have hg : IsFiniteSubgroup A := by
    constructor
    · rw [← mem_coords,ha]
      exact hs.identity
    · intro x y hx hy
      rw [← mem_coords,ha] at hx hy ⊢
      obtain ⟨hr,hx⟩ := mem_filter.mp hx
      obtain ⟨ht,hy⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mul_mem_roots hs.twice hr ht,fun z hz => by
        rw [Units.val_mul,mul_assoc];exact hx _ (hy _ hz)⟩
    intro x hx
    rw [← mem_coords,ha] at hx ⊢
    simpa using hs.inverse hx
  rw [← ha,card_coords,hg.coords_eq_roots]

theorem HalfSet.ratio (hs : HalfSet S q) (hp : p ∈ holes S q) (hc : c ∈ holes S q) :
    c/p ∈ periods S q := by
  have hz : c/p ∈ roots (2*q) := by
    rw [div_eq_mul_inv]
    exact mul_mem_roots hs.twice (mem_sdiff.mp hc).1 (inv_mem_roots hs.twice (mem_sdiff.mp hp).1)
  refine mem_filter.mpr ⟨hz,fun x hx => ?_⟩
  have h := hs.reflect hc (hs.reflect hp hx)
  rwa [div_neg,neg_neg,div_div_eq_mul_div,← div_mul_eq_mul_div] at h

theorem HalfSet.shift (hs : HalfSet S q) (hp : p ∈ holes S q) (hc : c ∈ periods S q) :
    p*c ∈ holes S q := by
  have hr := (mem_filter.mp hc).1
  have hn := unit_ne (roots_unit hs.twice hr)
  refine mem_sdiff.mpr ⟨mul_mem_roots hs.twice (mem_sdiff.mp hp).1 hr,?_⟩
  intro ht
  obtain ⟨x,hx,y,hy,he⟩ := mem_mul.mp ht
  refine (mem_sdiff.mp hp).2 (mem_mul.mpr ⟨_,(mem_filter.mp (hs.inverse hc)).2 _ hx,_,hy,?_⟩)
  rw [mul_assoc,he,mul_comm p,inv_mul_cancel_left₀ hn]

theorem HalfSet.coset (hs : HalfSet S q) (hp : p ∈ holes S q) :
    holes S q = (periods S q).image (p*·) := by
  ext x
  exact ⟨fun hx => mem_image.mpr ⟨_,hs.ratio hp hx,mul_div_cancel₀ _ (hs.nz hp)⟩,
    fun hx => by obtain ⟨_,hc,rfl⟩ := mem_image.mp hx; exact hs.shift hp hc⟩

theorem HalfSet.periods_eq (hs : HalfSet S q) (hp : p ∈ holes S q) :
    periods S q = roots (holes S q).card := by
  rw [hs.coset hp,card_image_of_injective _ (mul_right_injective₀ (hs.nz hp)),← hs.group]

theorem HalfSet.order (hs : HalfSet S q) (hp : p ∈ holes S q) :
    Odd (holes S q).card ∧ (holes S q).card ∣ q := by
  let r := (holes S q).card
  have hr : 0 < r := card_pos.mpr ⟨p,hp⟩
  have ho : Odd r := by
    apply Nat.not_even_iff_odd.mp
    intro he
    have h : -1 ∈ periods S q := by
      rw [hs.periods_eq hp,mem_roots hr]
      exact he.neg_one_pow
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by rw [hs.size];have := hs.pos;omega)
    exact hs.free _ hx (by simpa using (mem_filter.mp h).2 _ hx)
  refine ⟨ho,(Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_left ?_⟩
  have ht := isPrimitiveRoot_exp r hr.ne'
  have hu : exp (2*Real.pi*I/r) ∈ periods S q := by
    rw [hs.periods_eq hp,mem_roots hr]
    exact ht.pow_eq_one
  exact (ht.pow_eq_one_iff_dvd _).mp ((mem_roots hs.twice).mp (mem_filter.mp hu).1)

theorem Marked.periods (hs : Marked S q p) (he : (holes S q).card = h) :
    Phase.periods S q = roots h := by rw [hs.toHalfSet.periods_eq hs.gap,he]

theorem Marked.gaps (hs : Marked S q p) (he : (holes S q).card = h) :
    holes S q = layer h p := by rw [hs.toHalfSet.coset hs.gap,hs.periods he,layer]

end Phase

end Directions
