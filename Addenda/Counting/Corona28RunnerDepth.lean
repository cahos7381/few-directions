module

public import Addenda.Counting.Corona28RunnerRecursion

/-!
# Arithmetic and geometry of the exceptional fibre
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {U V X Y C D T S A B : Finset ℂ} {h q k r : ℕ} {a b c d g z x y : ℂ}


variable {e j n m : ℕ}

/-- The points of a punctured polygon lie in one orbit of its ambient order. -/
theorem puncture_step (hs : Punctured T e) (he : 0<e) : InOrbit T (2*e) := by
  obtain ⟨z,hz,rfl⟩ := hs
  have hp : 0<2*e := by omega
  have hf : shift z (hole e (Phase.target e)) ⊆ layer (2*e) z :=
    image_mono _ (erase_subset ..)
  exact fun _ hx _ hy => layer_orbit hp (unit_ne hz) _ (hf hx) _ (hf hy)

theorem proper_factor (hd : n∣m) (hm : 0<m) (hne : n≠m) : 2*n≤m := by
  obtain ⟨q,rfl⟩ := hd
  have hq : 2≤q := by
    by_contra! h
    interval_cases q <;> simp_all
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ hq

theorem puncture_divides (hs : Punctured T e) (he : 2≤e) (ho : InOrbit T h)
    (ht : UnitSet T) (hw : 2*e=T.card+1) : 2*e∣h := by
  have hp : 0<2*e := by omega
  have hr := puncture_step hs (by omega)
  have hg : InOrbit T (Nat.gcd (2*e) h) := by
    intro x hx y hy
    have hn := unit_ne (ht _ hy)
    have hf (j : ℕ) : (x/y)^j=1 ↔ x^j=y^j := by rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ hn)]
    rw [←hf,pow_gcd_eq_one,hf,hf]
    exact ⟨hr _ hx _ hy,ho _ hx _ hy⟩
  have hl := hg.card (Nat.gcd_pos_of_pos_left _ hp) ht
  apply Nat.gcd_eq_left_iff_dvd.mp
  by_contra hn
  have := proper_factor (Nat.gcd_dvd_left _ h) hp hn
  omega

theorem words_cap (he : 0<e) : (primitiveWords e).card≤2^e := by
  have hs : primitiveWords e ⊆ (roots e).powerset := filter_subset _ _
  have hc := card_le_card hs
  rwa [card_powerset,card_roots he] at hc

theorem single_cap (ht : UnitSet T) (hc : T.card=1) : (catalogue T).card≤2 := by
  have he := catalogue_bound ht
  rw [hc] at he
  exact he.trans (by decide)

theorem full_gap (s : Split A T h b) (f : Solution A T) (hr : RigidChoice T)
    (hn : ¬Punctured T A.card) (he : proj h T=layer (proj h T).card (b^2)) :
    2*(slice h A b).card<h := by
  have ht : UnitSet T := by rw [←f.labels];exact f.unit.prod f.unit
  have hp := s.low.pos
  have hm := s.low.many
  have hw := s.outer.width
  have hq : 0<(proj h T).card := by omega
  have hr' : proj h T / proj h T ⊆ roots (proj h T).card := by
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_div.mp hx
    have hu := unit_ne (power_unit ht h _ hz)
    rw [mem_roots hq,div_pow,div_eq_one_iff_eq (pow_ne_zero _ hu)]
    exact layer_orbit hq (pow_ne_zero 2 (unit_ne (s.label f.unit)))
      _ (he.subset hy) _ (he.subset hz)
  have hs := s.size
  have hj := card_pos.mpr (in_fibre s.alone.1)
  have hh := Nat.mul_le_mul_right h (show 1≤(proj h A).card-1 by omega)
  rw [one_mul] at hh
  have ha : 2≤A.card := by omega
  have hh' := Critical.spread ht hr ha f.width hn hp hq hr'
  have hv : (proj h T).card=2*((proj h A).card-1)+1 := by omega
  rw [hv,mul_add,mul_one,mul_comm h,mul_assoc] at hh'
  omega

/-- The isolated-point family, up to rotation. -/
def FringeForm (T : Finset ℂ) (k h : ℕ) :=
  ∃ r:ℕ, 0<r ∧ k=r*h+1 ∧ ∃ z:ℂ, ‖z‖=1 ∧ T=shift z (fringe h r)

theorem fringe_form (s : Split A T h b) (f : Solution A T)
    (he : proj h T=layer (proj h T).card (b^2)) (hc : (slice h A b).card=1) :
    FringeForm T A.card h := by
  let r := (proj h A).card-1
  have hr : 0<r := by unfold r;have := s.low.many;omega
  have hw := s.outer.width
  have hq : (proj h T).card=2*r+1 := by unfold r;omega
  have hp := s.low.pos
  have hv : (slice h T (b*b)).card=1 := by have := s.inner.width;omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<(slice h T (b*b)).card by omega)
  have ht : UnitSet T := by rw [←f.labels];exact f.unit.prod f.unit
  have hu := ht _ (in_slice.mp ha).1
  have hn := unit_ne hu
  have hs : A.card=r*h+1 := by rw [s.size,hc]
  refine ⟨r,hr,hs,a,hu,eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    refine mem_shift.mpr ⟨x/a,?_,mul_div_cancel₀ _ hn⟩
    rw [fringe,mem_spray hp,div_eq_one_iff_eq hn]
    by_cases hx' : x^h=b*b
    · exact .inl (card_le_one_iff.mp hv.le (in_slice.mpr ⟨hx,hx'⟩) ha)
    have hx'' := he.subset (in_proj.mpr ⟨x,hx,rfl⟩)
    have ha' := he.subset (in_proj.mpr ⟨a,(in_slice.mp ha).1,rfl⟩)
    rw [hq] at hx'' ha'
    have hj : 0<2*r+1 := by omega
    right
    apply mem_erase.mpr
    rw [div_pow,mem_roots hj,div_pow,div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero _ hn))]
    exact ⟨by rw [Ne,div_eq_one_iff_eq (pow_ne_zero _ hn),(in_slice.mp ha).2];exact hx',
      layer_orbit hj (pow_ne_zero 2 (unit_ne (s.label f.unit))) _ hx'' _ ha'⟩
  rw [shift_size hn,fringe_size hp]
  have := f.width
  omega

theorem FringeForm.value (s : FringeForm T k h) (hh : 3≤h) :
    (catalogue T).card=2^(k/h+1) := by
  obtain ⟨r,hr,rfl,z,hz,rfl⟩ := s
  have hp : 0<h := by omega
  rw [catalogue_rotation (fringe_unit hp _) (fringe_odd hp _) hz,fringe_count hh,
    mul_comm r h,Nat.mul_add_div hp,Nat.div_eq_of_lt (by omega : 1<h),add_zero]

end Directions.Corona
