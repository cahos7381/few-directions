/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Growth.CGKhovCone

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Eventual polynomial growth in an arbitrary commutative monoid. -/

namespace ComplexGap

namespace Khovanskii

open TaperD
open scoped Topology Pointwise

open Polynomial

variable {G : Type*} [CommMonoid G] [DecidableEq G] {d : ℕ}

theorem powers (p : Fin (d+1) → G) (n : ℕ) :
    (univ.image p)^n=(words d n).image (mon p) := by
  induction n with
  | zero => simp [zero_words,mon]; rfl
  | succ n ih =>
    rw [pow_succ,ih]
    ext x
    constructor
    · intro h
      obtain ⟨y,hy,z,hz,rfl⟩ := mem_mul.mp h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨a+TaperD.unit i,mem_words.mpr (by rw [sum_unit,mem_words.mp ha]),
        by rw [mon_add,mon_unit]⟩
    intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    have hpos : 0<∑ i,a i := by rw [mem_words.mp ha];omega
    obtain ⟨i,_,hi⟩ := (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hpos
    have hsub : a-TaperD.unit i∈words d n := by
      apply mem_words.mpr
      apply Nat.add_right_cancel (m:=1)
      rw [←sum_unit _ i,peel hi,mem_words.mp ha]
    exact mem_mul.mpr ⟨_,mem_image_of_mem _ hsub,_,mem_image_of_mem p (mem_univ i),
      by rw [←mon_unit p i,←mon_add,peel hi]⟩

theorem power_count (p : Fin (d+1) → G) :
    ∃ E : Finset (Word d), ∀ n : ℕ, ((univ.image p)^n).card=(standard 0 E n).card := by
  obtain ⟨E,hE⟩ := generators p
  refine ⟨E,fun n => ?_⟩
  rw [powers,reduced,card_image_of_injOn (reduced_inj p n)]
  congr 1
  ext a
  simp [standard,hE]

omit [CommMonoid G] in
theorem listing (S : Finset G) (h : S.Nonempty) :
    ∃ d : ℕ, ∃ p : Fin (d+1) → G, univ.image p=S := by
  let d := S.card-1
  let e := (Fintype.equivFinOfCardEq (show Fintype.card S=d+1 from
    (Fintype.card_coe _).trans (Nat.sub_add_cancel (card_pos.mpr h)).symm)).symm
  refine ⟨d,fun i => e i,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (e i).property
  intro hx
  exact mem_image.mpr ⟨e.symm ⟨x,hx⟩,mem_univ _,by simp⟩

end Khovanskii

open Polynomial
open scoped Pointwise

theorem khovanskii (F : Type*) [Field F] [CharZero F] {G : Type*} [CommMonoid G]
    [DecidableEq G] (S : Finset G) :
    ∃ P : F[X], ∀ᶠ n : ℕ in atTop, ((S^n).card:F)=P.eval (n:F) := by
  by_cases h : S.Nonempty
  · obtain ⟨d,p,rfl⟩ := Khovanskii.listing S h
    obtain ⟨E,hE⟩ := Khovanskii.power_count p
    simp_rw [hE]
    exact Khovanskii.standard_poly F E 0
  rw [not_nonempty_iff_eq_empty.mp h]
  refine ⟨0,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  simp [pow_succ]

theorem khovanskii_add (F : Type*) [Field F] [CharZero F] {G : Type*} [AddCommMonoid G]
    [DecidableEq G] (S : Finset G) :
    ∃ P : F[X], ∀ᶠ n : ℕ in atTop, ((n • S).card:F)=P.eval (n:F) := by
  have he (n : ℕ) : (n • S).image Multiplicative.ofAdd = (S.image Multiplicative.ofAdd)^n := by
    induction n with
    | zero => simp; rfl
    | succ n ih =>
      rw [succ_nsmul,pow_succ,←ih]
      ext x
      simp only [mem_image,Finset.mem_mul,Finset.mem_add]
      constructor
      · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
        exact ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
      rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
      exact ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
  obtain ⟨P,hP⟩ := khovanskii F (S.image Multiplicative.ofAdd)
  refine ⟨P,?_⟩
  filter_upwards [hP] with n hn
  rw [←he,card_image_of_injective _ Multiplicative.ofAdd.injective] at hn
  exact hn

end ComplexGap

end Directions.Critical
