module

public import Addenda.Counting.Corona28OppositeBits

/-!
# Odd periods descend through the binary encoding
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {P Q U V X Y C D T S A B : Finset ℂ} {h q k r n m e : ℕ} {a b c d g v z x y : ℂ}


namespace Opposite

theorem decode_lift (hh : 0<h) (hk : 0<k) (hd : d≠0) (X : Finset ℂ) :
    decode (h*k) d (Phase.lift h X)=Phase.lift h (decode k (d^h) X) := by
  ext x
  rw [mem_lift hh,decode,decode,mem_union,mem_union]
  change (x∈Phase.lift h X ∨ x∈Bands.flip d (roots (h*k) \ Phase.lift h X)) ↔
    (x^h∈X ∨ x^h∈Bands.flip (d^h) (roots k \ X))
  rw [mem_lift hh,flip_at hd,flip_at (pow_ne_zero _ hd),mem_sdiff,mem_sdiff,
    mem_lift hh,mem_roots (Nat.mul_pos hh hk),mem_roots hk,pow_mul,div_pow]

theorem lift_free (hh : 0<h) (hu : UnitSet X) (hn : X.Nonempty) :
    AntipodeFree (Phase.lift h X) ↔ Odd h ∧ AntipodeFree X := by
  have root (x : ℂ) (hx : x∈X) := root_exists hh (unit_ne (hu _ hx))
  constructor
  · intro hfree
    have ho : Odd h := by
      by_contra hh'
      obtain ⟨x,hx⟩ := hn
      obtain ⟨y,hy⟩ := root _ hx
      exact hfree y ((mem_lift hh).mpr (by rwa [hy]))
        ((mem_lift hh).mpr (by rw [(Nat.not_odd_iff_even.mp hh').neg_pow,hy];exact hx))
    refine ⟨ho,?_⟩
    intro x hx hx'
    obtain ⟨y,hy⟩ := root _ hx
    exact hfree y ((mem_lift hh).mpr (by rwa [hy]))
      ((mem_lift hh).mpr (by rwa [ho.neg_pow,hy]))
  rintro ⟨ho,hf⟩ y hy hy'
  exact hf _ ((mem_lift hh).mp hy) (by simpa only [mem_lift hh,ho.neg_pow] using hy')

theorem periodic_iff (hh : 0<h) (hk : 0<k) (hd : d^(h*k)= -1) :
    X∈((freeBits (h*k) d).filter (fun X => Periodic X h)) ↔
      Odd h ∧ X∈(freeBits k (d^h)).image (Phase.lift h) := by
  have hp := Nat.mul_pos hh hk
  have hn := unit_ne (roots_unit (by omega : 0<2*(h*k)) (double_root hp hd))
  have he : (d^h)^k= -1 := by rwa [←pow_mul]
  have step (Y) (hy : Y⊆roots k) :
      AntipodeFree (decode (h*k) d (Phase.lift h Y)) ↔
        Odd h ∧ AntipodeFree (decode k (d^h) Y) := by
    have s := choosing hk he hy
    rw [decode_lift hh hk hn,lift_free hh s.unit (card_pos.mp (by rw [s.size];exact hk))]
  rw [mem_filter,in_freeBits]
  constructor
  · rintro ⟨⟨hs,hf⟩,hper⟩
    have hw := (fixed_eq hh hk).subset (mem_filter.mpr ⟨mem_powerset.mpr hs,hper⟩)
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hw
    have hy := mem_powerset.mp hY
    obtain ⟨ho,hf'⟩ := (step Y hy).mp hf
    exact ⟨ho,mem_image.mpr ⟨Y,in_freeBits.mpr ⟨hy,hf'⟩,rfl⟩⟩
  rintro ⟨ho,hw⟩
  obtain ⟨Y,hY,rfl⟩ := mem_image.mp hw
  obtain ⟨hy,hf⟩ := in_freeBits.mp hY
  have hmem := (fixed_eq hh hk).symm.subset
    (mem_image_of_mem (Phase.lift h) (mem_powerset.mpr hy))
  obtain ⟨hs,hp⟩ := mem_filter.mp hmem
  exact ⟨⟨mem_powerset.mp hs,(step Y hy).mpr ⟨ho,hf⟩⟩,hp⟩

theorem periodic_count (hk : 0<k) (hd : d^k= -1) (he : e∈k.divisors) :
    ((freeBits k d).filter (fun X => Periodic X e)).card=
      if Odd e then 2^((k/e+1)/2) else 0 := by
  have hp := Nat.pos_of_mem_divisors he
  have ht := Nat.mul_div_cancel' (Nat.mem_divisors.mp he).1
  have hv : 0<k/e := Nat.div_pos (Nat.le_of_dvd hk (Nat.mem_divisors.mp he).1) hp
  have hw (X) : X∈((freeBits k d).filter (fun X => Periodic X e)) ↔
      Odd e ∧ X∈(freeBits (k/e) (d^e)).image (Phase.lift e) := by
    have h := periodic_iff (X:=X) (d:=d) hp hv (by rwa [ht])
    rwa [ht] at h
  by_cases ho : Odd e
  · have hm : ((freeBits k d).filter (fun X => Periodic X e))=
        (freeBits (k/e) (d^e)).image (Phase.lift e) := by
      ext X
      rw [hw,and_iff_right ho]
    rw [hm,ite_eq_left ho,card_image_of_injOn,bits_count hv (by rwa [←pow_mul,ht])]
    intro X hx Y hy
    exact lift_injective hp (fun _ h => roots_unit hv ((in_freeBits.mp hx).1 h))
      (fun _ h => roots_unit hv ((in_freeBits.mp hy).1 h))
  rw [ite_eq_right ho,card_eq_zero]
  exact eq_empty_iff_forall_notMem.mpr fun X hx => ho (((hw X).mp hx).1)

end Opposite

end Directions.Corona
