module

public import Addenda.Configurations.Bands28Orbits
public import Directions.NearMinimum.PhaseCycles

/-!
# Counting arbitrary deleted samples up to rotations within layers
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}

def spin (h : ℕ) (P : Finset ℂ) : Finset (Finset ℂ) :=
  (roots h).image (fun c => shift c P)

theorem spin_turn (hh : 0<h) (hc : c∈roots h) (P) :
    spin h (shift c P)=spin h P := by
  have hn := unit_ne (roots_unit hh hc)
  ext S
  rw [spin,spin,mem_image,mem_image]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,mul_mem_roots hh hz hc,(shift_comp ..).symm⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨_,mul_mem_roots hh hz (inv_mem_roots hh hc),by rw [shift_comp,inv_mul_cancel_right₀ hn]⟩

theorem spin_eq (hh : 0<h) :
    spin h P=spin h Q ↔ ∃ c∈roots h, shift c P=Q := by
  constructor
  · intro he
    have hm : Q∈spin h Q := mem_image.mpr ⟨_,one_mem_roots hh,shift_one Q⟩
    exact mem_image.mp (he.symm.subset hm)
  rintro ⟨z,hz,rfl⟩
  exact (spin_turn hh hz P).symm

theorem spin_uniform (hh : 0<h) (hu : UnitSet X) (hc : c∈roots h) :
    Cycles.Uniform (Phase.lift h X) (Symmetry.rotation c) (orderOf c) := by
  have hn := unit_ne (roots_unit hh hc)
  have hd := orderOf_dvd_of_pow_eq_one ((mem_roots hh).mp hc)
  refine ⟨Nat.pos_of_dvd_of_pos hd hh,(Symmetry.rotation c).injective,?_,?_,?_⟩
  · intro z hz
    rw [Symmetry.rotation_apply hn]
    exact lift_period hh X c hc z hz
  · intro z _
    change (⇑(Symmetry.rotation c))^[orderOf c] z = z
    rw [Symmetry.iterate_rotate hn,pow_orderOf_eq_one,one_mul]
  intro z hz i hi j hj he
  dsimp only at he
  rw [Symmetry.iterate_rotate hn,Symmetry.iterate_rotate hn] at he
  exact (pow_injOn_Iio_orderOf (x:=c)) (mem_range.mp hi) (mem_range.mp hj)
    (mul_right_cancel₀ (unit_ne (hu.lifted hh _ hz)) he)

theorem spin_transport (hh : 0<h) (hc : c∈roots h) (P : Finset ℂ) :
    ((roots h).filter (fun j => shift j (shift c P)=shift c P)).card=
    ((roots h).filter (fun j => shift j P=shift c P)).card := by
  have hn := unit_ne (roots_unit hh hc)
  refine card_bij' (fun j _ => j*c) (fun j _ => j*c⁻¹) ?_ ?_
    (fun j _ => mul_inv_cancel_right₀ hn _) (fun j _ => inv_mul_cancel_right₀ hn _)
  · intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mul_mem_roots hh hj hc,by rwa [←shift_comp]⟩
  intro j hj
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨mul_mem_roots hh hj (inv_mem_roots hh hc),
    by rwa [shift_comp,inv_mul_cancel_right₀ hn]⟩

def turns (N h n : ℕ) :=
  (∑ d∈(h.gcd n).divisors, d.totient * (N/d).choose (n/d))/h

theorem count_spins (hh : 0<h) (hu : UnitSet X) (n : ℕ) :
    (((Phase.lift h X).powersetCard n).image (spin h)).card=turns (X.card*h) h n := by
  have hc : ∀ i∈roots h, ∀ A∈(Phase.lift h X).powersetCard n,
      shift i A∈(Phase.lift h X).powersetCard n := by
    intro i hi A hA
    obtain ⟨hs,hA⟩ := mem_powersetCard.mp hA
    exact mem_powersetCard.mpr ⟨image_subset_iff.mpr (fun x hx => lift_period hh _ _ hi _ (hs hx)),
      by rw [shift_size (unit_ne (roots_unit hh hi)),hA]⟩
  have hB := Turn.Neck.orbits _ _ shift (spin h) hc
    (fun _ _ _ _ => spin_eq hh) (fun X _ _ hi => spin_transport hh hi X)
  rw [card_roots hh] at hB
  have he (c : ℂ) (hc : c∈roots h) :
      (((Phase.lift h X).powersetCard n).filter (fun A => shift c A=A)).card=
        Cycles.count (X.card*h) n (orderOf c) := by
    simpa only [shift_rotate (unit_ne (roots_unit hh hc)),card_lift hh hu]
      using (spin_uniform hh hu hc).fixed_count n
  rw [sum_congr rfl he,rotation_total hh] at hB
  rw [turns,←hB,Nat.mul_div_cancel _ hh]

theorem turns_pos (hh : 0<h) (hu : UnitSet X) (hl : n≤X.card*h) :
    0<turns (X.card*h) h n := by
  rw [←count_spins hh hu n,card_pos]
  obtain ⟨P,hp,he⟩ := exists_subset_card_eq (show n≤(Phase.lift h X).card
    by rw [card_lift hh hu];exact hl)
  exact ⟨_,mem_image_of_mem _ (mem_powersetCard.mpr ⟨hp,he⟩)⟩

end Bands
end Directions
