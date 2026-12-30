/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.ThirdTest
/-!
# Endpoint costs in the presence of a centre
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
local notation "φ" => Corona.phase


def radial (P : Finset ℂ) := P.image (fun x => -(x^2))
def halo (P : Finset ℂ) := products P ∪ radial P

theorem halo_count (hu : UnitSet P) : (halo P).card=(codes (insert 0 P)).card := by
  rw [←prod_card,products,codes_centre hu]
  simp only [halo,products,radial,image_union,image_image,Function.comp_def]

theorem radial_card (ha : AntipodeFree P) : (radial P).card=P.card := by
  rw [radial,show (fun x : ℂ => -(x^2))=Neg.neg ∘ (·^2) from rfl,
    ←image_image,card_image_of_injective _ neg_injective]
  exact ha.squares_card (Subset.refl P)

theorem halo_lb (ha : AntipodeFree P) : P.card≤(halo P).card :=
  (radial_card ha).symm.trans_le (card_le_card (subset_union_right (s₁:=products P)))

theorem anti_small (t : Thin P h) (ha : AntipodeFree P) (hs : A⊆P) (hn : A.Nonempty)
    (he : ∀ x∈A,φ x=α) : A.card≤3 := by
  obtain ⟨x,hx⟩ := hn
  have hv : A⊆cell P (φ x) := fun y hy => mem_cell.mpr ⟨hs hy,(he _ hy).trans (he _ hx).symm⟩
  have ht : AntipodeFree A := fun _ hx hy => ha _ (hs hx) (hs hy)
  have hw := unit_ne (t.unit _ (hs hx))
  have hi := ht.card_le (hv.trans (t.at_point (hs hx))) (by
    intro y hy
    rwa [mem_layer t.pos hw,t.parity.neg_pow,←mem_layer t.pos hw])
  rw [card_layer t.pos hw] at hi
  have := t.small
  omega

theorem disjoint_factors (hu : UnitSet P) (ha : AntipodeFree P)
    (hx : x∈P) (hy : y∈P) (hz : z∈P) (he : y*z=-(x^2)) : y≠x ∧ z≠x := by
  have h₁ := unit_ne (hu _ hx)
  rw [pow_two] at he
  constructor
  · rintro rfl
    rw [←mul_neg] at he
    exact ha _ hx (mul_left_cancel₀ h₁ he ▸ hz)
  rintro rfl
  rw [←neg_mul] at he
  exact ha _ hx (mul_right_cancel₀ h₁ he ▸ hy)

theorem halo_two (hu : UnitSet P) (ha : AntipodeFree P) (hn : P.card=2) :
    (halo P).card=3 := by
  have hin : Disjoint (products P) (radial P) := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    obtain ⟨y,hy,z,hz,hne,he⟩ := (mem_products hu).mp hp
    have ht := disjoint_factors hu ha hx hy hz he
    exact (show 2<P.card from two_lt_card.mpr ⟨_,hy,_,hz,_,hx,hne,ht.1,ht.2⟩).ne hn.symm
  rw [halo,card_union_of_disjoint hin,radial_card ha,small_two hu hn,hn]

theorem forced_pair (hu : UnitSet P) (ha : AntipodeFree P)
    (hx : x∈P) (hy : y∈P) (hz : z∈P) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hn : P.card=3) (hh : -(x^2)∈products P) : y*z=-(x^2) := by
  have he : ({x,y,z} : Finset ℂ)=P := eq_of_subset_of_card_le
    (by simp only [insert_subset_iff,singleton_subset_iff];exact ⟨hx,hy,hz⟩)
    (by rw [hn,card_eq_three.mpr ⟨_,_,_,hxy,hxz,hyz,rfl⟩])
  obtain ⟨a,hA,b,hB,hne,ht⟩ := (mem_products hu).mp hh
  obtain ⟨ha,hb⟩ := disjoint_factors hu ha hx hA hB ht
  rw [←he] at hA hB
  simp only [mem_insert,mem_singleton,ha,hb,false_or] at hA hB
  rcases hA with rfl|rfl <;> rcases hB with rfl|rfl <;>
    first | contradiction | exact ht | rwa [mul_comm]

theorem halo_three (hu : UnitSet P) (ha : AntipodeFree P) (hn : P.card=3) :
    4≤(halo P).card := by
  by_contra! h
  have ht : products P=halo P := eq_of_subset_of_card_le subset_union_left
    (by rw [triangle hu hn];omega)
  have hh : ∀ x∈P, -(x^2)∈products P := fun x hx => by
    rw [ht]
    exact mem_union_right _ (mem_image_of_mem _ hx)
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp (show 2<P.card by omega)
  have h₁ := forced_pair hu ha hx hy hz hxy hxz hyz hn (hh _ hx)
  have h₂ := forced_pair hu ha hy hx hz hxy.symm hyz hxz hn (hh _ hy)
  have h₃ := forced_pair hu ha hz hx hy hxz.symm hyz.symm hxy hn (hh _ hz)
  have hc : (x*y*z)^2= -((x*y*z)^2) := by
    calc
      _ = y*z*(x*z)*(x*y) := by ring
      _ = _ := by conv_lhs => rw [h₁,h₂,h₃]
                  ring
  exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (unit_ne (hu _ hx))
    (unit_ne (hu _ hy))) (unit_ne (hu _ hz))) (neg_eq_self.mp hc.symm)

theorem halo_equal (hu : UnitSet A) (hv : UnitSet B) (ha : AntipodeFree A)
    (hn : A.card=3) (hm : B.card=3) (hc : (A*B).card=3) :
    (halo A).card=6 := by
  have hh : ∀ x∈A, ∀ y∈A, x^3=y^3 := by
    intro x hx y hy
    have h₁ := unit_ne (hu _ hx)
    have h₂ := unit_ne (hu _ hy)
    have he := power_fix hv (div_ne_zero h₁ h₂)
      (fun _ hz => fixed_mul hu (hc.trans hm.symm) hx hy hz)
    rwa [hm,div_pow,div_eq_one_iff_eq (pow_ne_zero _ h₂)] at he
  have he : Disjoint (products A) (radial A) := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    obtain ⟨y,hy,z,hz,_,he⟩ := (mem_products hu).mp hp
    have ht := congrArg (fun z : ℂ => z^3) he
    rw [mul_pow,hh _ hy _ hx,hh _ hz _ hx,(by decide : Odd 3).neg_pow,←pow_mul,
      show 2*3=3*2 by decide,pow_mul,pow_two] at ht
    exact mul_ne_zero (pow_ne_zero 3 (unit_ne (hu _ hx))) (pow_ne_zero 3 (unit_ne (hu _ hx)))
      (neg_eq_self.mp ht.symm)
  rw [halo,card_union_of_disjoint he,triangle hu hn,radial_card ha,hn]

end Directions.BandGap.Lift.Drop.Gram.Three
