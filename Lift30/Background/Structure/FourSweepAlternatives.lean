module

public import Lift30.Background.Structure.FourSweepLoss

/-!
# Small losses force either full antipodal symmetry or the closest larger order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Critical

open scoped Classical Pointwise
open Wiring Turn Phase Signed Turn.Petals Turn.Shapes
variable {P Q S V R : Finset ℂ} {F L : PlaneMap}
    {A B C X Y H U W T : Finset ℂˣ} {x y z p q a b c d w v t u s : ℂˣ}
    {g α β : ℂ} {i j k l h n m N r : ℕ}


theorem Shell.budget (o : Shell A H X) (hh : 2<H.card) (hp : H.card<X.card)
    (hP : Regular P) (he : P.image F=coords A) (hi : i+1<(lines P).card) :
    H.card≤vacancies P i := by
  obtain ⟨a,ha⟩ := at_exists hP (i:=i) (by omega)
  obtain ⟨b,hb⟩ := at_exists hP hi
  have hc := o.loss hh hp (crosses hP he.symm.subset o.unit ha hb)
  have hm := defect_le hP ha he.symm.subset o.unit
  have hn := defect_le hP hb he.symm.subset o.unit
  have hs : P.card=A.card := by rw [←card_image_of_injective P F.injective,he,card_coords]
  unfold vacancies
  omega

theorem Shell.single_order (o : Shell A H X) (h₁ : 1∈A) (he : P.image F=coords A)
    (hn : 5≤P.card) (hl : X.card≤H.card) : ExactOrder P (2*P.card-2) := by
  have hc : P.card=A.card := by rw [←card_image_of_injective P F.injective,he,card_coords]
  have hh : H.card≤X.card := by
    have ht := card_le_card (o.orbit (o.contain h₁))
    rwa [card_translate] at ht
  have hm : 2*P.card-2=H.card := by have := o.gap_exact;have := card_le_card o.contain;omega
  have hf : FitsOrder P H.card := by
    refine ⟨F,?_⟩
    have hv : H⊆X := by rw [o.fill];exact subset_mul_right H h₁
    have hu : X=H := (eq_of_subset_of_card_le hv hl).symm
    rw [he,←o.group.coords_eq_roots]
    exact coords_mono (o.contain.trans hu.subset)
  rw [hm]
  refine (exact_iff hn).mpr ⟨o.positive,hf,?_⟩
  intro j hj h
  exact Nat.le_of_dvd hj (o.ambient h₁ he hn hj h).1

theorem Shell.two_or_close (o : Shell A H X) (h₁ : 1∈A) (he : P.image F=coords A)
    (hn : 5≤P.card) (hp : Regular P) (hi : i+1<(lines P).card) (hv : vacancies P i≤4) :
    (H.card=2 ∧ A=X) ∨ ExactOrder P (2*P.card-2) := by
  by_cases hh : 2<H.card
  · right
    have := o.six hh
    exact o.single_order h₁ he hn (le_of_not_gt (fun h => by have := o.budget hh h hp he hi;omega))
  have := o.gap_exact
  exact .inl ⟨by omega,eq_of_subset_of_card_le o.contain (by omega)⟩

theorem four_frame (f : Frame P F A H X) (hp : Regular P)
    (hm : (lines P).card+4=2*P.card) (hi : i+1<(lines P).card) (hv : vacancies P i≤4) :
    H.card=4 ∧ A=X := by
  obtain ⟨s,t,o⟩ := f.scene hp hi
  have := o.excess_le
  have := f.gap
  have := f.sizeP
  have := f.sizeB
  exact ⟨by omega,eq_of_subset_of_card_le f.contain (by omega)⟩

end Turn.Critical

end Directions
