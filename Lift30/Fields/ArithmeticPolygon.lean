/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticOrbitField

/-!
# Finite cyclic tests for an ordinary rim and a rim with centre
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase



namespace Compression

open Real (pi)
variable {ψ : ℂ → ℝ}

variable {C : ℕ}

def Polygon (K : IntermediateField ℚ ℝ) (C : ℕ) (P : Finset ℂ) (s : ℕ) : Prop :=
  ∃ t A, 0<t ∧ t≤C*A.card ∧ Admissible K t ∧ A⊆Directions.roots t ∧
    ((P=A ∧ (products A).card+s=2*A.card) ∨
      (P=insert 0 A ∧ AntipodeFree A ∧ (halo A).card+s=2*(A.card+1)))

theorem anti_general (hu : UnitSet A) (ha : AntipodeFree A) : General (insert 0 A) := by
  apply Filling.general_fan hu
  intro x hx y hy he
  rw [fan,fan,sub_zero,sub_zero,code_unit (hu _ hx),code_unit (hu _ hy)] at he
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right fun e => ha _ hy (e ▸ hx)

theorem admissible_over (ha : Admissible K t) (hs : P⊆insert 0 (Directions.roots t)) :
    Over K P := by
  obtain ⟨F,hF⟩ := ha.chart
  have he : ∀ x∈P.image F, PointOver K x := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hF _ (hs hy)
  have hv := over_image (of_coordinates he) F.symm
  rwa [image_affine_symm] at hv

theorem Polygon.result (o : Polygon K C P s) :
    General P ∧ Over K P ∧ (codes P).card+s=2*P.card := by
  obtain ⟨t,A,ht,_,ha,hs,h⟩ := o
  have hu : UnitSet A := fun _ hx => roots_unit ht (hs hx)
  rcases h with ⟨rfl,he⟩|⟨rfl,hf,he⟩
  · exact ⟨hu.general,admissible_over ha (hs.trans (subset_insert ..)),by rwa [prod_card] at he⟩
  have hz : 0∉A := fun hx => unit_ne (hu _ hx) rfl
  exact ⟨anti_general hu hf,admissible_over ha (insert_subset_insert _ hs),
    by rw [←halo_count hu,card_insert_of_notMem hz];exact he⟩

theorem Small.ordinary (hc : Small P C) (hu : UnitSet P) (hp : Over K P) (hn : 5≤P.card)
    (hm : (codes P).card+s=2*P.card) : ∃ F : PlaneMap, Polygon K C (P.image F) s := by
  obtain ⟨t,ht,hc,ha,F,_,hs⟩ := hc.normalize hu hp hn
  have hi := card_image_of_injective P F.injective
  exact ⟨F,t,P.image F,ht,by rwa [hi],ha,hs,.inl ⟨rfl,by rwa [prod_card,card_codes_affine,hi]⟩⟩

theorem Sufficient.central (hC : Sufficient C) (hu : UnitSet A) (hg : General (insert 0 A))
    (hp : Over K (insert 0 A)) (hn : 42≤A.card) (hm : (codes (insert 0 A)).card+s=2*(A.card+1)) :
    ∃ F : PlaneMap, Polygon K C ((insert 0 A).image F) s := by
  have hc := hC.rim hu (hg.antipodeFree hu) (by omega)
  obtain ⟨t,ht,hc,ha,F,h₀,hs⟩ := hc.normalize hu (hp.mono (subset_insert ..)) (by omega)
  have hi := card_image_of_injective A F.injective
  have hu' : UnitSet (A.image F) := fun _ hx => roots_unit ht (hs hx)
  have he : (insert 0 A).image F=insert 0 (A.image F) := by rw [image_insert,h₀]
  have hg' : General (insert 0 (A.image F)) := by rw [←he];exact hg.image_affine F
  exact ⟨F,t,A.image F,ht,by rwa [hi],ha,hs,.inr ⟨he,hg'.antipodeFree hu',
    by rwa [halo_count hu',←he,card_codes_affine,hi]⟩⟩

end Compression

end Directions.BandGap.Lift.Drop.Gram.Window
