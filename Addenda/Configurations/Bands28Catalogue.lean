module

public import Addenda.Configurations.Bands28Inverse

/-!
# A finite necessary and sufficient test for realization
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

/-- The centre costs no new direction for precisely these phase sets. -/
def CentralTest (X : Finset ℂ) (h : ℕ) : Prop :=
  Odd h ∧ AntipodeFree X ∧ Covered X

/-- There are at most twice as many candidates as prescribed phase labels. -/
def catalogue (T : Finset ℂ) : Finset (Finset ℂ) :=
  ((Phase.lift 2 T).powersetCard ((T.card+1)/2)).filter fun X => X*X=T

theorem in_catalogue (ht : UnitSet T) (ho : Odd T.card) :
    X∈catalogue T ↔ Solution X T := by
  rw [catalogue,mem_filter,mem_powersetCard]
  obtain ⟨j,hj⟩ := ho
  constructor
  · rintro ⟨⟨hs,he⟩,ht'⟩
    exact ⟨fun z hz => ht.lifted (by decide : 0<2) _ (hs hz),ht',by omega⟩
  intro s
  have := s.width
  refine ⟨⟨?_,by omega⟩,s.labels⟩
  intro x hx
  rw [mem_lift (by decide : 0<2),←s.labels,pow_two]
  exact mul_mem_mul hx hx

theorem catalogue_bound (ht : UnitSet T) :
    (catalogue T).card ≤ Nat.choose (2*T.card) ((T.card+1)/2) := by
  unfold catalogue
  apply (card_filter_le ..).trans
  rw [card_powersetCard,card_lift (by decide : 0<2) ht,mul_comm]

theorem Solution.odd (s : Solution X T) : Odd T.card := by
  have := s.width
  exact ⟨X.card-1,by omega⟩

theorem Reading.central_test (s : Reading P h X.card F X)
    (hg : General P) (hx : 0<X.card) (hz : 0∈P.image F) : CentralTest X h := by
  exact ⟨s.odd hg hx hz,s.sample.free (General.antipodeFree
    (by rw [insert_erase hz];exact hg.image_affine F) s.sample.norm),s.rays hg hx hz⟩

theorem Solution.realize (s : Solution X T) (hh : 0<h) (hw : T.card*h+7≤2*n)
    (hl : n≤X.card*h ∨ n=X.card*h+1 ∧ CentralTest X h) :
    ∃ P : Finset ℂ, General P ∧ P.card=n ∧ codes P=Palette h T := by
  have hb := congrArg (·*h) s.width
  rw [mul_assoc,Nat.add_mul,one_mul] at hb
  rcases hl with hl|⟨hn,ho,hf,hc⟩
  · obtain ⟨P,hp,he⟩ := exists_subset_card_eq (show n≤(Phase.lift h X).card by
      rw [card_lift hh s.unit];exact hl)
    have sp : Packed P X h :=
      ⟨s.unit,hp,by rw [card_lift hh s.unit,he];omega⟩
    exact ⟨P,sp.norm.general,he,by rw [←s.labels];exact sp.codes_eq⟩
  refine ⟨_,general_figure ho s.unit hf,by rw [card_figure hh s.unit,hn],?_⟩
  rw [codes_figure (by omega) ho s.unit hc,s.labels]
  rfl

/-- Decision on the fixed phase set, independent of the number of points in
each layer. The hypotheses hold in particular for fixed T and large h
whenever T.card * h + 7 ≤ 2 * n. -/
theorem realization (hh : 0<h) (ht : UnitSet T) (hr : RigidChoice T)
    (hn : large n T.card) (hw : T.card*h+7≤2*n) :
    (∃ P : Finset ℂ, General P ∧ P.card=n ∧ codes P=Palette h T) ↔
      Odd T.card ∧ ∃ X∈catalogue T,
        n≤X.card*h ∨ n=X.card*h+1 ∧ CentralTest X h := by
  constructor
  · rintro ⟨P,hg,rfl,he⟩
    obtain ⟨F,X,u,s⟩ := inverse hg hh ht hr he hn hw
    refine ⟨u.odd,X,(in_catalogue ht u.odd).mpr u,?_⟩
    by_cases hl : P.card≤X.card*h
    · exact .inl hl
    have := u.width
    exact .inr ⟨le_antisymm s.card (by omega),s.central_test hg
      (by omega) (s.extra (by omega)).1⟩
  rintro ⟨ho,X,hx,hl⟩
  exact ((in_catalogue ht ho).mp hx).realize hh hw hl

theorem Packed.insert_centre (s : Packed S X h) (hc : CentralTest X h) :
    General (insert 0 S) ∧ codes (insert 0 S)=codes S := by
  obtain ⟨ho,hf,hw⟩ := hc
  refine ⟨(general_figure ho s.unit hf).mono (insert_subset_insert 0 s.inside),?_⟩
  rw [codes_centre s.norm,union_eq_left,s.codes_eq]
  refine image_subset_iff.mpr fun x hx => ?_
  change x^2 ∈ Palette h _
  rw [mem_palette s.pos,ho.neg_pow,←pow_mul,mul_comm 2,pow_mul]
  exact hw _ ((mem_lift s.pos).mp (s.inside hx))

end Bands
end Directions
