module

public import Directions.Arithmetic.Arithmetic28Formula

/-!
# Attainment of every candidate lower bound on the number of directions saved

All witnesses have coordinates in the specified field, lie on an ellipse
and are in convex position. A step avoiding a finite set of roots is
enough even for the critical model with two missing diagonal products.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical Pointwise

namespace Directions.Arithmetic

open Phase Turn.Shapes Turn.Petals Turn.Critical
variable {K : IntermediateField ℚ ℝ} {P : Finset ℂ} {h k n s : ℕ}

def FieldSample (K : IntermediateField ℚ ℝ) (P : Finset ℂ) (n : ℕ) : Prop :=
  (∀ z∈P, PointOver K z) ∧ General P ∧ OnEllipse P ∧ (∀ x∈P, Vertex P x) ∧ P.card=n

theorem SampleSet.field (K : IntermediateField ℚ ℝ) (hp : SampleSet P n) : FieldSample K P n := by
  refine ⟨?_,hp.2⟩
  intro z hz
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hp.1 z hz
  unfold PointOver
  rw [ha,hb]
  exact ⟨K.intCast_mem a,K.intCast_mem b⟩

theorem ordinary_attain (hh : Admissible K h) (hn : 0<n) (ho : Offset n h s) :
    ∃ P, FieldSample K P n ∧ (lines P).card+s≤2*n := by
  have hh' : 0<h := by have := hh.1;omega
  obtain ⟨k,hk,hle,he⟩ := (offset_iff hn hh').mp ho
  obtain ⟨g,F,hg,hd,hf⟩ := hh.realize k
  have hs : n ≤ (layers g h k).card := by
    rwa [layers_size hh' (unit_ne hg) hd (by omega)]
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq hs
  obtain ⟨hell,hpt⟩ := hf S hS
  have hu : UnitSet S := fun _ hx => layers_unit hh' hg _ (hS hx)
  have hr : products S ⊆ layers g h (2*k-1) := by
    intro z hz
    obtain ⟨x,hx,y,hy,_,rfl⟩ := (mem_products hu).mp hz
    rw [←layers_mul hh' hk]
    exact mul_mem_mul (hS hx) (hS hy)
  have hm := card_le_card hr
  rw [prod_card,layers_size hh' (unit_ne hg) hd le_rfl] at hm
  exact ⟨_,⟨hpt,hell.general,hell,Hex.convex hell,
    (card_image_of_injective _ F.injective).trans hc⟩,
    by rw [card_lines_affine,card_lines];omega⟩

theorem twin_attain (hh : Admissible K h) (hn : 0<n) (ht : TwinOrder h) (ho : Offset n h 2) :
    ∃ P, FieldSample K P n ∧ (lines P).card+4≤2*n := by
  have hh' : 0<h := by have := hh.1;omega
  obtain ⟨k,hk,_,he⟩ := (offset_iff hn hh').mp ho
  obtain ⟨g,F,hg,hd,hf⟩ := hh.realize k
  obtain ⟨S,δ,f⟩ := cut_exists hh' ht.1 ht.2
  have hc := extend_size f hk hh' (unit_ne hg) hd
  obtain ⟨hell,hpt⟩ := hf _ (extend_sub f.sub hk)
  have hv : ({1,δ} : Finset ℂ)⊆layers g h (2*k-1) := by
    refine (insert_subset_iff.mpr ⟨one_mem_roots hh',singleton_subset_iff.mpr f.second⟩ :
      ({1,δ} : Finset ℂ)⊆roots h).trans (layers_roots (by omega))
  refine ⟨_,⟨hpt,hell.general,hell,Hex.convex hell,?_⟩,?_⟩
  · rw [card_image_of_injective _ F.injective]
    omega
  rw [card_lines_affine,card_lines,←prod_card,extend_labels f hk hh' hg hd,
    card_sdiff_of_subset hv,card_pair f.ne.symm,layers_size hh' (unit_ne hg) hd le_rfl]
  have hm : 2 ≤ (2*k-1)*h := by
    have : 1*h ≤ (2*k-1)*h := Nat.mul_le_mul_right _ (by omega)
    rw [one_mul] at this
    have := hh.1
    omega
  omega

theorem Possible.attain (hs : Possible K n s) (hn : 3≤n) :
    ∃ P, FieldSample K P n ∧ (lines P).card+s ≤ 2*n := by
  rcases hs with rfl|⟨rfl,k,hk⟩|⟨h,hh,⟨_,ho⟩|⟨rfl,ht,ho⟩⟩
  · obtain ⟨P,hp,hm⟩ := Hex.short (by decide : 0<1) (by decide) (by omega : 2≤n)
    rw [mul_one] at hp
    exact ⟨P,hp.field K,by omega⟩
  · obtain ⟨P,hp,hm⟩ := Hex.short (by decide : 0<2) (dvd_refl _) (by omega : 2≤k)
    rw [show k*2=n by omega] at hp
    exact ⟨P,hp.field K,by omega⟩
  · exact ordinary_attain hh (by omega) ho
  exact twin_attain hh (by omega) ht ho

theorem field_example (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] (hn : 3≤n) :
    ∃ P, FieldSample K P n ∧ (lines P).card+best K n ≤ 2*n :=
  (best_possible K n).attain hn

end Directions.Arithmetic
