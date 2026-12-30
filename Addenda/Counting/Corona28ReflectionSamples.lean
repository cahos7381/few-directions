module

public import Addenda.Counting.Corona28ReflectionPairs

/-!
# Four distinct projected roots in a reflected affine class
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {P Q U V X Y C D T S A B : Finset ℂ} {h q k r n m e : ℕ} {a b c d g v z x y : ℂ}


theorem sample_quotient (ht : UnitSet T) (ho : Odd T.card) (hh : 0<h)
    (hw : T.card*h+7≤2*n) (hp : P∈samples T h n) : Solution (proj h P) T := by
  obtain ⟨X,hx,hp⟩ := mem_biUnion.mp hp
  have s := (in_catalogue ht ho).mp hx
  have he : proj h P=X := (s.dense hh hw hp).all_phases
  rwa [he]

theorem sample_of_projection (ht : UnitSet T) (hh : 0<h) (hc : P.card=n)
    (f : Solution (proj h P) T) : P∈samples T h n :=
  mem_biUnion.mpr ⟨_,(in_catalogue ht f.odd).mpr f,mem_powersetCard.mpr
    ⟨fun _ hx => (mem_lift hh).mpr (in_proj.mpr ⟨_,hx,rfl⟩),hc⟩⟩

theorem four_images (f : Solution X T) (hr : RigidChoice T)
    (hx : ¬Reflected X) (ha : ‖a‖=1) (hf : Bands.flip (a^2) T=T) :
    ({X,-X,Bands.flip a X,-Bands.flip a X} : Finset (Finset ℂ)).card=4 := by
  obtain ⟨hxy,hyx⟩ := flip_disjoint hx (unit_ne ha)
  have g := reflected_root f ha hf
  exact card_eq_four.mpr ⟨_,_,_,_,(solution_rigid hr f).not_neg.symm,hxy.symm,
    fun h => hyx (neg_eq_iff_eq_neg.mp h.symm),hyx.symm,
    fun h => hxy (neg_injective h.symm),(solution_rigid hr g).not_neg.symm,rfl⟩

theorem reflection_criterion (ht : UnitSet T) (f : Solution X T) (hr : RigidChoice T)
    (hk : 2≤X.card) (hn : ¬Punctured T X.card) (hm : Reflected T) :
    Reflected X ↔ (catalogue T).card=2 := by
  refine ⟨reflected_unique f hr hk hn,fun he => ?_⟩
  by_contra hx
  obtain ⟨d,-,hd⟩ := hm
  obtain ⟨a,ha,rfl⟩ := square_root (reflected_unit ht (card_pos.mp (by
    have := f.width;omega)) hd)
  have hg := reflected_root f ha hd
  have hs : ({X,-X,Bands.flip a X,-Bands.flip a X} : Finset (Finset ℂ))⊆catalogue T := by
    simp only [insert_subset_iff,singleton_subset_iff,in_catalogue ht f.odd]
    exact ⟨f,f.neg,hg,hg.neg⟩
  have hc := card_le_card hs
  rw [four_images f hr hx ha hd,he] at hc
  omega

theorem reflected_labels (ht : UnitSet T) (ho : Odd T.card) (hr : RigidChoice T)
    (hh : 0<h) (hw : T.card*h+7≤2*n) (hn : 5≤n) (hp : P∈samples T h n)
    (hx : ¬Reflected (proj h P)) (ha : ‖a‖=1) (hf : Bands.flip (a^2) T=T) :
    4≤(((samples T h n).filter (fun Q => affineClass Q=affineClass P)).image (proj h)).card := by
  let B := (samples T h n).filter (fun Q => affineClass Q=affineClass P)
  have hneg (Z) (hz : Z∈B.image (proj h)) : -Z∈B.image (proj h) := by
    obtain ⟨Q,hq,rfl⟩ := mem_image.mp hz
    obtain ⟨hq,he⟩ := mem_filter.mp hq
    have hhq := (samples_valid ht ho hh hw hq).2.1
    have g := (sample_quotient ht ho hh hw hq).neg
    let c := Phase.target h
    have hc : c^h= -1 := Phase.target_pow hh
    have hc₀ : c≠0 := by
      intro hz
      rw [hz,zero_pow hh.ne'] at hc
      exact neg_ne_zero.mpr one_ne_zero hc.symm
    have he' : proj h (shift c Q)= -proj h Q := by rw [proj_shift,hc,Turn.Neck.turned]
    refine mem_image.mpr ⟨shift c Q,mem_filter.mpr ⟨?_,?_⟩,he'⟩
    · exact sample_of_projection ht hh (by rw [shift_size hc₀,hhq]) (by rwa [he'])
    rw [shift_rotate hc₀,affineClass_image,he]
  have f := sample_quotient ht ho hh hw hp
  have g := reflected_root f ha hf
  have hP : proj h P∈B.image (proj h) := mem_image_of_mem _ (mem_filter.mpr ⟨hp,rfl⟩)
  have hQ : Bands.flip a (proj h P)∈B.image (proj h) := by
    obtain ⟨c,hc⟩ := root_exists hh (unit_ne ha)
    have hc₀ : c≠0 := by
      intro hz
      rw [hz,zero_pow hh.ne'] at hc
      exact unit_ne ha hc.symm
    have he : proj h (Bands.flip c P)=Bands.flip a (proj h P) := by rw [projected_flip,hc]
    obtain ⟨hu,hpn,-⟩ := samples_valid ht ho hh hw hp
    have hq : Bands.flip c P∈samples T h n := sample_of_projection ht hh
      (by rw [Bands.flip,card_image_of_injective _ (reflect_injective hc₀),hpn]) (by rwa [he])
    have hv := (samples_valid ht ho hh hw hq).1
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hq,
      ((Turn.Neck.affine_iff hu hv (by omega)).mpr ⟨c,hc₀,.inr (flip_eq c P).symm⟩).symm⟩,he⟩
  rw [←four_images f hr hx ha hf]
  apply card_le_card
  simp only [insert_subset_iff,singleton_subset_iff]
  exact ⟨hP,hneg _ hP,hQ,hneg _ hQ⟩

end Directions.Corona
