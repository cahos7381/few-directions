module

public import Addenda.Configurations.Bands28Spin

/-!
# All near-full samples with prescribed directions on the unit circle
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

def samples (T : Finset ℂ) (h n : ℕ) :=
  (catalogue T).biUnion fun X => (Phase.lift h X).powersetCard n

def circular (T : Finset ℂ) (h n : ℕ) := (samples T h n).image affineClass

theorem Packed.all_phases (s : Packed S X h) : S.image (·^h)=X := by
  apply Subset.antisymm
  · exact image_subset_iff.mpr fun _ hx => (mem_lift s.pos).mp (s.inside hx)
  intro x hx
  by_contra hn
  have ht : S⊆Phase.lift h (X.erase x) := by
    intro y hy
    refine (mem_lift s.pos).mpr (mem_erase.mpr ⟨?_,(mem_lift s.pos).mp (s.inside hy)⟩)
    exact fun h => hn (mem_image.mpr ⟨y,hy,h⟩)
  have hl := card_le_card ht
  rw [card_lift s.pos (fun _ hy => s.unit _ (mem_erase.mp hy).2),card_erase_of_mem hx,
    Nat.sub_mul,one_mul] at hl
  have := s.budget
  have ht := Nat.mul_le_mul_right h (card_pos.mpr ⟨x,hx⟩ : 1≤X.card)
  change 1*h≤X.card*h at ht
  rw [one_mul] at ht
  omega

theorem Solution.dense (s : Solution X T) (hh : 0<h) (hw : T.card*h+7≤2*n)
    (hp : P∈(Phase.lift h X).powersetCard n) : Packed P X h := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hp
  have ht := congrArg (·*h) s.width
  rw [mul_assoc,Nat.add_mul,one_mul] at ht
  have hl := card_le_card hs
  rw [card_lift hh s.unit] at hl
  exact ⟨s.unit,hs,by rw [card_lift hh s.unit,hc];omega⟩

theorem samples_valid (ht : UnitSet T) (ho : Odd T.card)
    (hh : 0<h) (hw : T.card*h+7≤2*n) (hp : P∈samples T h n) :
    UnitSet P ∧ P.card=n ∧ codes P=Palette h T ∧ P*P=Phase.lift h T := by
  obtain ⟨X,hx,hp⟩ := mem_biUnion.mp hp
  have s := (in_catalogue ht ho).mp hx
  have r := s.dense hh hw hp
  refine ⟨r.norm,(mem_powersetCard.mp hp).2,by rw [←s.labels];exact r.codes_eq,?_⟩
  rw [←s.labels,←r.labels]
  apply Subset.antisymm
  · intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hz
    exact r.coset ((mem_lift hh).mp (r.inside hu)) ((mem_lift hh).mp (r.inside hv)) (mul_pow ..)
  intro z hz
  obtain ⟨u,hu,v,hv,-,rfl⟩ := (mem_products r.norm).mp hz
  exact mul_mem_mul hu hv

theorem circular_sub (ht : UnitSet T) (ho : Odd T.card)
    (hh : 0<h) (hw : T.card*h+7≤2*n) : ↑(circular T h n) ⊆ fibre T h n := by
  intro C hC
  obtain ⟨P,hp,rfl⟩ := mem_image.mp hC
  obtain ⟨hu,hc,hs,-⟩ := samples_valid ht ho hh hw hp
  exact ⟨P,hu.general,hc,hs,rfl⟩

theorem fibre_circular (ht : UnitSet T) (hr : RigidChoice T)
    (hh : 0<h) (hk : 2*k=T.card+1) (hn : large n T.card) (hw : T.card*h+7≤2*n)
    (hf : ¬(Even k ∧ Odd h ∧ Punctured T k)) :
    fibre T h n=↑(circular T h n) := by
  refine Set.Subset.antisymm ?_ (circular_sub ht ⟨k-1,by omega⟩ hh hw)
  rintro C ⟨P,hg,hP,hm,rfl⟩
  obtain ⟨F,X,s,r⟩ := inverse hg hh ht hr hm (by rwa [hP]) (by rwa [hP])
  have hx : X.card=k := by have := s.width;omega
  have hz : 0∉P.image F := by
    intro hz
    have hv := s.central hr (r.central_test hg (by omega) hz)
    rw [hx] at hv
    exact hf hv
  have hs := r.sample.inside
  rw [erase_eq_of_notMem hz] at hs
  refine mem_image.mpr ⟨P.image F,?_,affineClass_image ..⟩
  exact mem_biUnion.mpr ⟨X,(in_catalogue ht s.odd).mpr s,
    mem_powersetCard.mpr ⟨hs,by rw [card_image_of_injective _ F.injective,hP]⟩⟩

theorem spin_power (hh : 0<h) (he : spin h P=spin h Q) :
    P.image (·^h)=Q.image (·^h) := by
  obtain ⟨a,ha,rfl⟩ := (spin_eq hh).mp he
  rw [shift,image_image]
  exact image_congr fun x _ => by
    rw [Function.comp_apply,mul_pow,(mem_roots hh).mp ha,one_mul]

theorem spin_card (ht : UnitSet T) (hh : 0<h)
    (hk : 2*k=T.card+1) (hw : T.card*h+7≤2*n) :
    ((samples T h n).image (spin h)).card=(catalogue T).card*turns (k*h) h n := by
  have hv {X : Finset ℂ} (hx : X∈catalogue T) : Solution X T :=
    (in_catalogue ht (by exact ⟨k-1,by omega⟩)).mp hx
  rw [samples,biUnion_image,card_biUnion]
  · apply sum_const_nat
    intro X hx
    have h := hv hx
    have he : X.card=k := by have := h.width;omega
    rw [count_spins hh h.unit,he]
  intro X hx Y hy hne
  refine disjoint_left.mpr fun R hx' hy' => ?_
  obtain ⟨P,hp,rfl⟩ := mem_image.mp hx'
  obtain ⟨Q,hq,he⟩ := mem_image.mp hy'
  have ha := spin_power hh he
  rw [((hv hy).dense hh hw hq).all_phases,((hv hx).dense hh hw hp).all_phases] at ha
  exact hne ha.symm

end Bands
end Directions
