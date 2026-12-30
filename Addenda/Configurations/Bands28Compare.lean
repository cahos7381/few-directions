module

public import Addenda.Configurations.Bands28Samples

/-!
# Comparing rotation orbits and actual affine classes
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

variable {B : Finset (Finset ℂ)}

theorem image_per_label {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {A : Finset α} {f : α → β} {g : α → γ} {l : ℕ}
    (hs : ∀ a∈A, ((A.filter fun x => g x=g a).image f).card≤l) :
    (A.image f).card≤(A.image g).card*l := by
  let b := fun c => (A.filter fun x => g x=c).image f
  have hi : A.image f⊆(A.image g).biUnion b := by
    intro _ hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem g hx,
      mem_image_of_mem _ (mem_filter.mpr ⟨hx,rfl⟩ : x∈A.filter (fun z => g z=g x))⟩
  refine (card_le_card hi).trans (card_biUnion_le.trans ?_)
  rw [←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro c hc
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  exact hs x hx

theorem spin_upper (hh : 0<h) :
    (B.image affineClass).card≤(B.image (spin h)).card := by
  have he : (B.image affineClass).card≤(B.image (spin h)).card*1 := by
    apply image_per_label
    intro P _
    have ht : ((B.filter fun Q => spin h Q=spin h P).image affineClass)⊆{affineClass P} := by
      intro C hc
      obtain ⟨S,hs,rfl⟩ := mem_image.mp hc
      obtain ⟨z,hz,h⟩ := (spin_eq hh).mp (mem_filter.mp hs).2
      rw [mem_singleton,←h,shift_rotate (unit_ne (roots_unit hh hz)),affineClass_image]
    exact (card_le_card ht).trans (card_singleton ..).le
  rwa [mul_one] at he

theorem twin (hh : 0<h) (ht : Exact T h) (ha : a≠0)
    (he : X*X=T) (hf : shift a X * shift a X=T) :
    spin h (shift a X)∈({spin h X,spin h (shift (Phase.target h) X)} : Finset _) := by
  rw [shift_product,he] at hf
  have hw : a^2∈roots h := (ht _).mp (fun z hz => hf.subset (mem_shift.mpr ⟨z,hz,rfl⟩))
  have hv : (a^h)^2 = (1:ℂ)^2 := by
    rw [←pow_mul,mul_comm h,pow_mul,(mem_roots hh).mp hw,one_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with h|ha'
  · exact mem_insert.mpr (.inl (spin_turn hh ((mem_roots hh).mpr h) _))
  refine mem_insert.mpr (.inr (mem_singleton.mpr ?_))
  have hp : Phase.target h / a ∈ roots h := by
    rw [mem_roots hh,div_pow,Phase.target_pow hh,ha'];norm_num
  exact (spin_eq hh).mpr ⟨_,hp,by rw [shift_comp,div_mul_cancel₀ _ ha]⟩

def rotations (B : Finset (Finset ℂ)) (P : Finset ℂ) :=
  B.filter fun Q => ∃ a, a≠0 ∧ shift a P=Q

theorem twin_bound (hh : 0<h) (ht : Exact T h) (hs : ∀ X∈B, X*X=T) (P : Finset ℂ) :
    ((rotations B P).image (spin h)).card≤2 := by
  rcases (rotations B P).eq_empty_or_nonempty with h|⟨Q,hq⟩
  · simp [h]
  obtain ⟨hq,a,ha,he⟩ := mem_filter.mp hq
  have hi : (rotations B P).image (spin h) ⊆ {spin h Q,spin h (shift (Phase.target h) Q)} := by
    intro R hR
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hR
    obtain ⟨hS,b,hb,hf⟩ := mem_filter.mp hS
    have hx : shift (b/a) Q=S := by rw [←he,shift_comp,div_mul_cancel₀ _ ha,hf]
    exact hx ▸ twin hh ht (div_ne_zero hb ha) (hs Q hq) (by rw [hx];exact hs S hS)
  exact (card_le_card hi).trans card_le_two

theorem spin_lower (hh : 0<h) (ht : Exact T h) (hs : ∀ X∈B, X*X=T)
    (hu : ∀ X∈B, UnitSet X) (hn : ∀ X∈B, 5≤X.card) :
    (B.image (spin h)).card≤(B.image affineClass).card*4 := by
  apply image_per_label
  intro P hp
  have hsub : (B.filter fun X => affineClass X=affineClass P)⊆
      rotations B P ∪ rotations B P⁻¹ := by
    intro X hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨z,hz,h|h⟩ := (Turn.Neck.affine_iff (hu _ hp) (hu _ hx) (hn _ hp)).mp he.symm
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,z,hz,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,z,hz,h⟩)
  have hl := card_le_card (image_mono (spin h) hsub)
  rw [image_union] at hl
  exact hl.trans ((card_union_le _ _).trans
    (Nat.add_le_add (twin_bound hh ht hs P) (twin_bound hh ht hs P⁻¹)))

theorem sandwich (ht : UnitSet T) (hr : RigidChoice T) (hh : 0<h)
    (hk : 2*k=T.card+1) (hw : T.card*h+7≤2*n) (hn : 5≤n) :
    (circular T h n).card ≤ (catalogue T).card*turns (k*h) h n ∧
    (catalogue T).card*turns (k*h) h n ≤ (circular T h n).card*4 := by
  rw [←spin_card ht hh hk hw]
  have he (P) (hp : P∈samples T h n) := samples_valid ht (by exact ⟨k-1,by omega⟩) hh hw hp
  have hv : Exact (Phase.lift h T) h :=
    (lift_period hh T).exact hh (by rw [projection hh ht];exact hr)
  exact ⟨spin_upper hh,spin_lower hh hv (fun _ hp => (he _ hp).2.2.2)
    (fun _ hp => (he _ hp).1) (fun _ hp => by rw [(he _ hp).2.1];exact hn)⟩

end Bands
end Directions
