module

public import Addenda.Results.JamisonSupportCount

/-!
# Reflection symmetry of a critical root forces a long progression
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {P Q U V X Y C D T S A B : Finset ℂ} {h q k r n m e : ℕ} {a b c d g v z x y : ℂ}


/-- On a nonempty unit set any such parameter automatically has norm 1. -/
def Reflected (T : Finset ℂ) := ∃ d:ℂ, d≠0 ∧ Bands.flip d T=T

theorem reflected_unit (ht : UnitSet T) (hne : T.Nonempty)
    (hf : Bands.flip d T=T) : ‖d‖=1 := by
  obtain ⟨x,hx⟩ := hne
  have he := ht _ (hf.subset (mem_image_of_mem (d/·) hx))
  rwa [norm_div,ht _ hx,div_one] at he

theorem projected_flip (h : ℕ) (d : ℂ) (X : Finset ℂ) :
    proj h (Bands.flip d X)=Bands.flip (d^h) (proj h X) := by
  rw [proj,Bands.flip,Bands.flip,proj,image_image,image_image]
  exact image_congr fun _ _ => div_pow ..

/-- An inverse symmetry of a split would fix the small fibre,
and then the distinguished product would have extra representations. -/
theorem split_no_reflection (s : Split X T h b) (f : Solution X T)
    (hr : RigidChoice T) (hh : 2≤h) : ¬Reflected X := by
  rintro ⟨a,ha,hx⟩
  have hp : Bands.flip (a^h) (proj h X)=proj h X := by rw [←projected_flip,hx]
  have hs : ∀ y∈proj h X, a^h/y∈proj h X :=
    fun _ hy => hp.subset (mem_image_of_mem (a^h/·) hy)
  let c := a^h/b
  have hc : c∈proj h X := hs _ s.alone.1
  have he : (slice h X c).card≤(slice h X b).card := by
    apply card_le_card_of_injOn (a/·) _ (reflect_injective ha).injOn
    intro x hz
    obtain ⟨hy,hy'⟩ := in_slice.mp hz
    exact in_slice.mpr ⟨hx.subset (mem_image_of_mem (a/·) hy),by
      rw [div_pow,hy',show c=a^h / b from rfl,div_div_cancel₀ (pow_ne_zero _ ha)]⟩
  have hd : a^h/b=b :=
    (s.sparse f hr hh).single f.unit hc ((Nat.mul_le_mul_left _ he).trans s.small)
  have hv := (div_eq_iff (unit_ne (s.label f.unit))).mp hd
  have ht : proj h X⊆{b} := by
    intro y hy
    have hy' := unit_ne (s.outer.unit _ hy)
    exact mem_singleton.mpr (s.alone.2 _ hy _ (hs _ hy) ((mul_div_cancel₀ _ hy').trans hv))
  have hc' := card_le_card ht
  rw [card_singleton] at hc'
  have := s.low.many
  omega

theorem long_reflected (s : LongRun X) : Reflected X := by
  obtain ⟨a,g,ha,hg,-,he⟩ := s
  have hn := unit_ne ha
  have hm := unit_ne hg
  let d := a^2*g^(X.card-1)
  have hd : d≠0 := mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ hm)
  refine ⟨d,hd,eq_of_subset_of_card_le ?_
    (by rw [Bands.flip,card_image_of_injective _ (reflect_injective hd)])⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨y,hy,rfl⟩ := mem_shift.mp (he.subset hx)
  obtain ⟨i,hi,rfl⟩ := mem_arc.mp hy
  apply he.symm.subset
  refine mem_shift.mpr ⟨_,mem_arc.mpr ⟨X.card-1-i,by omega,rfl⟩,?_⟩
  symm
  apply (div_eq_iff (mul_ne_zero hn (pow_ne_zero _ hm))).mpr
  rw [mul_mul_mul_comm,←pow_add,show X.card-1-i+i=X.card-1 by omega,←pow_two]

theorem reflected_iff_long (f : Solution X T) (hr : RigidChoice T)
    (hk : 2≤X.card) (hn : ¬Punctured T X.card) : Reflected X ↔ LongRun X := by
  refine ⟨fun w => ?_,long_reflected⟩
  rcases Critical.canonical f hr hk hn with h|⟨h,hh,b,s,-⟩
  · exact h
  exact (split_no_reflection s f hr hh w).elim

theorem reflected_support (f : Solution X T) (w : Reflected X) : Reflected T := by
  obtain ⟨a,ha,he⟩ := w
  exact ⟨a^2,pow_ne_zero _ ha,by rw [←f.labels,←flip_pair,he]⟩

theorem reflected_unique (f : Solution X T) (hr : RigidChoice T)
    (hk : 2≤X.card) (hn : ¬Punctured T X.card) (w : Reflected X) :
    (catalogue T).card=2 :=
  ((reflected_iff_long f hr hk hn).mp w).pair f hr hk

theorem flip_disjoint (w : ¬Reflected X) (ha : a≠0) :
    Bands.flip a X≠X ∧ Bands.flip a X≠-X := by
  refine ⟨fun h => w ⟨_,ha,h⟩,fun h => w ⟨-a,neg_ne_zero.mpr ha,?_⟩⟩
  rw [flip_eq,Turn.Neck.shift_neg,←flip_eq,h,neg_neg]

theorem reflected_root (f : Solution X T) (ha : ‖a‖=1) (hf : Bands.flip (a^2) T=T) :
    Solution (Bands.flip a X) T := by
  refine ⟨?_,by rw [flip_pair,f.labels,hf],?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [norm_div,ha,f.unit _ hy,div_one]
  rw [Bands.flip,card_image_of_injective _ (reflect_injective (unit_ne ha)),f.width]

end Directions.Corona
