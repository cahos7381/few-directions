module

public import Addenda.Counting.Corona28Affine
public import Directions.Occupancy.Cyclic

/-!
# Order-two characters on finite circular groups

The positivity argument works with characters defined only on a finite
subgroup. This lets them pass to smaller groups without a choice of
generator. The final application takes the half-order power.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona.Parity

open Phase Signed TwoAtom

variable {U H A B S T : Finset ℂˣ} {χ ψ : ℂˣ → ℂ} {f : ℂˣ →* ℂˣ} {u v x y : ℂˣ}

structure Tone (U : Finset ℂˣ) (χ : ℂˣ → ℂ) : Prop where
  prod : ∀ x∈U, ∀ y∈U, χ (x*y) = χ x * χ y
  sq : ∀ x∈U, χ x * χ x=1

def plus (χ : ℂˣ → ℂ) (S : Finset ℂˣ) := S.filter (fun x => χ x=1)

def Majority (χ : ℂˣ → ℂ) (S : Finset ℂˣ) := S.card < 2*(plus χ S).card

namespace Tone

variable (c : Tone U χ)
include c

theorem mono (hs : H⊆U) : Tone H χ :=
  ⟨fun _ hx _ hy => c.prod _ (hs hx) _ (hs hy), fun _ hx => c.sq _ (hs hx)⟩

theorem negative (hx : x∈U) (hn : χ x≠1) : χ x= -1 :=
  (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [pow_two,c.sq _ hx,one_pow])).resolve_left hn

theorem square (hx : x∈U) : χ (x*x)=1 :=
  (c.prod _ hx _ hx).trans (c.sq _ hx)

theorem shifted (hu : IsFiniteSubgroup U) (hx : x∈U) (hs : S⊆U) :
    Majority χ (translate (x*x) S) ↔ Majority χ S := by
  have he : plus χ (translate (x*x) S)=translate (x*x) (plus χ S) := by
    ext z
    rw [plus,mem_filter,mem_translate_iff,mem_translate_iff]
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,ht⟩
      rw [c.prod _ (hu.mul_mem hx hx) _ (hs hy),c.square hx,one_mul] at ht
      exact ⟨y,mem_filter.mpr ⟨hy,ht⟩,rfl⟩
    rintro ⟨y,hy,rfl⟩
    obtain ⟨hy,ht⟩ := mem_filter.mp hy
    exact ⟨⟨_,hy,rfl⟩,by rw [c.prod _ (hu.mul_mem hx hx) _ (hs hy),c.square hx,one_mul,ht]⟩
  rw [Majority,he,card_translate,card_translate]
  rfl

theorem balanced (hs : S⊆U) (hx : x∈U) (hn : χ x≠1)
    (hm : ∀ y∈S, x*y∈S) : S.card=2*(plus χ S).card := by
  let M := S.filter fun y => ¬χ y=1
  have hs' : translate x (plus χ S)⊆M := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_translate_iff.mp hz
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hm _ hy,by rw [c.prod _ hx _ (hs hy),he,mul_one];exact hn⟩
  have hm' : translate x M⊆plus χ S := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_translate_iff.mp hz
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hm _ hy,by
      rw [c.prod _ hx _ (hs hy),c.negative hx hn,c.negative (hs hy) he];simp⟩
  have h₁ := card_le_card hs'
  have h₂ := card_le_card hm'
  rw [card_translate] at h₁ h₂
  have h₃ : (plus χ S).card+M.card=S.card := card_filter_add_card_filter_not ..
  omega

theorem descend (hu : IsFiniteSubgroup U) (hs : H⊆U) (hf : QuotientBy H f)
    (ht : ∀ x∈H, χ x=1) :
    ∃ ψ:ℂˣ→ℂ, Tone (U.image f) ψ ∧ ∀ x∈U, ψ (f x)=χ x := by
  classical
  let ψ := fun y => if h : ∃ x∈U, f x=y then χ h.choose else 0
  have he : ∀ x∈U, ψ (f x)=χ x := by
    intro x hx
    have h : ∃ z∈U, f z=f x := ⟨x,hx,rfl⟩
    unfold ψ
    rw [dite_eq_left h]
    obtain ⟨u,hu',he'⟩ := mem_translate_iff.mp ((hf.eq_iff _ _).mp h.choose_spec.2)
    rw [←he',c.prod _ hx _ (hs hu'),ht _ hu',mul_one]
  refine ⟨ψ,⟨?_,?_⟩,he⟩
  · intro y hy z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    rw [←map_mul,he _ (hu.mul_mem hx hv),he _ hx,he _ hv,c.prod _ hx _ hv]
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  rw [he _ hx,c.sq _ hx]

end Tone

theorem plus_saturated (hu : IsFiniteSubgroup U) (hs : H⊆U) (hf : QuotientBy H f)
    (he : ∀ x∈U, ψ (f x)=χ x) (ht : S⊆U) :
    (plus χ (S*H)).card = (plus ψ (S.image f)).card*H.card := by
  have he' : plus χ (S*H)=plus χ S*H := by
    ext y
    rw [plus,mem_filter,hf.saturated,hf.saturated]
    constructor
    · rintro ⟨hy,hp⟩
      have hy' := TwoAtom.prod_sub hu ht hs (hf.saturated.mpr hy)
      obtain ⟨x,hx,hx'⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,by rw [←he _ (ht hx),hx',he _ hy',hp]⟩,hx'⟩
    intro hy
    have hy' := TwoAtom.prod_sub hu (show plus χ S⊆U from (filter_subset ..).trans ht) hs
      (hf.saturated.mpr hy)
    obtain ⟨x,hx,hx'⟩ := mem_image.mp hy
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    exact ⟨mem_image.mpr ⟨x,hx,hx'⟩,by rw [←he _ hy',←hx',he _ (ht hx),hp]⟩
  have hi : (plus χ S).image f=plus ψ (S.image f) := by
    ext y
    rw [mem_image,plus,plus,mem_filter,mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨hx,hp⟩ := mem_filter.mp hx
      exact ⟨⟨x,hx,rfl⟩,by rw [he _ (ht hx),hp]⟩
    rintro ⟨⟨x,hx,rfl⟩,hp⟩
    exact ⟨x,mem_filter.mpr ⟨hx,by rwa [←he _ (ht hx)]⟩,rfl⟩
  rw [he',hf.size,hi]

theorem lift_majority (hu : IsFiniteSubgroup U) (hs : H⊆U) (hf : QuotientBy H f)
    (he : ∀ x∈U, ψ (f x)=χ x) (ht : S⊆U)
    (hd : (S*H).card<S.card+H.card) (hm : Majority ψ (S.image f)) :
    Majority χ S := by
  have hx := Nat.mul_le_mul_right H.card (Nat.succ_le_of_lt hm)
  rw [Nat.succ_mul,←hf.size,mul_assoc,←plus_saturated hu hs hf he ht] at hx
  have hsub : plus χ (S*H) ⊆ plus χ S ∪ ((S*H) \ S) := by
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    by_cases he : x∈S
    · exact mem_union_left _ (mem_filter.mpr ⟨he,hp⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hx,he⟩)
  have hc := (card_le_card hsub).trans (card_union_le ..)
  have hh := card_sdiff_add_card_eq_card (subset_mul_left S hf.group.one_mem)
  unfold Majority
  omega

end Directions.Corona.Parity
