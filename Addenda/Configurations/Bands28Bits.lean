module

public import Addenda.Configurations.Bands28Far

/-!
# Two missing products propagate each undecided bit to three places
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

variable {W H U V : Finset ℂ} {B : Finset (Finset ℂ)}

/-- Unselected positions that are not reflections of selected positions. -/
def defect (W X : Finset ℂ) (a : ℂ) := W \ (X ∪ X.image (a/·))

theorem defect_size (hu : UnitSet W) (hs : X⊆W) (ha : a≠0)
    (hw : ∀ x∈W, a/x∈W) (hm : a∉X*X) :
    (defect W X a).card=W.card-2*X.card := by
  have hn : Disjoint X (X.image (a/·)) := by
    refine disjoint_left.mpr fun u h₁ h₂ => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h₂
    exact hm (mem_mul.mpr ⟨_,h₁,_,hx,div_mul_cancel₀ _ (unit_ne (hu _ (hs hx)))⟩)
  have ht := union_subset hs (show X.image (a/·)⊆W from
    image_subset_iff.mpr fun x hx => hw x (hs hx))
  rw [defect,card_sdiff_of_subset ht,card_union_of_disjoint hn,
    card_image_of_injective _ (reflect_injective ha),two_mul]

theorem defect_bit (ha : a≠0) (hx : x∈W) :
    x∈defect W X a ↔ x∉X ∧ a/x∉X := by
  rw [defect,mem_sdiff,and_iff_right hx,mem_union,not_or]
  refine and_congr_right fun _ => not_congr ?_
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    rwa [div_div_cancel₀ ha]
  exact fun h => mem_image.mpr ⟨_,h,div_div_cancel₀ ha⟩

/-- Equal defect records propagate the equality of any bit to both
reflected positions. -/
structure Record (W U V : Finset ℂ) (a b : ℂ) (X : Finset ℂ) : Prop where
  sub : X⊆W
  fst : a∉X*X
  snd : b∉X*X
  left : defect W X a=U
  right : defect W X b=V

theorem varies (hx : x∈X) (hy : x∉Y) (hw : x∈W)
    (ha : a≠0) (hn : x≠0) (hm : a∉X*X) (he : defect W X a=defect W Y a) :
    a/x∈Y ∧ a/x∉X := by
  refine ⟨?_,fun h => hm (mem_mul.mpr ⟨_,h,_,hx,div_mul_cancel₀ _ hn⟩)⟩
  by_contra h
  have ht := (defect_bit (X:=Y) ha hw).mpr ⟨hy,h⟩
  rw [←he,defect_bit ha hw] at ht
  exact ht.1 hx

theorem common_bit (hw : x∈W) (ha : a≠0) (hn : x≠0)
    (hm : a∉X*X) (hm' : a∉Y*Y) (he : defect W X a=defect W Y a)
    (h : x∈X ↔ x∈Y) : a/x∈X ↔ a/x∈Y := by
  by_cases hx : x∈X
  · exact iff_of_false (fun ht => hm (mem_mul.mpr ⟨_,ht,_,hx,div_mul_cancel₀ _ hn⟩))
      (fun ht => hm' (mem_mul.mpr ⟨_,ht,_,h.mp hx,div_mul_cancel₀ _ hn⟩))
  have ht : x∈defect W X a ↔ x∈defect W Y a := by rw [he]
  rw [defect_bit ha hw,defect_bit ha hw,←h,and_iff_right hx,and_iff_right hx,
    not_iff_not] at ht
  exact ht

/-- Entries outside H have already been fixed. -/
def FixedOutside (B : Finset (Finset ℂ)) (H : Finset ℂ) : Prop :=
  ∀ X∈B, ∀ Y∈B, ∀ z, z∉H → (z∈X ↔ z∈Y)

theorem record_count (hu : UnitSet W) (ha : a≠0) (hb : b≠0) (hne : a≠b)
    (hs : ∀ X∈B, Record W U V a b X) (hf : FixedOutside B H) :
    B.card≤2^(H.card/3) := by
  induction H using Finset.strongInductionOn generalizing B with
  | _ H ih =>
    by_cases ht : ∃ X∈B, ∃ Y∈B, ∃ z∈X, z∉Y
    · obtain ⟨X,hx,Y,hy,z,hz,hn⟩ := ht
      have fx := hs X hx
      have fy := hs Y hy
      have hw := fx.sub hz
      have hz' := unit_ne (hu z hw)
      have hu' := varies hz hn hw ha hz' fx.fst (fx.left.trans fy.left.symm)
      have hv' := varies hz hn hw hb hz' fx.snd (fx.right.trans fy.right.symm)
      have hzH : z∈H := by by_contra h;exact hn ((hf _ hx _ hy z h).mp hz)
      have haH : a/z∈H := by by_contra h;exact hu'.2 ((hf _ hy _ hx _ h).mp hu'.1)
      have hbH : b/z∈H := by by_contra h;exact hv'.2 ((hf _ hy _ hx _ h).mp hv'.1)
      let L : Finset ℂ := {z,a/z,b/z}
      have hl : L⊆H := by
        intro p hp
        simp only [L,mem_insert,mem_singleton] at hp
        rcases hp with rfl|rfl|rfl <;> assumption
      have hl' : L.card=3 := card_eq_three.mpr
        ⟨z,a/z,b/z,fun he => hu'.2 (by rw [←he];exact hz),fun he => hv'.2 (by rw [←he];exact hz),
          fun he => hne (by simpa [div_mul_cancel₀ _ hz'] using congrArg (·*z) he),rfl⟩
      have he : (H \ L).card+3=H.card := by rw [←hl',card_sdiff_add_card_eq_card hl]
      have low {C : Finset (Finset ℂ)} (hc : C⊆B)
          (hc' : ∀ A∈C, ∀ D∈C, (z∈A ↔ z∈D)) : C.card≤2^((H \ L).card/3) := by
        refine ih (H \ L) ((ssubset_iff_of_subset sdiff_subset).mpr ?_) (fun A h => hs A (hc h)) ?_
        · exact ⟨z,hzH,fun h => (mem_sdiff.mp h).2 (by simp [L])⟩
        intro A hA D hD p hp
        by_cases hp' : p∈H
        · have hl : p∈L := by by_contra h;exact hp (mem_sdiff.mpr ⟨hp',h⟩)
          have f := hs _ (hc hA)
          have g := hs _ (hc hD)
          have e := hc' A hA D hD
          simp only [L,mem_insert,mem_singleton] at hl
          rcases hl with rfl|rfl|rfl
          · exact e
          · exact common_bit hw ha hz' f.fst g.fst (f.left.trans g.left.symm) e
          exact common_bit hw hb hz' f.snd g.snd (f.right.trans g.right.symm) e
        exact hf A (hc hA) D (hc hD) p hp'
      have h₁ := low (filter_subset (fun A => z∈A) B)
        (fun _ h _ h' => iff_of_true (mem_filter.mp h).2 (mem_filter.mp h').2)
      have h₂ := low (filter_subset (fun A => z∉A) B)
        (fun _ h _ h' => iff_of_false (mem_filter.mp h).2 (mem_filter.mp h').2)
      have hh := Nat.add_le_add h₁ h₂
      rwa [card_filter_add_card_filter_not,←mul_two,←pow_succ,
        show (H \ L).card/3+1=H.card/3 by omega] at hh
    have hsub : ∀ X∈B, ∀ Y∈B, X⊆Y := by
      intro X hx Y hy z hz
      by_contra hn
      exact ht ⟨X,hx,Y,hy,z,hz,hn⟩
    exact (card_le_one.mpr fun X hx Y hy => Subset.antisymm (hsub X hx Y hy)
      (hsub Y hy X hx)).trans (Nat.one_le_pow _ _ (by decide))

end Bands
end Directions
