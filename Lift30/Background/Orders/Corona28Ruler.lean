module

public import Lift30.Background.Orders.Corona28Rows

/-!
# Equally spaced classes modulo rational angles
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn.Petals Turn.Shapes

variable {P D : Finset ℂ} {h k n m : ℕ} {l r δ : ℝ} {X : Finset ℝ}

/-- A descending real arithmetic progression. -/
def ruler (r δ : ℝ) (k : ℕ) := (range k).image (fun i : ℕ => r-i*δ)

theorem ruler_card (r : ℝ) (hd : 0<δ) (k : ℕ) :
    (ruler r δ k).card = k := by
  have hi : Function.Injective (fun i : ℕ => r-i*δ) := by
    intro i j he
    dsimp only at he
    exact Nat.cast_injective (mul_right_cancel₀ hd.ne' (show (i:ℝ)*δ=j*δ by linarith))
  rw [ruler,card_image_of_injective _ hi,card_range]

theorem ruler_add (r δ : ℝ) (k : ℕ) :
    ruler r δ k + ruler r δ k = ruler (r+r) δ (2*k-1) := by
  ext t
  simp only [mem_add,ruler,mem_image,mem_range]
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,rfl⟩
    refine ⟨i+j,by omega,?_⟩
    push_cast
    ring
  rintro ⟨z,hz,rfl⟩
  let i := min z (k-1)
  let j := z-i
  have hij : i+j=z := by unfold j i;omega
  refine ⟨_,⟨i,by unfold i;omega,rfl⟩,_,⟨j,by unfold j i;omega,rfl⟩,?_⟩
  rw [←hij]
  push_cast
  ring

theorem ruler_of_step (hd : 0<δ) (hs : ∀ x∈X, x≠r → x+δ∈X) :
    X = ruler r δ X.card := by
  have hi : X ⊆ ruler r δ X.card := by
    intro x hx
    by_contra hn
    have ha : ∀ i:ℕ, i≤X.card → x+i*δ ∈ X := by
      intro i
      induction i with
      | zero => intro _;simpa
      | succ i ih =>
        intro hi
        have he : x+i*δ ≠ r := by
          intro he
          apply hn
          exact mem_image.mpr ⟨i,mem_range.mpr hi,by linarith⟩
        have hh := hs _ (ih (by omega)) he
        push_cast
        rw [add_mul,one_mul,←add_assoc]
        exact hh
    have hg : ruler (-x) δ (X.card+1) ⊆ X.image (-·) := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨_,ha i (Nat.le_of_lt_succ (mem_range.mp hi)),by ring⟩
    have hc := (card_le_card hg).trans card_image_le
    rw [ruler_card _ hd] at hc
    omega
  exact eq_of_subset_of_card_le hi (ruler_card _ hd _).le

theorem ruler_of_rows (_hl : l∈X) (hr : r∈X)
    (hlo : ∀ x∈X, l ≤ x) (hhi : ∀ x∈X, x ≤ r)
    (hs : ∀ x∈X, ∀ y∈X, (∃ z∈X,x+y=l+z) ∨ (∃ z∈X,x+y=r+z)) :
    ∃ δ:ℝ, 0<δ ∧ X = ruler r δ X.card := by
  by_cases he : (X.erase l).Nonempty
  · let s := (X.erase l).min' he
    obtain ⟨hne,hs'⟩ := mem_erase.mp (show s∈X.erase l from min'_mem _ he)
    have hd : 0<s-l := sub_pos.mpr (lt_of_le_of_ne (hlo _ hs') hne.symm)
    refine ⟨s-l,hd,ruler_of_step hd ?_⟩
    intro x hx hn
    rcases hs x hx s hs' with ⟨z,hz,he⟩|⟨z,hz,he⟩
    · rwa [show x+(s-l)=z by linarith]
    have hz' : z=l := by
      by_contra hz'
      have ht : s≤z := min'_le _ _ (mem_erase.mpr ⟨hz',hz⟩)
      exact hn (le_antisymm (hhi _ hx) (by linarith))
    rwa [show x+(s-l)=r by linarith]
  refine ⟨1,one_pos,ruler_of_step one_pos ?_⟩
  have hy : ∀ x∈X, x=l := fun x hx => by
    by_contra hx'
    exact he ⟨x,mem_erase.mpr ⟨hx',hx⟩⟩
  exact fun x hx hn => (hn ((hy _ hx).trans (hy r hr).symm)).elim

theorem phase_ruler (hu : UnitSet P) (hm : (P*P).card < 2*P.card) :
    ∃ r δ:ℝ, 0<δ ∧ P.image phase = ruler r δ (P.image phase).card := by
  have hn : P.Nonempty := card_pos.mp (by omega)
  obtain ⟨a,ha,hl⟩ := exists_min_image P phase hn
  obtain ⟨b,hb,hr⟩ := exists_max_image P phase hn
  refine ⟨phase b,ruler_of_rows (mem_image_of_mem phase ha) (mem_image_of_mem phase hb) ?_ ?_ ?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hl y hy
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hr y hy
  intro x hx y hy
  obtain ⟨u,hu',rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  rcases two_rows hu hm ha hb hl hr hu' hv with ⟨z,hz,he⟩|⟨z,hz,he⟩
  · exact .inl ⟨_,mem_image_of_mem phase hz,he⟩
  exact .inr ⟨_,mem_image_of_mem phase hz,he⟩

/-- The number of rational-angle classes. -/
def classes (P : Finset ℂ) := (P.image phase).card

theorem phase_count (hu : UnitSet P) (hm : (P*P).card < 2*P.card) :
    classes (P*P) = 2*classes P - 1 := by
  obtain ⟨r,δ,hd,he⟩ := phase_ruler hu hm
  change ((P*P).image phase).card = _
  rw [phase_products hu,he,ruler_add,ruler_card _ hd]
  rfl

theorem code_ruler (hu : UnitSet P) (hm : (codes P).card + 5 ≤ 2*P.card) :
    ∃ r δ:ℝ, 0<δ ∧ P.image phase = ruler r δ (classes P) ∧
      (codes P).image phase = ruler (r+r) δ (2*classes P - 1) := by
  have hc := hm
  rw [(unit_frame hu (by rwa [card_lines])).1,card_image_of_injective _ neg_injective] at hc
  obtain ⟨r,δ,hd,he⟩ := phase_ruler hu (by omega)
  refine ⟨r,δ,hd,he,?_⟩
  rw [phase_codes hu hm,he,ruler_add]
  rfl

theorem code_count (hu : UnitSet P) (hm : (codes P).card + 5 ≤ 2*P.card) :
    classes (codes P) = 2*classes P - 1 := by
  obtain ⟨r,δ,hd,_,he⟩ := code_ruler hu hm
  rw [classes,he,ruler_card _ hd]

end Directions.Corona
