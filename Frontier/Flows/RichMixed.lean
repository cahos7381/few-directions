/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichExtract

/-!
# Cross differences force high energy of the target
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {A X P Q U : Finset ℂ} {K n L M C B s b t u : ℕ} {d x y : ℂ}

open Dilations

section Counts

variable {ι τ : Type*}

theorem mixed_two (S T : Finset ι) (f g : ι → τ) :
    ((S ×ˢ T).filter fun e => f e.1 = g e.2).card^2 ≤ energy S f * energy T g := by
  let V := S.image f ∪ T.image g
  have hf (x) (hx : x ∈ S) : f x ∈ V := mem_union_left _ (mem_image_of_mem _ hx)
  have hg (x) (hx : x ∈ T) : g x ∈ V := mem_union_right _ (mem_image_of_mem _ hx)
  have he : ((S ×ˢ T).filter fun e => f e.1 = g e.2).card =
      ∑ x ∈ S, freq T g (f x) := by
    unfold freq
    simp only [card_as_sum]
    rw [sum_product]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [eq_comm]
  have h : ((S ×ˢ T).filter fun e => f e.1 = g e.2).card =
      ∑ y ∈ V, freq S f y * freq T g y := by
    rw [he,←sum_fiberwise_of_maps_to hf (fun x => freq T g (f x))]
    apply sum_congr rfl
    intro y _
    rw [sum_congr rfl (fun _ hx => congrArg (freq T g) (mem_filter.mp hx).2),
      sum_const,smul_eq_mul]
    rfl
  rw [h,←freq_sq_sum hf,←freq_sq_sum hg]
  exact sum_mul_sq_le_sq_mul_sq V (freq S f) (freq T g)

end Counts


variable {E : Finset (ℂ × ℂ)} {s₀ : ℂ → ℝ}

def difference (e : ℂ × ℂ) := e.2-e.1

theorem difference_energy (X P : Finset ℂ) :
    (energy (X ×ˢ P) difference)^2 ≤ X.card^3 * additive P := by
  let S := X ×ˢ X
  let T := P ×ˢ P
  let H := (S ×ˢ T).filter fun e => diff 1 e.1 = diff 1 e.2
  have hh : H.card^2 ≤ X.card^3 * additive P :=
    (mixed_two S T (diff 1) (diff 1)).trans
      (Nat.mul_le_mul ((diff_energy one_ne_zero).trans (add_upper X)) (diff_energy one_ne_zero))
  apply le_trans _ hh
  apply Nat.pow_le_pow_left
  let send := fun t : (ℂ × ℂ) × ℂ × ℂ => ((t.1.1,t.2.1),(t.1.2,t.2.2))
  apply card_le_card_of_injOn send
  · rintro ⟨⟨x,y⟩,⟨z,w⟩⟩ ht
    obtain ⟨hx,hz,he⟩ := eq_mem.mp ht
    obtain ⟨hx,hy⟩ := mem_product.mp hx
    obtain ⟨hz,hw⟩ := mem_product.mp hz
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hx,hz⟩,
      mem_product.mpr ⟨hy,hw⟩⟩,?_⟩
    simp only [send,diff,one_smul]
    change y-x=w-z at he
    linear_combination (norm := abel) -he
  intro x _ y _ he
  simp only [send,Prod.mk.injEq] at he
  exact Prod.ext (Prod.ext he.1.1 he.2.1) (Prod.ext he.1.2 he.2.2)

theorem mass_two (hv : Valid s₀ X)
    (hm : ∀ x ∈ X, P.card ≤ K*(domain P U (fromView s₀ x)).card) :
    P.card*X.card ≤ K*((X ×ˢ P).filter fun e => view s₀ e ∈ U).card := by
  rw [mul_comm P.card,←smul_eq_mul,←sum_const,Dilations.card_as_sum,sum_product,mul_sum]
  apply sum_le_sum
  intro x hx
  rw [←card_as_sum]
  apply (hm x hx).trans
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fromView s₀ x).act _ (fromView s₀ x).injective.injOn
  exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).2,by
    rw [read_back hv hx];exact (mem_filter.mp h).1⟩

theorem dictionary (hv : Valid s₀ X) (P U : Finset ℂ) :
    (((X ×ˢ P).filter fun e => view s₀ e ∈ U).image difference).card ≤
      (X.image s₀).card * U.card := by
  let f := fun q : ℝ × ℂ => q.1 • q.2
  have hs : ((X ×ˢ P).filter fun e => view s₀ e ∈ U).image difference ⊆
      ((X.image s₀) ×ˢ U).image f := by
    apply image_subset_iff.mpr
    intro e he
    obtain ⟨he,h⟩ := mem_filter.mp he
    have hx := (mem_product.mp he).1
    refine mem_image.mpr ⟨(s₀ e.1,view s₀ e),mem_product.mpr ⟨mem_image_of_mem _ hx,h⟩,?_⟩
    exact smul_inv_smul₀ (hv _ hx) _
  exact ((card_le_card hs).trans card_image_le).trans_eq (card_product ..)

theorem energy_two (hn : 0 < P.card) (hv : Valid s₀ X)
    (hc : P.card ≤ C*X.card) (hx : X.card ≤ M*P.card) (ht : (X.image s₀).card ≤ C)
    (hm : ∀ x ∈ X, P.card ≤ K*(domain P U (fromView s₀ x)).card)
    (hu : U.card ≤ L*P.card) :
    P.card^3 ≤ ((C*K)^4*(C*L)^2*M^3)*additive P := by
  let T := (X ×ˢ P).filter fun e => view s₀ e ∈ U
  have h₁ : P.card^2 ≤ C*K*T.card := by
    unfold T
    linarith only [Nat.mul_le_mul_left P.card hc,Nat.mul_le_mul_left C (mass_two hv hm)]
  have h₂ := (dictionary hv P U).trans (Nat.mul_le_mul ht hu)
  have h₃ : (energy T difference)^2 ≤ (M*P.card)^3 * additive P :=
    ((Nat.pow_le_pow_left (energy_sub (filter_subset ..) _) 2).trans
      (difference_energy X P)).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx _))
  have h₄ := (image_bound T difference).trans (Nat.mul_le_mul_right _ h₂)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < P.card^5 by positivity)
  have h₅ := Nat.pow_le_pow_left h₄ 2
  rw [mul_pow] at h₅
  have h₆ := h₅.trans (Nat.mul_le_mul_left _ h₃)
  linarith only [Nat.pow_le_pow_left h₁ 4,Nat.mul_le_mul_left ((C*K)^4) h₆]

end Directions.BandGap.Lift.Rich
