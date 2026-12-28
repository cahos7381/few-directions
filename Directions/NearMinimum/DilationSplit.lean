module

public import Directions.NearMinimum.DilationCount

/-!
# Grouping coincidences according to any labelling
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Dilations

open Corners Grid Views
open scoped Classical

variable {P S O X Y A B U V : Finset ℂ} {s : ℂ → ℝ} {p q x y u v z w a b : ℂ}
    {n r k c m L N K M T H W R : ℕ} {f : ℝ × ℂ} {i j l : ℂ × ℂ} {t α β : ℝ}

section Counts

variable {ι τ κ : Type*} {D : Finset ι} {C : Finset τ} {G : Finset κ}
    {g : ι → τ} {h : ι → κ}

theorem energy_sub {E : Finset ι} (hs : E ⊆ D) (g : ι → τ) :
    energy E g ≤ energy D g := by
  apply card_le_card
  rintro ⟨x,y⟩ he
  rw [eq_mem] at he ⊢
  exact ⟨hs he.1,hs he.2.1,he.2.2⟩

theorem partition (hh : ∀ i ∈ D, h i ∈ G) (g : ι → τ) :
    energy D g ≤ G.card * energy D (fun x => (g x,h x)) := by
  let C := D.image g
  have hf : ∀ x ∈ D, g x ∈ C := fun _ hx => mem_image_of_mem _ hx
  have hp : ∀ x ∈ D, (g x,h x) ∈ C ×ˢ G := fun _ hx => mem_product.mpr ⟨hf _ hx,hh _ hx⟩
  rw [←freq_sq_sum hf,←freq_sq_sum hp,sum_product,mul_sum]
  apply sum_le_sum
  intro u _
  have ht : ∀ x ∈ D.filter (fun i => g i = u), h x ∈ G := fun _ hx =>
    hh _ (mem_filter.mp hx).1
  have he := sum_mul_sq_le_sq_mul_sq G (fun _ => 1) (freq (D.filter fun i => g i = u) h)
  simp only [one_mul,freq_sum ht,one_pow,sum_const,smul_eq_mul,mul_one] at he
  simpa only [freq,filter_filter,Prod.mk.injEq] using he

theorem split (D : Finset ι) (φ : ι → Prop) [DecidablePred φ] (g : ι → τ) :
    energy D g ≤ 2*(energy (D.filter φ) g + energy (D.filter fun i => ¬φ i) g) := by
  let h := fun i => decide (φ i)
  have hl : ∀ i ∈ D, h i ∈ (univ : Finset Bool) := fun _ _ => mem_univ _
  apply (partition hl g).trans
  have he : equal D (fun i => (g i,h i)) ⊆ equal (D.filter φ) g ∪
      equal (D.filter fun i => ¬φ i) g := by
    rintro ⟨x,y⟩ he
    simp only [mem_union,eq_mem,mem_filter,h,Prod.mk.injEq,decide_eq_decide] at he ⊢
    tauto
  rw [show (univ : Finset Bool).card = 2 by decide]
  exact Nat.mul_le_mul_left _ ((card_le_card he).trans (card_union_le ..))

end Counts

end Dilations

end Directions
