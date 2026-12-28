module

public import Directions.NearMinimum.Spread
public import Directions.NearMinimum.TraceFive

/-!
# Finite collision counts for maps and fibres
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
variable {ι τ κ : Type*} {D : Finset ι} {C : Finset τ}
    {g : ι → τ} {h : ι → κ}

def freq (D : Finset ι) (g : ι → τ) (u : τ) := (D.filter fun x => g x = u).card
def equal (D : Finset ι) (g : ι → τ) :=
  (D ×ˢ D).filter fun t => g t.1 = g t.2
def energy (D : Finset ι) (g : ι → τ) := (equal D g).card

theorem eq_mem {x y : ι} : (x,y) ∈ equal D g ↔ x ∈ D ∧ y ∈ D ∧ g x = g y := by
  simp only [equal,mem_filter,mem_product,and_assoc]

theorem freq_sum (hf : ∀ x ∈ D, g x ∈ C) :
    (∑ y ∈ C, freq D g y) = D.card := by
  have he := sum_fiberwise_of_maps_to hf (fun _ => (1 : ℕ))
  simpa only [freq,sum_const,smul_eq_mul,mul_one] using he

theorem card_as_sum (D : Finset ι) (q : ι → Prop) [DecidablePred q] :
    (D.filter q).card = ∑ x ∈ D, if q x then 1 else 0 := by
  rw [←sum_filter,sum_const,smul_eq_mul,mul_one]

theorem energy_sum (D : Finset ι) (g : ι → τ) :
    energy D g = ∑ x ∈ D, freq D g (g x) := by
  unfold energy equal freq
  simp only [card_as_sum]
  rw [sum_product]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  simp only [eq_comm]

theorem freq_sq_sum (hf : ∀ x ∈ D, g x ∈ C) :
    (∑ y ∈ C, (freq D g y)^2) = energy D g := by
  rw [energy_sum,←sum_fiberwise_of_maps_to hf (fun x => freq D g (g x))]
  apply sum_congr rfl
  intro y _
  rw [sum_congr rfl (fun _ hx => congrArg (freq D g) (mem_filter.mp hx).2),
    sum_const,smul_eq_mul,sq]
  rfl

theorem image_bound [DecidableEq τ] (D : Finset ι) (g : ι → τ) :
    D.card^2 ≤ (D.image g).card * energy D g := by
  have hm : ∀ x ∈ D, g x ∈ D.image g := fun _ h => mem_image_of_mem _ h
  have h := sum_mul_sq_le_sq_mul_sq (D.image g) (fun _ => 1) (freq D g)
  simpa only [one_mul,freq_sum hm,freq_sq_sum hm,one_pow,sum_const,smul_eq_mul,mul_one] using h

theorem energy_mono (hf : ∀ x ∈ D, ∀ y ∈ D, g x = g y → h x = h y) :
    energy D g ≤ energy D h := by
  apply card_le_card
  rintro ⟨x,y⟩ he
  rw [eq_mem] at he ⊢
  exact ⟨he.1,he.2.1,hf _ he.1 _ he.2.1 he.2.2⟩

end Counts

end Dilations

end Directions
