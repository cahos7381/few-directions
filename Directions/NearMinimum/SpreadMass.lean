module

public import Directions.NearMinimum.SpreadCopies

/-!
# A fifth-moment estimate for distinct conics on the observer set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

namespace Spread

variable {I : Finset ℕ} {R : ℕ → Finset Key} {P S O X Y : Finset ℂ}
    {D : Finset ℝ} {i j n r k b q c m N H J K L T W s α β : ℕ}
    {A B : Shape} {z u : Coeff} {p l x y : ℂ} {w μ t : ℝ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {Q : ℕ × ℂ → Coeff}

    {U V : ℕ → Finset ℂ} {d : Tri} {G : ℕ × ℂ → Finset ℂ}

theorem weight (d c : ℕ) : d^5*c ≤ (c + charge d)^4 := by
  rw [pow_succ _ 3]
  exact Nat.mul_le_mul ((charge_spec _).trans (Nat.pow_le_pow_left (Nat.le_add_left ..) _))
    (Nat.le_add_right ..)
namespace Traces

open Rich
variable {a : Diagram P I} {d₀ : Table I R n q} (h : Traces a d₀ F O G H)
include h

theorem norm (hc : H^2 ≤ I.card) :
    (∑ e ∈ F, d₀.mult e)^5 ≤ 2*(40000:ℕ)^4*I.card^8*(F.image G).card := by
  let D := ∑ e ∈ F, d₀.mult e
  let W := 20000 * I.card^2
  have hw : (∑ e ∈ F, (rate G F e + charge (d₀.mult e))) ≤ W := by
    rw [sum_add_distrib]
    have ht := (sum_le_sum_of_subset (f := fun e => charge (d₀.mult e)) h.events).trans (d₀.moment hc)
    unfold W
    linarith only [ht,h.sum_cost,Nat.zero_le (I.card^2)]
  have he (e) (he : e ∈ F) : D^4*(2*W)*d₀.mult e ≤ D^5*(rate G F e + charge (d₀.mult e)) + (2*W)^5/rate G F e :=
    price_term D _ (weight (d₀.mult e) (rate G F e)) le_rfl
      (card_pos.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩)
  have hm := sum_le_sum he
  rw [←mul_sum,sum_add_distrib,←mul_sum] at hm
  have hl : D^4*(2*W)*D ≤ D^5*W + (F.image G).card*(2*W)^5 :=
    hm.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hw) (share ..))
  by_cases hh₀ : 0 < W
  · apply Nat.le_of_mul_le_mul_right _ hh₀
    have hh : 40000^4*I.card^8 = (2*W)^4 := by unfold W;ring
    rw [mul_assoc 2,hh]
    change D^5*W ≤ _
    linarith only [hl,Nat.zero_le (W^5*(F.image G).card)]
  have hv := (sum_le_sum_of_subset (f:=d₀.mult) h.events).trans (d₀.total_mult (Subset.refl _))
  unfold W at hh₀
  have hz : ∑ e ∈ F, d₀.mult e=0 := by omega
  rw [hz];simp


theorem restrict (he : e ∈ F) : trace O (G e ∩ O) := by
  obtain ⟨z,hz,hx⟩ := (h.kind _ he).eqn
  refine Or.inl ⟨a.g.mono ((inter_subset_right).trans h.sub),z,hz,?_⟩
  rw [←hx]
  ext p
  simp only [mem_inter,locus,mem_filter]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h₁ => ⟨⟨h.sub h₁.1,h₁.2⟩,h₁.1⟩⟩

theorem projected (hc : H^2 ≤ I.card) :
    (∑ e ∈ F, d₀.mult e)^5 ≤ 2*(40000:ℕ)^4*I.card^8*(F.image fun e => G e ∩ O).card := by
  apply (h.norm hc).trans
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fun X => X ∩ O)
  · intro X hX
    obtain ⟨e,he,rfl⟩ := mem_image.mp hX
    exact mem_image_of_mem _ he
  intro X hX Y hY heq
  obtain ⟨e,he,rfl⟩ := mem_image.mp hX
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hY
  change G e ∩ O = G f ∩ O at heq
  apply (h.kind _ he).five (h.kind _ hf)
  apply ((h.large _ he).trans (h.cover _ he)).trans
  exact card_le_card (subset_inter inter_subset_left (by rw [heq];exact inter_subset_left))

end Traces

end Spread

end Views

end Directions
