module

public import Lift30.Background.Orders.SightRatio

/-!
# An absolute bound for common neighbors away from three exceptional circles
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sight

open scoped Classical Pointwise
open Jet
variable {P A B S T U V W : Finset ℂ} {x y z a b c d e p q u v w : ℂ}
  {h m n k j l r s t L K : ℕ} {F : PlaneMap}

def ordinary (a b c x : ℂ) :=
  a≠b ∧ a≠c ∧ b≠c ∧ ¬special a b c x ∧ ¬special a c b x ∧ ¬special b c a x

theorem flip_bound (hb : bounded S (rat a b) k) : bounded S (rat b a) k := by
  intro v
  apply (card_le_card _).trans (hb v⁻¹)
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,by rw [←he,rat,rat,inv_div]⟩

theorem ordinary_bound (hg : General P) (hh : 0<h) (h₁ : a∈P) (h₂ : b∈P) (h₃ : c∈P)
    (ha : S⊆neighbors P h a) (hb : S⊆neighbors P h b)
    (hc : S⊆neighbors P h c) (he : ∀ x∈S, ordinary a b c x) :
    S.card ≤ charge := by
  rcases eq_empty_or_nonempty S with h|⟨z,hz⟩
  · rw [h,card_empty]; exact Nat.zero_le _
  obtain ⟨h₄,h₅,h₆,-⟩ := he z hz
  have h₇ := capped hg hh h₁ h₂ h₃ h₄ ha hb hc (fun x hx => (he x hx).2.2.2.1)
  exact triple hh h₆ h₅ (fun _ hx => (member.mp (ha hx)).2)
    (fun _ hx => (member.mp (hb hx)).2) (fun _ hx => (member.mp (hc hx)).2)
    (injective hg hh h₁ ha) (injective hg hh h₂ hb) (injective hg hh h₃ hc)
    h₇ (flip_bound h₇) (capped hg hh h₁ h₃ h₂ h₅ ha hc hb (fun x hx => (he x hx).2.2.2.2.1))
    (capped hg hh h₂ h₃ h₁ h₆ hb hc ha (fun x hx => (he x hx).2.2.2.2.2))

def total (P : Finset ℂ) (h : ℕ) (a b c : ℂ) :=
  P.filter (fun x => a∈neighbors P h x ∧ b∈neighbors P h x ∧ c∈neighbors P h x ∧ ordinary a b c x)

theorem total_le (hg : General P) (hh : 0<h) (ha : a∈P) (hb : b∈P) (hc : c∈P) :
    (total P h a b c).card ≤ charge := by
  exact ordinary_bound hg hh ha hb hc
    (fun _ hx => back (mem_filter.mp hx).1 (mem_filter.mp hx).2.1)
    (fun _ hx => back (mem_filter.mp hx).1 (mem_filter.mp hx).2.2.1)
    (fun _ hx => back (mem_filter.mp hx).1 (mem_filter.mp hx).2.2.2.1)
    (fun _ hx => (mem_filter.mp hx).2.2.2.2)

end Sight

end Directions
