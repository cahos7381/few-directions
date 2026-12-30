module

public import Lift30.Background.Orders.Corona28Phase

/-!
# Ordered quotient of a finite circle product with small doubling

If an extra sum lies outside the two extremal rows of the quotient,
rerouting two fibres gives two disjoint injections of the entire rim
into the product. This proves criticality in the ordered quotient even
when the original fibres are very unequal.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn.Petals Turn.Shapes

variable {P Q R S T B D E : Finset ℂ} {h k n m : ℕ} {l r a b u v : ℂ}

theorem phase_products (hu : UnitSet P) :
    (P*P).image phase = P.image phase + P.image phase := by
  ext x
  rw [mem_image,mem_add]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hz
    exact ⟨_,mem_image_of_mem phase ha,_,mem_image_of_mem phase hb,
      (phase_mul (hu _ ha) (hu _ hb)).symm⟩
  rintro ⟨x,hx,y,hy,rfl⟩
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact ⟨_,mul_mem_mul ha hb,phase_mul (hu _ ha) (hu _ hb)⟩

theorem phase_codes (hu : UnitSet P) (hm : (codes P).card+5≤2*P.card) :
    (codes P).image phase = P.image phase + P.image phase := by
  rw [(unit_frame hu (by rwa [card_lines])).1,←phase_products hu,image_image]
  apply image_congr
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hz
  exact phase_neg (by rw [norm_mul,hu _ ha,hu _ hb,one_mul])

theorem two_rows (hu : UnitSet P) (hm : (P*P).card < 2*P.card)
    (hl : l∈P) (hr : r∈P)
    (hlo : ∀ a∈P, phase l ≤ phase a) (hhi : ∀ a∈P, phase a ≤ phase r)
    (hu' : u∈P) (hv : v∈P) :
    (∃ a∈P, phase u + phase v = phase l + phase a) ∨
    (∃ a∈P, phase u + phase v = phase r + phase a) := by
  by_contra! h
  have hz : ∀ a∈P, a≠0 := fun a ha => norm_ne_zero_iff.mp (by rw [hu _ ha]; exact one_ne_zero)
  have mix : ∀ a∈P, ∀ b∈P, a*v=b*l → phase a ≠ phase u := by
    intro a ha b hb he he'
    have hc := congrArg phase he
    rw [phase_mul (hu _ ha) (hu _ hv),phase_mul (hu _ hb) (hu _ hl),he',add_comm (phase b)] at hc
    exact h.1 b hb hc
  have high : ∀ a∈P, ∀ b∈P, a*r=b*u → phase a ≠ phase l → phase b ≠ phase l := by
    intro a ha b hb he he' he''
    have hc := congrArg phase he
    rw [phase_mul (hu _ ha) (hu _ hr),phase_mul (hu _ hb) (hu _ hu'),he''] at hc
    exact he' (le_antisymm (by linarith [hhi u hu']) (hlo a ha))
  let L := fun a : ℂ => if phase a = phase u then a*v else a*l
  let R := fun a : ℂ => if phase a = phase l then a*u else a*r
  have hL : Set.InjOn L ↑P := by
    intro a ha b hb he
    unfold L at he
    split_ifs at he with h₁ h₂ h₃
    · exact mul_right_cancel₀ (hz _ hv) he
    · exact (mix a ha b hb he h₁).elim
    · exact (mix b hb a ha he.symm h₃).elim
    exact mul_right_cancel₀ (hz _ hl) he
  have hR : Set.InjOn R ↑P := by
    intro a ha b hb he
    unfold R at he
    split_ifs at he with h₁ h₂ h₃
    · exact mul_right_cancel₀ (hz _ hu') he
    · exact (high b hb a ha he.symm h₂ h₁).elim
    · exact (high a ha b hb he h₁ h₃).elim
    exact mul_right_cancel₀ (hz _ hr) he
  have hd : Disjoint (P.image L) (P.image R) := by
    rw [disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz₁
    obtain ⟨b,hb,he⟩ := mem_image.mp hz₂
    unfold L R at he
    split_ifs at he with h₁ h₂ h₃
    · have hc := congrArg phase he
      rw [phase_mul (hu _ hb) (hu _ hu'),phase_mul (hu _ ha) (hu _ hv),h₁,h₂] at hc
      exact h.1 u hu' hc.symm
    · have hc := congrArg phase he
      rw [phase_mul (hu _ hb) (hu _ hu'),phase_mul (hu _ ha) (hu _ hl),h₁] at hc
      exact h₂ (by linarith)
    · have hc := congrArg phase he
      rw [phase_mul (hu _ hb) (hu _ hr),phase_mul (hu _ ha) (hu _ hv),h₃,
        add_comm (phase b)] at hc
      exact h.2 b hb hc.symm
    have hc := congrArg phase he
    rw [phase_mul (hu _ hb) (hu _ hr),phase_mul (hu _ ha) (hu _ hl)] at hc
    exact h₁ (le_antisymm (by linarith [hhi a ha]) (hlo b hb))
  have hs : P.image L ∪ P.image R ⊆ P*P := by
    intro z hz'
    rcases mem_union.mp hz' with h'|h'
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h'
      unfold L
      split
      · exact mul_mem_mul ha hv
      exact mul_mem_mul ha hl
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h'
    unfold R
    split
    · exact mul_mem_mul ha hu'
    exact mul_mem_mul ha hr
  have hh := card_le_card hs
  rw [card_union_of_disjoint hd, card_image_of_injOn hL, card_image_of_injOn hR] at hh
  omega

end Directions.Corona
