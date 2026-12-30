/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixSides

/-!
# Completion of the case of the prime three
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
namespace Six
open _root_.Directions.Torsion IntermediateField
open scoped ComplexConjugate

variable {n : ℕ} {r : ℂ} {ι : Type*} {T A : Finset ι} {X : ι → ℂ}

namespace Layer
variable (d : Layer T X 3 n r)

theorem no_two_side (ha : A⊆T) (hc : A.card=3)
    (hb : (∏ i∈T,X i)=r*(∏ i∈A,X i)^2)
    (h₀ : (d.block 0).card=2) (h₁ : (d.block 1).card=2) (h₂ : (d.block 2).card=2) :
    False := by
  have hs := d.equal_prod h₁ h₂
  have h := d.prod_balance ha hb
  have he := d.at_three
  rcases d.choice ha hc hb (h₁.trans h₂.symm) with ⟨hx,hy,hz⟩|⟨hx,hy,hz⟩|⟨hx,hy,hz⟩
  · obtain ⟨x,y,hx',hy',hu,hv⟩ := d.full_two h₀
    obtain ⟨a,b,ha',hb',hw,hr,ht⟩ := d.split_two h₂ hz
    rw [d.part_zero hx,d.part_all (hy.trans h₁.symm),hs,hv,hr,ht] at h
    rw [hu,d.equal_third,hw] at he
    apply no_middle d.odd_n d.co hx' ha' hb' _ he
    apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (d.nz ha') (d.nz hb')))
    linear_combination h
  · obtain ⟨x,y,hx',hy',hu,hv⟩ := d.full_two h₁
    obtain ⟨a,b,ha',hb',hw,hr,ht⟩ := d.split_two h₀ hx
    rw [d.part_zero hy,d.part_all (hz.trans h₂.symm),←hs,hv,hr,ht] at h
    have hab : a=b := by
      apply mul_left_cancel₀ (mul_ne_zero (d.nz ha')
        (pow_ne_zero 2 (mul_ne_zero (d.nz hx') (d.nz hy'))))
      linear_combination -h
    rw [hu,hw,←hab] at he
    exact no_flat d.odd_n d.co hx' hy' ha' he
  obtain ⟨x,y,hx',hy',hu,hv⟩ := d.full_two h₀
  obtain ⟨a,b,ha',hb',hw,hr,ht⟩ := d.split_two h₁ hy
  rw [d.part_zero hz,d.part_all (hx.trans h₀.symm),←hs,hv,hr,ht] at h
  rw [hu,hw,add_comm a b] at he
  apply no_middle d.odd_n d.co hx' hb' ha' _ he
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (d.nz hx') (d.nz hy')) (pow_ne_zero 2 (d.nz ha')))
  linear_combination -h

include d in
theorem no_three : False := by
  obtain ⟨A,ha,hc,hb,⟨h₀,h₁,h₂⟩|⟨h₀,h₁,h₂⟩⟩ := d.partition_three
  · exact d.no_four_side ha hc hb h₀ h₁ h₂
  exact d.no_two_side ha hc hb h₀ h₁ h₂

end Layer
end Six
end Fu

end Directions.BandGap.Lift
