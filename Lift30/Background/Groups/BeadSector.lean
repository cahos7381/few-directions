module

public import Lift30.Background.Groups.BeadFixed

/-!
# One representative per inverse pair of ratios
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Neck

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}
open Pentagon

def oddOrders (l : ℕ) := l.divisors.filter fun d => 1<d ∧ Odd d

def tops (d : ℕ) := (upper d).filter fun δ => orderOf δ=d

def sector (l d : ℕ) := (tops d).biUnion (forms (2*l))

theorem odd_mem : d∈oddOrders l ↔ d∣l ∧ l≠0 ∧ 1<d ∧ Odd d := by
  rw [oddOrders,mem_filter,Nat.mem_divisors,and_assoc]

theorem order_data (h : d∈oddOrders l) : 0<l/d ∧ 2*l=2*(l/d)*d ∧ 1<d ∧ Odd d := by
  obtain ⟨ha,hb,hc⟩ := odd_mem.mp h
  have he := Nat.div_mul_cancel ha
  refine ⟨?_,by rw [mul_assoc,he],hc⟩
  exact Nat.pos_of_mul_pos_right (by omega : 0<l/d*d)

theorem oriented (hd : 1<d) (ho : Odd d) (hg : IsPrimitiveRoot δ d) :
    δ∈tops d ∨ δ⁻¹∈tops d := by
  have hv : δ∈puncture d := mem_erase.mpr
    ⟨hg.ne_one hd,(mem_roots ho.pos).mpr hg.pow_eq_one⟩
  exact (choose_upper ho hv).imp (fun h => mem_filter.mpr ⟨h,hg.eq_orderOf.symm⟩)
    (fun h => mem_filter.mpr ⟨h,hg.inv.eq_orderOf.symm⟩)

theorem forms_disjoint (hl : 4≤l) (hd : d∈oddOrders l)
    (hδ : δ∈tops d) (hβ : β∈tops k) (hne : δ≠β) :
    Disjoint (forms (2*l) δ) (forms (2*l) β) := by
  obtain ⟨hr,hN,h,ho⟩ := order_data hd
  rw [hN]
  refine disjoint_left.mpr ?_
  intro C h₁ h₂
  obtain ⟨S,hs,rfl⟩ := mem_image.mp h₁
  obtain ⟨T,ht,he⟩ := mem_image.mp h₂
  have hg := IsPrimitiveRoot.iff_orderOf.mpr (mem_filter.mp hδ).2
  have f := (pair_iff hr h ho hg).mpr (mem_family.mp hs)
  have hc : 5≤S.card := by rw [f.size_exact,Nat.div_mul_cancel (odd_mem.mp hd).1];omega
  have ha := (ratio_invariant f ht hc he.symm).resolve_left (Ne.symm hne)
  obtain ⟨hv,hv'⟩ := mem_filter.mp (mem_filter.mp hδ).1
  have hx := (mem_filter.mp (mem_filter.mp hβ).1).2
  rw [ha,inv_im ho hv] at hx
  exact (neg_neg_of_pos hv').not_gt hx

theorem sector_size (hl : 4≤l) (hd : d∈oddOrders l) :
    (sector l d).card=(d.totient/2)*necklaces (l/d) := by
  obtain ⟨hr,hN,h,ho⟩ := order_data hd
  have hs : (tops d).card=d.totient/2 := EvenRim.order_count ho dvd_rfl (by omega)
  rw [sector,card_biUnion,←hs]
  · apply sum_const_nat
    intro δ hx
    rw [hN]
    exact forms_count hr h ho (IsPrimitiveRoot.iff_orderOf.mpr (mem_filter.mp hx).2)
      (by rwa [Nat.div_mul_cancel (odd_mem.mp hd).1])
  exact fun _ ha _ hb hne => forms_disjoint hl hd ha hb hne

end Turn.Neck

end Directions
