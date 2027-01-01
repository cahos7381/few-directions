/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Taper.CGTaperDBox
public import Profile31.SecondUpper.CGTaperBlock
public import Lehmer31.Complex.CGSeed

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! All affine successors enter the next layer, leaving only the final layer exposed. -/

namespace ComplexGap

namespace TaperD

open scoped Topology

variable {A B : Finset ℂ} {d n j s : ℕ} {q x b : ℂ} {v : Fin d → ℂ}

def missed (A : Finset ℂ) (q : ℂ) (v : Fin d → ℂ) :=
  A.filter fun x => ∃ b∈steps v, q*x+b∉A

theorem missed_union (q : ℂ) (v : Fin d → ℂ) (A B : Finset ℂ) :
    (missed (A∪B) q v).card ≤ (missed A q v).card+(missed B q v).card := by
  apply (card_le_card (show missed (A∪B) q v ⊆ missed A q v ∪ missed B q v from ?_)).trans
    (card_union_le _ _)
  intro x hx
  obtain ⟨hx,b,hb,h⟩ := mem_filter.mp hx
  rcases mem_union.mp hx with hA | hB
  · exact mem_union_left _ (mem_filter.mpr ⟨hA,b,hb,fun he => h (mem_union_left _ he)⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨hB,b,hb,fun he => h (mem_union_right _ he)⟩)

def layers (q : ℂ) (v : Fin d → ℂ) (s n : ℕ) : ℕ → Finset ℂ :=
  fun j => box q v s j n

theorem successor (hq : q≠0) (t : ℂ) (hj : j<n)
    (hx : x∈box q v s j n) (hb : b∈steps v) :
    q*((x+t)/(q⁻¹)^j)+b ∈ Taper.layer q⁻¹ t (j+1) (box q v s (j+1) n) := by
  refine mem_image.mpr ⟨_,box_step hx hj hb,?_⟩
  have hn : (q⁻¹)^(j+1) ≠ 0 := pow_ne_zero _ (inv_ne_zero hq)
  change (x+(q⁻¹)^(j+1)*b+t)/(q⁻¹)^(j+1)=_
  rw [add_right_comm,add_div,mul_div_cancel_left₀ _ hn,inv_pow,inv_pow,
    div_inv_eq_mul,div_inv_eq_mul,pow_succ]
  ring

theorem final_layer (hq : q≠0) (t : ℂ) (v : Fin d → ℂ) (s n : ℕ) :
    (missed (Taper.stack q⁻¹ t n (layers q v s n)) q v).card ≤ (box q v s n n).card := by
  have hs : missed (Taper.stack q⁻¹ t n (layers q v s n)) q v ⊆
      Taper.layer q⁻¹ t (n-1) (box q v s n n) := by
    intro y hy
    obtain ⟨hy,b,hb,he⟩ := mem_filter.mp hy
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    replace hj := mem_range.mp hj
    by_cases hj' : j+1<n
    · exact (he (mem_biUnion.mpr ⟨j+1,mem_range.mpr hj',successor hq t hj hx hb⟩)).elim
    have hx' := box_step (show x∈box q v s j n from hx) hj (mem_insert_self (0:ℂ) _)
    rw [mul_zero,add_zero,show j+1=n by omega] at hx'
    rw [show n-1=j by omega]
    exact mem_image_of_mem _ hx'
  exact (card_le_card hs).trans card_image_le

theorem many (hq : q≠0) (v : Fin d → ℂ) (hs : 1≤s)
    (hi : Set.InjOn (fun i : ℕ => (q⁻¹)^i) ↑(range n)) (r : ℕ) :
    ∃ X : Finset ℂ, X.card=r*mass q v s n ∧
      s*n*(missed X q v).card ≤ (s+d)*X.card := by
  induction r with
  | zero => exact ⟨∅,by simp [missed]⟩
  | succ r ih =>
    obtain ⟨A,hA,h⟩ := ih
    obtain ⟨t,ht,hd⟩ := Taper.separate (inv_ne_zero hq) hi (layers q v s n) A
    let X := Taper.stack q⁻¹ t n (layers q v s n)
    change X.card=mass q v s n at ht
    have he : s*n*(missed X q v).card ≤ (s+d)*X.card := by
      rw [ht]
      exact (Nat.mul_le_mul_left _ (final_layer hq t v s n)).trans
        (telescope q v hs le_rfl)
    refine ⟨A∪X,?_,?_⟩
    · rw [card_union_of_disjoint hd,hA,ht,Nat.succ_mul]
    apply (Nat.mul_le_mul_left _ (missed_union q v A X)).trans
    rw [mul_add,card_union_of_disjoint hd,mul_add]
    exact Nat.add_le_add h he

theorem separated (hq : q≠0) (hi : Infinite q) (n : ℕ) :
    Set.InjOn (fun i : ℕ => (q⁻¹)^i) ↑(range n) := by
  have aux {i j : ℕ} (hl : i<j) (he : q^i=q^j) : False := by
    apply hi (j-i) (by omega)
    apply mul_left_cancel₀ (pow_ne_zero i hq)
    rw [←pow_add,Nat.add_sub_of_le hl.le,mul_one,he]
  intro i _ j _ he
  simp only [inv_pow,inv_inj] at he
  rcases lt_trichotomy i j with h | h | h
  · exact (aux h he).elim
  · exact h
  exact (aux h he.symm).elim

end TaperD

end ComplexGap

end Directions.Critical
