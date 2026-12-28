module

public import Directions.NearMinimum.DilationSplit

/-!
# The contribution of the frequently used scale factors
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

/-- A scale denotes the actual (signed) length before normalization. -/
def view (s : ℂ → ℝ) (e : ℂ × ℂ) := (s e.1)⁻¹ • (e.2-e.1)

def Valid (s : ℂ → ℝ) (P : Finset ℂ) := ∀ p ∈ P, s p ≠ 0

def work (P S : Finset ℂ) (s : ℂ → ℝ) := energy (S ×ˢ P) (view s)

def additive (P : Finset ℂ) := energy (P ×ˢ P) (fun e => e.1+e.2)

theorem add_lower (P : Finset ℂ) : P.card^2 ≤ additive P := by
  rw [additive,energy_sum,sq,←card_product]
  have h := sum_le_sum (s:=P ×ˢ P) (fun i hi => show 1 ≤
    freq (P ×ˢ P) (fun e => e.1+e.2) (i.1+i.2) from card_pos.mpr
      ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩)
  simpa only [sum_const,smul_eq_mul,mul_one] using h

theorem add_upper (P : Finset ℂ) : additive P ≤ P.card^3 := by
  rw [additive,energy_sum,show P.card^3=P.card^2*P.card by ring,sq,←card_product]
  apply sum_le_card_nsmul
  intro e _
  apply card_le_card_of_injOn Prod.fst
  · intro x hx
    exact (mem_product.mp (mem_filter.mp hx).1).1
  intro x hx y hy he
  obtain ⟨_,hx⟩ := mem_filter.mp hx
  obtain ⟨_,hy⟩ := mem_filter.mp hy
  exact Prod.ext he (add_left_cancel ((congrArg (· + x.2) he.symm).trans (hx.trans hy.symm)))

theorem same (hs : S ⊆ P) (hv : Valid s S) :
    energy (S ×ˢ P) (fun i => (view s i,s i.1)) ≤ additive P := by
  let swap := fun t : (ℂ × ℂ) × (ℂ × ℂ) => ((t.1.2,t.2.1),(t.2.2,t.1.1))
  apply card_le_card_of_injOn swap
  · rintro ⟨⟨a,p⟩,⟨b,q⟩⟩ ht
    obtain ⟨ha,hb,he⟩ := eq_mem.mp ht
    obtain ⟨ha,hp⟩ := mem_product.mp ha
    obtain ⟨hb,hq⟩ := mem_product.mp hb
    simp only [Prod.mk.injEq,view] at he
    have heq := he.1
    rw [←he.2] at heq
    have hh : p-a = q-b := smul_right_injective ℂ (inv_ne_zero (hv a ha)) heq
    exact eq_mem.mpr ⟨mem_product.mpr ⟨hp,hs hb⟩,mem_product.mpr ⟨hq,hs ha⟩,
      show p+b=q+a by rw [←sub_eq_sub_iff_add_eq_add];exact hh⟩
  intro x _ y _ he
  simp only [swap,Prod.mk.injEq] at he
  exact Prod.ext (Prod.ext he.2.2 he.1.1) (Prod.ext he.1.2 he.2.1)

theorem heavy (hs : S ⊆ P) (hv : Valid s S) :
    work P S s ≤ (S.image s).card * additive P := by
  have hh : ∀ i ∈ S ×ˢ P, s i.1 ∈ S.image s :=
    fun _ hi => mem_image_of_mem s (mem_product.mp hi).1
  exact (partition hh (view s)).trans (Nat.mul_le_mul_left _ (same hs hv))

end Dilations

end Directions
