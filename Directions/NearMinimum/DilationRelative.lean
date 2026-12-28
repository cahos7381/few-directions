module

public import Directions.NearMinimum.DilationGraph

/-!
# Fixing a product of scale factors in the relative homothety energy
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
    {G : Finset (ℝ × ℂ)}

def links (S : Finset ℂ) (s : ℂ → ℝ) (i : ℂ × ℂ) :=
  (S ×ˢ S).filter fun j => relative s (i.1,j.2) = relative s (j.1,i.2)

def product (s : ℂ → ℝ) (i : ℂ × ℂ) := s i.1*s i.2

theorem links_total (S : Finset ℂ) (s : ℂ → ℝ) :
    mult S s ≤ ∑ i ∈ S ×ˢ S, (links S s i).card := by
  let f : (ℂ × ℂ) × ℂ × ℂ → Σ _ : ℂ × ℂ, ℂ × ℂ := fun t =>
    ⟨(t.1.1,t.2.2),(t.2.1,t.1.2)⟩
  rw [←card_sigma (S ×ˢ S) (links S s)]
  apply card_le_card_of_injOn f
  · rintro ⟨⟨x,y⟩,⟨z,w⟩⟩ ht
    obtain ⟨ha,hb,he⟩ := eq_mem.mp ht
    obtain ⟨hx,hy⟩ := mem_product.mp ha
    obtain ⟨hz,hw⟩ := mem_product.mp hb
    exact mem_sigma.mpr ⟨mem_product.mpr ⟨hx,hw⟩,mem_filter.mpr ⟨mem_product.mpr ⟨hz,hy⟩,he⟩⟩
  intro a _ b _ he
  have ht : (a.1.1,a.2.2) = (b.1.1,b.2.2) := congrArg Sigma.fst he
  have hu : (a.2.1,a.1.2) = (b.2.1,b.1.2) := congrArg (fun i => i.2) he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj ht
  obtain ⟨h₃,h₄⟩ := Prod.mk.inj hu
  exact Prod.ext (Prod.ext h₁ h₄) (Prod.ext h₃ h₂)

theorem relation (hv : Valid s S) (hi : i ∈ S ×ˢ S) (hj : j ∈ links S s i) :
    product s i = product s j ∧
    s j.2 • (i.1-j.1) = s i.1 • (j.2-i.2) := by
  obtain ⟨hs,he⟩ := mem_filter.mp hj
  have hj' := hv _ (mem_product.mp hs).2
  have hi' := hv _ (mem_product.mp hi).2
  simp only [relative,Prod.mk.injEq,ratio] at he
  obtain ⟨ha,hb⟩ := he
  refine ⟨(div_eq_div_iff hj' hi').mp ha,?_⟩
  rw [←ha] at hb
  have h : i.1-j.1 = (s i.1/s j.2) • (j.2-i.2) := by
    rw [smul_sub]
    linear_combination (norm:=abel) hb
  rw [h,smul_smul,mul_div_cancel₀ _ hj']

def Bounded (s : ℂ → ℝ) (S : Finset ℂ) (m : ℕ) := ∀ t, freq S s t ≤ m

theorem product_bound (hv : Valid s S) (hb : Bounded s S m) (t : ℝ) :
    freq (S ×ˢ S) (product s) t ≤ S.card*m := by
  unfold freq
  rw [card_as_sum,sum_product]
  apply sum_le_card_nsmul
  intro x hx
  rw [←card_as_sum]
  apply le_trans _ (hb (t/s x))
  apply card_le_card
  intro y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,(eq_div_iff (hv _ hx)).mpr ((mul_comm ..).trans he)⟩

theorem label_bound (hv : Valid s S) (hb : Bounded s S m)
    (hi : i ∈ S ×ˢ S) (t : ℝ) :
    freq (links S s i) (fun j => s j.2) t ≤ m := by
  apply le_trans _ (hb t)
  apply card_le_card_of_injOn Prod.snd
  · intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hj).1).2,he⟩
  intro j hj k hk he
  have hj' := (mem_filter.mp hj).1
  have hk' := (mem_filter.mp hk).1
  have hh := (relation hv hi hk').2
  change j.2=k.2 at he
  rw [←he,←(relation hv hi hj').2] at hh
  have hn := hv _ (mem_product.mp (mem_filter.mp hj').1).2
  exact Prod.ext (sub_right_inj.mp (smul_right_injective ℂ hn hh)).symm he

end Dilations

end Directions
