module

public import Directions.NearMinimum.JointChoice

/-!
# Bounding cross-class collisions by row maxima
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Observers

open Corners Grid Views Views.Spread Dilations
open scoped Classical

variable {P S O X Y : Finset ℂ} {a b d : Tri} {p q x y u v z w : ℂ}
    {I J : Finset ℕ} {V U : ℕ → Finset ℂ} {T : ℕ → Tri}
    {i j n m N r c K L H h g B M : ℕ} {k : Key} {F : PlaneMap}
    {e f : ℕ × ℂ}
    {D : Finset ℝ} {Z : Finset Direction} {A b₀ H₀ : ℕ}
    {G W : ℕ → Finset ℂ} {R J₀ C : ℕ}
theorem pair_best (hp : General P) (ha : a.Proper P) (hb : b.Proper P)
    (hd : sides a ≠ sides b) (hc : Best P a X S)
    (hy : Y ⊆ P) (hx' : ∀ x ∈ X, x ∉ a.pts) (hy' : ∀ y ∈ Y, y ∉ b.pts) :
    ((X ×ˢ Y).filter fun u => a.rays u.1 = b.rays u.2).card ≤ (X ∩ S).card := by
  let D := X.filter fun x => ∃ y ∈ Y, a.rays x = b.rays y
  have hq : OnConic (a.pts ∪ D) := by
    apply matches_conic hp ha hb hd
    intro x hh
    obtain ⟨h₁,y,h₂,he⟩ := mem_filter.mp hh
    exact ⟨y,matched (hx' _ h₁) (hy' _ h₂) he⟩
  refine le_trans ?_ (hc.maximum D (filter_subset ..) hq)
  apply card_le_card_of_injOn Prod.fst
  · intro e he
    obtain ⟨he,he'⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_product.mp he).1,_,(mem_product.mp he).2,he'⟩
  rintro ⟨x,p⟩ he ⟨y,q⟩ hf hxy
  change x=y at hxy
  subst y
  obtain ⟨he,he'⟩ := mem_filter.mp he
  obtain ⟨hf,hf'⟩ := mem_filter.mp hf
  have h₁ := (mem_product.mp he).2
  have h₂ := (mem_product.mp hf).2
  exact Prod.ext rfl (rays_inj hp hb (hy h₁) (hy h₂) (hy' _ h₁) (hy' _ h₂)
    (he'.symm.trans hf'))

namespace Sample
variable (cfg : Sample P I T V)
include cfg

theorem outside_sum (hc : ∀ i ∈ I, Best P (T i) (V i) (G i)) :
    (outside I T V).card ≤ (∑ i ∈ I, (V i ∩ G i).card)*I.card := by
  let f := fun e : (ℕ × ℂ) × ℕ × ℂ => (e.1.1,e.2.1)
  have hf : ∀ e ∈ outside I T V, f e ∈ I ×ˢ I := by
    rintro ⟨i,j⟩ he
    obtain ⟨hi,hj,_⟩ := eq_mem.mp (mem_filter.mp he).1
    exact mem_product.mpr ⟨(entry.mp hi).1,(entry.mp hj).1⟩
  rw [←freq_sum hf,sum_product,sum_mul]
  apply sum_le_sum
  intro i hi
  rw [mul_comm,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro j hj
  have hf' : freq (outside I T V) f (i,j) =
      ((outside I T V).filter fun e => f e=(i,j)).card := by
    unfold freq;congr 1;ext; simp
  change freq (outside I T V) f (i,j) ≤ (V i ∩ G i).card
  rw [hf']
  by_cases hd : sides (T i)=sides (T j)
  · have hz : (outside I T V).filter (fun e => f e = (i,j)) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨⟨x,p⟩,⟨y,q⟩⟩ hh
      obtain ⟨hh',he⟩ := mem_filter.mp hh
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact (mem_filter.mp hh').2 hd
    rw [hz,card_empty];omega
  refine le_trans ?_ (pair_best cfg.gen (cfg.triangles _ hi) (cfg.triangles _ hj)
    hd (hc i hi) (cfg.sub _ hj) (cfg.legal i hi) (cfg.legal j hj))
  apply card_le_card_of_injOn (fun e => (e.1.2,e.2.2))
  · rintro ⟨⟨x,p⟩,⟨y,q⟩⟩ hh
    obtain ⟨hh',he⟩ := mem_filter.mp hh
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨hx,hy,he⟩ := eq_mem.mp (mem_filter.mp hh').1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(entry.mp hx).2,(entry.mp hy).2⟩,he⟩
  intro x hx y hy he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  obtain ⟨h₃,h₄⟩ := Prod.mk.inj he
  exact Prod.ext (Prod.ext h₁ h₃) (Prod.ext h₂ h₄)

end Sample

end Observers

end Directions
