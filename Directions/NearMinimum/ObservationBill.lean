module

public import Directions.NearMinimum.ObservationSum

/-!
# Comparing the two sources of repeated observations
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

def outside (I : Finset ℕ) (T : ℕ → Tri) (V : ℕ → Finset ℂ) :=
  (equal (entries I V) (record T)).filter fun e => sides (T e.1.1) ≠ sides (T e.2.1)

theorem divide (I : Finset ℕ) (T : ℕ → Tri) (V : ℕ → Finset ℂ) :
    bill I T V ≤ (outside I T V).card + together I T V := by
  let A := (classes I T).sigma fun k => equal (entries (group I T k) V) (record T)
  have ha : A.card = together I T V := card_sigma _ _
  let D := equal (entries I V) (record T)
  let φ := fun e : (ℕ × ℂ) × ℕ × ℂ => sides (T e.1.1) ≠ sides (T e.2.1)
  change D.card ≤ (D.filter φ).card + _
  rw [←card_filter_add_card_filter_not (s:=D) φ,←ha]
  apply Nat.add_le_add_left
  apply card_le_card_of_injOn (fun e => ⟨sides (T e.1.1),e⟩)
  · rintro ⟨i,j⟩ hh
    obtain ⟨hh,he⟩ := mem_filter.mp hh
    obtain ⟨hi,hj,hu⟩ := eq_mem.mp hh
    obtain ⟨hi,hp⟩ := entry.mp hi
    obtain ⟨hj,hq⟩ := entry.mp hj
    have he' : sides (T i.1) = sides (T j.1) := not_not.mp he
    exact mem_sigma.mpr ⟨mem_image_of_mem _ hi,eq_mem.mpr
      ⟨entry.mpr ⟨mem_filter.mpr ⟨hi,rfl⟩,hp⟩,
       entry.mpr ⟨mem_filter.mpr ⟨hj,he'.symm⟩,hq⟩,hu⟩⟩
  exact fun _ _ _ _ h => congrArg (fun i => i.2) h
namespace Sample
variable (cfg : Sample P I T V)
include cfg

theorem different (hc : Sparse P c) : (outside I T V).card ≤ c*I.card^2 := by
  let f := fun e : (ℕ × ℂ) × ℕ × ℂ => (e.1.1,e.2.1)
  have hf : ∀ e ∈ outside I T V, f e ∈ I ×ˢ I := by
    rintro ⟨i,j⟩ he
    obtain ⟨hi,hj,_⟩ := eq_mem.mp (mem_filter.mp he).1
    exact mem_product.mpr ⟨(entry.mp hi).1,(entry.mp hj).1⟩
  rw [←freq_sum hf,sq,←card_product,mul_comm]
  apply sum_le_card_nsmul
  rintro ⟨i,j⟩ h
  obtain ⟨hi,hj⟩ := mem_product.mp h
  have hf' : freq (outside I T V) f (i,j) =
      ((outside I T V).filter fun e => f e=(i,j)).card := by
    unfold freq;congr 1;ext; simp
  change freq (outside I T V) f (i,j) ≤ c
  rw [hf']
  by_cases hd : sides (T i)=sides (T j)
  · have hz : (outside I T V).filter (fun e => f e = (i,j)) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨⟨x,p⟩,⟨y,q⟩⟩ hh
      obtain ⟨hh',he⟩ := mem_filter.mp hh
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact (mem_filter.mp hh').2 hd
    rw [hz,card_empty];omega
  refine le_trans ?_ (pair_bound cfg.gen (cfg.triangles _ hi) (cfg.triangles _ hj)
    hd hc (cfg.sub _ hi) (cfg.sub _ hj) (cfg.legal i hi) (cfg.legal j hj))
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

theorem group_size (k : Key) : (group I T k).card ≤ min I.card P.card := by
  have ht : group I T k ⊆ I := filter_subset ..
  refine le_min (card_le_card ht) (card_le_card_of_injOn (fun i => (T i).a)
    (fun i hi => (cfg.triangles i (ht hi)).1) ?_)
  exact (cfg.restrict ht).start (k:=k) (fun _ hi => (mem_filter.mp hi).2)

end Sample

end Observers

end Directions
