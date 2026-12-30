module

public import Addenda.Angles.AngleSieveWalk

/-!
# A smaller finite test for unbounded primitive orders
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleSieve

open scoped Classical
open AngleGrid AngleRay
variable {ι : Type} {a i j k l : ι} {t : ℤ} {M N J K d u m n b : ℕ}
  {f g : ι → ℝ} {z v w : ι → ℤ}
variable {h H T L : ℕ} {c : ℤ} {φ : Form ι}

theorem escape (hf : normalized a f) (hz : onGrid a f M z) (hv : weakGrid a f N v)
    (hh : fractions M z≠fractions N v) (b : ℕ) :
    ∃ K∈spectrum a f,b<K ∧ K≤M+b*b*N := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (chord_ne hz.1 hv.1 hh)
  let g := fun m : ℕ => fractions (M+m*N) (walk z v m) i
  have hg : Function.Injective g := walk_inj hz.1 hi
  by_contra! h
  have hm : Set.MapsTo g ↑(range (b*b+1)) ↑(lowValues b) := by
    intro m hum
    have hb := Nat.lt_succ_iff.mp (mem_range.mp hum)
    obtain ⟨K,hK,w,hw,hp,he⟩ := lowest (walk_grid hz hv m)
    have hu : K≤b := by
      by_contra! hl
      exact (h K ⟨w,hw,hp⟩ hl).not_ge
        (hK.trans (Nat.add_le_add_left (Nat.mul_le_mul_right N hb) _))
    change fractions _ _ i∈lowValues b
    rw [he]
    exact low_mem hw hf hu i
  have he := (Finset.card_le_card_of_injOn g hm hg.injOn).trans (low_card b)
  rw [card_range] at he
  omega

def escapeBound (n b : ℕ) := ceilingSize n + b*b*tinyCost n

variable [Fintype ι]

theorem bounded_escape (hf : normalized a f) (hh : mobile a f) (b : ℕ) :
    ∃ K∈spectrum a f,b<K ∧ K≤escapeBound (Fintype.card ι) b := by
  obtain ⟨M,⟨z,hz⟩,hm⟩ := initial a f
  obtain ⟨N,hn,v,hv,he⟩ := companion hf hh hz
  obtain ⟨K,hk,hl,hb⟩ := escape hf hz hv he b
  exact ⟨K,hk,hl,hb.trans (Nat.add_le_add hm (Nat.mul_le_mul_left _ hn))⟩

theorem escape_iff (hf : normalized a f) :
    mobile a f ↔ ∃ K∈spectrum a f,tinyCost (Fintype.card ι)<K ∧
       K≤escapeBound (Fintype.card ι) (tinyCost (Fintype.card ι)) := by
  refine ⟨fun hm => bounded_escape hf hm _,?_⟩
  rintro ⟨K,hk,hl,_⟩
  exact mobile_of_large hf hk hl

end AngleSieve

end Directions
