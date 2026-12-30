/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.TailGrid

/-!
# A finite maximal inequality on the two rank axes
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Tail

variable {p q w : Window} {m n r k : ℕ}

def square (p : Window) (r : ℕ) := (box r).image (p+·)

theorem mem_box : w ∈ box r ↔ |w.1| ≤ r ∧ |w.2| ≤ (r:ℤ) := by
  simp only [box,mem_product,axis,mem_Icc,abs_le]

theorem mem_square : w ∈ square p r ↔ |w.1-p.1| ≤ r ∧ |w.2-p.2| ≤ (r:ℤ) := by
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    simpa only [Prod.fst_add,Prod.snd_add,add_sub_cancel_left] using mem_box.mp hu
  intro h
  exact mem_image.mpr ⟨w-p,mem_box.mpr h,add_sub_cancel ..⟩

@[simp] theorem size_square (p : Window) (r : ℕ) : (square p r).card = (2*r+1)^2 := by
  rw [square,card_image_of_injective _ (add_right_injective _),size_box]

theorem square_big (hp : p ∈ box r) (hk : k ≤ r) : square p k ⊆ box (2*r) := by
  intro q hq
  obtain ⟨h₁,h₂⟩ := mem_box.mp hp
  obtain ⟨h₃,h₄⟩ := mem_square.mp hq
  rw [mem_box]
  simp only [abs_le] at *
  constructor <;> omega

theorem square_overlap (h : w ∈ square p m) (h' : w ∈ square q n) (h₀ : m ≤ n) :
    p ∈ square q (2*n) := by
  obtain ⟨h₁,h₂⟩ := mem_square.mp h
  obtain ⟨h₃,h₄⟩ := mem_square.mp h'
  rw [mem_square]
  simp only [abs_le] at *
  constructor <;> omega

theorem size_double (n : ℕ) : (2*(2*n)+1)^2 ≤ 4*(2*n+1)^2 := by
  rw [show 4*(2*n+1)^2 = (2*(2*n+1))^2 by ring]
  gcongr
  omega

theorem packing (A D : Finset Window) (s : Window → ℕ)
    (h : ∀ p ∈ A, (2*s p+1)^2 ≤ k*(D ∩ square p (s p)).card) :
    A.card ≤ 4*k*D.card := by
  induction A using Finset.strongInductionOn generalizing D with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨q,hq,hmax⟩ := exists_max_image A s hne
    let U := square q (2*s q)
    let V := square q (s q)
    have hq' : q ∈ U := mem_square.mpr (by simp)
    have hsub : A \ U ⊂ A :=
      ⟨sdiff_subset,fun hh => (mem_sdiff.mp (hh hq)).2 hq'⟩
    have hrec : (A \ U).card ≤ 4*k*(D \ V).card := by
      apply ih _ hsub
      intro p hp
      obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
      apply (h p hp).trans
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro w hw
      obtain ⟨hd,hs⟩ := mem_inter.mp hw
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hd,fun hw' =>
        hn (square_overlap hs hw' (hmax p hp))⟩,hs⟩
    have hcost : (A ∩ U).card ≤ 4*k*(D ∩ V).card := by
      apply (card_le_card inter_subset_right).trans
      rw [show U = square q (2*s q) from rfl,size_square,mul_assoc 4]
      exact (size_double _).trans (Nat.mul_le_mul_left _ (h q hq))
    rw [← card_sdiff_add_card_inter A U,← card_sdiff_add_card_inter D V,mul_add]
    exact Nat.add_le_add hrec hcost

end Directions.BandGap.Lift.Tail
