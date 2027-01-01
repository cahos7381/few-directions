/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.ShadePiece

/-!
# Adding over the two rank intervals
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Shelves

open Wiring Wiring.Sectors Rank.Projection Angles Observers CapMarks
open _root_.Directions.BandGap.Lift.Duo
variable {Q T X Y A A₁ A₂ : Finset ℂ} {r : ℤ} {J F m l w : ℕ}
variable {P U V : Finset ℂ} {C H R L M B S K D q n i j t t₁ t₂ a b k : ℕ}
  {x y z u v : ℂ} {up : Bool} {e : ℂ × ℂ} {E : Finset (ℂ × ℂ)}


variable {W : Finset (ℂ × ℂ)} {Z : Finset (ℕ × ℕ)}

theorem sum_hits (g : ℂ × ℂ → ℕ × ℕ) :
    ∑ d ∈ Z, ((E.filter fun e => g e = d) ∩ W).card ≤ (E ∩ W).card := by
  calc
    _ = ∑ d ∈ Z, ((E ∩ W).filter fun e => g e = d).card := by
      apply sum_congr rfl
      intro d _
      congr 1
      ext e
      simp only [mem_inter,mem_filter]
      tauto
    _ ≤ _ := by rw [sum_card_fiberwise_eq_card_filter];exact card_filter_le ..

def cost (m J : ℕ) := (bins m J).card^2*(20102*J)

def weight (P : Finset ℂ) (E : Finset (ℂ × ℂ)) (f : Finset ℂ → Finset (ℂ × ℂ)) :=
  ∑ Q ∈ P.powerset, (E ∩ f Q).card

theorem seen_total (hc : Rank.Projection.Clean P) (hf : Full P X) (hj : 0 < J)
    (hw : Within P U i r m) (hE : E ⊆ (U ∩ X) ×ˢ (U ∩ X)) :
    P.powerset.card*E.card ≤ P.powerset.card*cost m J +
      2^(2*J)*weight P E (fun Q => seen Q X J) := by
  let Z := bins m J ×ˢ bins m J
  let g := labels P i r J
  let W := fun d => E.filter fun e => g e = d
  have h₀ (e) (h : e ∈ E) : g e ∈ Z := by
    obtain ⟨hx,hy⟩ := mem_product.mp (hE h)
    exact mem_product.mpr
      ⟨hw.limit (mem_inter.mp hx).1 J,hw.limit (mem_inter.mp hy).1 J⟩
  have hs : ∑ d ∈ Z, (W d).card = E.card := by
    unfold W
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem h₀]
  have hh (d : ℕ × ℕ) (_ : d ∈ Z) :
      P.powerset.card*(W d).card ≤ P.powerset.card*(20102*J) +
        2^(2*J)*∑ Q ∈ P.powerset, (W d ∩ seen Q X J).card := by
    apply seen_piece (i:=i) (r₁:=r+↑(d.1*J)) (r₂:=r+↑(d.2*J)) hc hf hj
    intro e he
    obtain ⟨he,hg⟩ := mem_filter.mp he
    obtain ⟨hx,hy⟩ := mem_product.mp (hE he)
    obtain ⟨hx,hx'⟩ := mem_inter.mp hx
    obtain ⟨hy,hy'⟩ := mem_inter.mp hy
    exact mem_product.mpr ⟨mem_inter.mpr ⟨hw.locate hx hj (congrArg Prod.fst hg),hx'⟩,
      mem_inter.mpr ⟨hw.locate hy hj (congrArg Prod.snd hg),hy'⟩⟩
  have he := sum_le_sum hh
  rw [←mul_sum,hs,sum_add_distrib,sum_const,smul_eq_mul,←mul_sum,sum_comm] at he
  refine he.trans (Nat.add_le_add (le_of_eq ?_) (Nat.mul_le_mul_left _ ?_))
  · unfold Z cost
    rw [card_product]
    ring
  exact sum_le_sum fun _ _ => sum_hits g

theorem weight_eq (P : Finset ℂ) (E : Finset (ℂ × ℂ)) (f : Finset ℂ → Finset (ℂ × ℂ)) :
    weight P E f = ∑ e ∈ E, (P.powerset.filter fun Q => e ∈ f Q).card := by
  have hh (Q : Finset ℂ) : E ∩ f Q = E.filter fun e => e ∈ f Q := by
    ext e;simp
  simp only [weight,hh,card_filter]
  rw [sum_comm]

end Directions.BandGap.Lift.Shelves
