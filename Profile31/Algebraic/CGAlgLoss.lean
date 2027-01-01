/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Algebraic.CGAlgDraw

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Loss estimates for individual maps, unions and unrelated copies. -/

namespace ComplexGap

namespace Algebraic

namespace Block

variable {S : Finset Chart} {n : ℕ} (H : Block S n) {z : Chart} {u : ℂ}

def loss (t : ℂ) (z : Chart) (u : ℂ) :=
  (H.B.image (fun x => act z (H.draw t u x))) \ H.copy t

theorem loss_good (t : ℂ) (hz : z∈S) (hv : z.1*u∈H.U) :
    n * (H.loss t z u).card ≤ H.B.card := by
  let v := z.1*u
  let E := H.B.image (· + (H.D*z.2/v)) \ H.B
  have hs : H.loss t z u ⊆ E.image (H.draw t v) := by
    intro y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [H.draw_act t x hv] at hn ⊢
    exact mem_image_of_mem _ (mem_sdiff.mpr
      ⟨mem_image_of_mem _ hx,fun hh => hn (H.mem hv hh)⟩)
  exact (Nat.mul_le_mul_left _ ((card_le_card hs).trans card_image_le)).trans
    (H.inner _ hz _ hv)

theorem loss_any (t : ℂ) (hz : z∈S) (u : ℂ) :
    n * (H.loss t z u).card ≤ H.B.card + if z.1*u∉H.U then n*H.B.card else 0 := by
  by_cases hv : z.1*u ∈ H.U
  · simpa only [hv,not_true_eq_false,ite_false,add_zero] using H.loss_good t hz hv
  rw [ite_eq_left hv]
  exact (Nat.mul_le_mul_left _ ((card_le_card sdiff_subset).trans card_image_le)).trans
    (Nat.le_add_left _ _)

theorem loss_sum (t : ℂ) (hz : z∈S) (hr : z.1≠0) :
    n * ((H.copy t).image (act z) \ H.copy t).card ≤ 2*H.size := by
  let I := H.U.filter (fun u => z.1*u∉H.U)
  have hi : n * I.card ≤ H.U.card := by
    have hs : I.image (z.1*·) ⊆ H.U.image (z.1*·) \ H.U := by
      intro y hy
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
      obtain ⟨hu,hv⟩ := mem_filter.mp hu
      exact mem_sdiff.mpr ⟨mem_image_of_mem _ hu,hv⟩
    rw [←card_image_of_injective I (mul_right_injective₀ hr)]
    exact (Nat.mul_le_mul_left _ (card_le_card hs)).trans (H.outer _ hz)
  have hs : (H.copy t).image (act z) \ H.copy t ⊆ H.U.biUnion (H.loss t z) := by
    intro y hy
    obtain ⟨hy,hv⟩ := mem_sdiff.mp hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    obtain ⟨⟨u,x⟩,hp,rfl⟩ := mem_image.mp hw
    obtain ⟨hu,hx⟩ := mem_product.mp hp
    exact mem_biUnion.mpr ⟨u,hu,mem_sdiff.mpr
      ⟨mem_image.mpr ⟨x,hx,rfl⟩,hv⟩⟩
  calc
    _ ≤ n * ∑ u∈H.U, (H.loss t z u).card :=
      Nat.mul_le_mul_left _ ((card_le_card hs).trans card_biUnion_le)
    _ = ∑ u∈H.U, n * (H.loss t z u).card := by rw [mul_sum]
    _ ≤ ∑ u∈H.U, (H.B.card + if z.1*u∉H.U then n*H.B.card else 0) :=
      sum_le_sum (fun u _ => H.loss_any t hz u)
    _ = H.U.card*H.B.card + (n*I.card)*H.B.card := by
      rw [sum_add_distrib,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
      unfold I
      ac_rfl
    _ ≤ H.size + H.size := Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
    _ = 2*H.size := (two_mul _).symm

theorem many (hr : ∀ z∈S, z.1≠0) (j : ℕ) :
    ∃ X : Finset ℂ, X.card = j*H.size ∧
      ∀ z∈S, n * (X.image (act z) \ X).card ≤ 2*X.card := by
  induction j with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨X,hx,h⟩ := ih
    obtain ⟨t,hdis,ht⟩ := H.fresh X
    refine ⟨H.copy t ∪ X,?_,?_⟩
    · rw [card_union_of_disjoint hdis,ht,hx,Nat.succ_mul,add_comm]
    intro z hz
    have hs : (H.copy t ∪ X).image (act z) \ (H.copy t ∪ X) ⊆
        ((H.copy t).image (act z) \ H.copy t) ∪ (X.image (act z) \ X) := by
      intro y hy
      obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
      rw [image_union] at hy
      rcases mem_union.mp hy with hy | hy
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hy,fun h' => hn (mem_union_left _ h')⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨hy,fun h' => hn (mem_union_right _ h')⟩)
    apply (Nat.mul_le_mul_left _ ((card_le_card hs).trans (card_union_le _ _))).trans
    rw [card_union_of_disjoint hdis,ht,mul_add,mul_add]
    exact Nat.add_le_add (H.loss_sum t hz (hr z hz)) (h z hz)

end Block

end Algebraic

end ComplexGap

end Directions.Critical
