module

public import Directions.Conic.JetProbe

/-!
# Every realized direction misses at most twice the deficit
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Jet

open scoped Classical
open Wiring Corners Polynomial
variable {P A B V U : Finset ℂ} {x y z p q a b c : ℂ} {t u d h : ℝ}
  {m n k i j l r s : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}

def vacancy (P : Finset ℂ) (t : ℝ) := P.filter fun x => t∈holes P x

theorem vacant_level (hp : Regular P) (hx : x∈vacancy P t) (hy : y∈P)
    (he : (track x).eval t = (track y).eval t) : x=y := by
  obtain ⟨hx,hh⟩ := mem_filter.mp hx
  by_contra! hn
  have ht := (collision (hp.re_ne hx hy hn)).mp he
  exact (mem_sdiff.mp hh).2 (ht ▸ ray_mem hy hn)

theorem column (hp : Regular P) (ht : t∈slopeSet P) :
    (vacancy P t).card ≤ 2*deficit P := by
  obtain ⟨B,hb,h⟩ := envelope hp (J:=C t) (by simp) (natDegree_X (R:=ℝ)).le
  have he (x : ℂ) (hx : x∈P) : B.eval ((track x).eval t)=0 ↔ t∈holes P x := by
    have he' := h x hx ((track x).eval t) (by simp)
    rw [he',eval_C,sq_eq_zero_iff,weight_root hp hx]
  by_contra! hn
  let f := fun x => (track x).eval t
  have hi : Set.InjOn f ↑(vacancy P t) :=
    fun _ hx _ hy h => vacant_level hp hx (mem_filter.mp hy).1 h
  have hd : B.natDegree < ((vacancy P t).image f).card := by
    rw [card_image_of_injOn hi]
    omega
  have hz : B=0 := by
    apply zero_test hd
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact (he x (mem_filter.mp hx).1).mpr (mem_filter.mp hx).2
  obtain ⟨a,ha,heq⟩ := mem_image.mp ht
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_codes.mp ha
  have hm : t∈holes P y := (he y hy).mp (by simp [hz])
  exact (mem_sdiff.mp hm).2 (heq ▸ ray_mem (x:=y) hx hne.symm)

end Jet

end Directions
