module

public import Directions.Conic.FormSeparate

/-!
# Three intervals of labels contributed by the two runs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


def tile (g c : ℂ) (l : ℕ) := (arc g l).image (c*·)

theorem mem_tile : x∈tile g c l ↔ ∃ j<l, c*g^j=x := by
  simp [tile,Phase.arc,image_image,Function.comp_def]

theorem tile_size (hd : Distinct g k) (hg : g≠0) (hc : c≠0) (hl : l≤k) :
    (tile g c l).card=l := by
  rw [tile,card_image_of_injective _ (mul_right_injective₀ hc),hd.card hg hl]

def innerRun (g c : ℂ) (p : ℕ) := tile g (c^2*g) (2*p-3)

theorem mem_innerRun : x∈innerRun g c p ↔ ∃ i, 1 ≤ i ∧ i≤2*p-3 ∧ c^2*g^i=x := by
  rw [innerRun,mem_tile]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i+1,by omega,by omega,by rw [pow_succ' g i,mul_assoc]⟩
  rintro ⟨i,hi,hj,rfl⟩
  exact ⟨i-1,by omega,by rw [mul_assoc,←pow_succ',Nat.sub_add_cancel hi]⟩

theorem mem_first : x∈innerRun g 1 p ↔ ∃ i, 1 ≤ i ∧ i≤2*p-3 ∧ g^i=x := by
  simp only [mem_innerRun,one_pow,one_mul]

theorem inner_sum (hp : 2≤p) (hi : 1 ≤ i) (hl : i≤2*p-3) :
    ∃ j<p, ∃ k<p, j≠k ∧ j+k=i := by
  refine ⟨min i (p-1),by omega,i-min i (p-1),by omega,by omega,by omega⟩

theorem middle_sum (hp : 0<p) (hq : 0<q) (hl : i<p+q-1) : ∃ j<p, ∃ k<q, j+k=i := by
  exact ⟨min i (p-1),by omega,i-min i (p-1),by omega,by omega⟩

theorem inner_label (hA : UnitSet A) (hp : 2≤p) (hs : ∀ i<p, c*g^i∈A)
    (hf : (arc g p).card=p) (hc : c≠0) : innerRun g c p⊆products A := by
  intro x hx
  obtain ⟨i,hi,hl,rfl⟩ := mem_innerRun.mp hx
  obtain ⟨j,hj,k,hk,he,rfl⟩ := inner_sum hp hi hl
  exact (mem_products hA).mpr ⟨_,hs j hj,_,hs k hk,
    fun h => he (full_arc hf hj hk (mul_left_cancel₀ hc h)),by
      rw [mul_mul_mul_comm,pow_two,pow_add]⟩

end Turn.Shapes

end Directions
