module

public import Addenda.Counting.Corona28Parity

/-!
# Two base cases for the sign theorem

Near half density every square occurs. In a generating progression
shorter than a half turn, all the squares of the terms are distinct.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona.Parity

open Phase Signed TwoAtom

variable {U H A B S T : Finset ℂˣ} {χ ψ : ℂˣ → ℂ} {f : ℂˣ →* ℂˣ} {u v x y : ℂˣ}

theorem squares_bound (U : Finset ℂˣ) : U.card≤2*(Signed.diagonal U).card := by
  have hm : Set.MapsTo (fun x : ℂˣ => x*x) ↑U ↑(Signed.diagonal U) :=
    fun _ hx => mem_image_of_mem _ hx
  rw [card_eq_sum_card_fiberwise hm,mul_comm,←smul_eq_mul,←sum_const]
  refine sum_le_sum ?_
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  have hs : (U.filter (fun y => y*y=x*x)) ⊆ {x,(-1:ℂˣ)*x} := by
    intro y hy
    rw [mem_insert,mem_singleton]
    exact Phase.sign.roots _ _ (mem_filter.mp hy).2
  exact (card_le_card hs).trans (by simp)

theorem half_square (hu : IsFiniteSubgroup U) (ha : A⊆U) (hc : U.card≤2*A.card) :
    Signed.diagonal U ⊆ A*A := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  by_contra hn
  have hx' : x∉A := fun h => hn (mul_mem_mul h h)
  have hd : Disjoint A (translate (x*x) A⁻¹) := by
    rw [disjoint_left]
    intro y hy hy'
    obtain ⟨z,hz,rfl⟩ := mem_translate_iff.mp hy'
    obtain ⟨v,hv,rfl⟩ := mem_inv.mp hz
    apply hn
    simpa using mul_mem_mul hy hv
  have hs : A ∪ translate (x*x) A⁻¹ ⊆ U.erase x := by
    refine union_subset (fun _ hy => mem_erase.mpr ⟨ne_of_mem_of_not_mem hy hx',ha hy⟩) ?_
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_translate_iff.mp hy
    obtain ⟨v,hv,rfl⟩ := mem_inv.mp hz
    refine mem_erase.mpr ⟨?_,hu.mul_mem (hu.mul_mem hx hx) (hu.inv_mem (ha hv))⟩
    intro he
    have h : x=v := mul_left_cancel (show x*x=x*v by exact (mul_inv_eq_iff_eq_mul.mp he))
    exact hx' (h ▸ hv)
  have hh := card_le_card hs
  rw [card_union_of_disjoint hd,card_translate,card_inv,card_erase_of_mem hx] at hh
  have := card_pos.mpr hu.nonempty
  omega

theorem interval_squares (hu : IsFiniteSubgroup U) (ha : A⊆U) (h₁ : 1∈A)
    (h₂ : 2≤A.card) (hh : 2*A.card<U.card) (hm : (A*A).card<2*A.card)
    (he : Expands U A) : (Signed.diagonal A).card=A.card := by
  have hv : Valid U A A := ⟨h₂,ha,by omega⟩
  obtain ⟨d,hd,hg,u,_,hp⟩ := TwoAtom.interval hu ha h₁ hv (by omega) he
  apply card_image_of_injOn
  intro x hx y hy hxy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (hp.symm ▸ hx : x∈(range A.card).image (fun i => d^i*u))
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (hp.symm ▸ hy : y∈(range A.card).image (fun i => d^i*u))
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  dsimp only at hxy
  rw [mul_mul_mul_comm (d^i) u,mul_mul_mul_comm (d^j) u,←pow_add,←pow_add] at hxy
  have hij : i+i=j+j := TwoAtom.power_injective hu hd hg (mem_range.mpr (by omega))
    (mem_range.mpr (by omega)) (mul_right_cancel hxy)
  rw [show i=j by omega]

theorem odd_strict {a b:ℕ} (ho : Odd a) (hh : a≤2*b) : a<2*b := by
  obtain ⟨k,hk⟩ := ho
  omega

theorem small_base (hu : IsFiniteSubgroup U) (ha : A⊆U) (h₁ : 1∈A)
    (hm : (A*A).card<2*A.card) (ho : Odd (A*A).card)
    (hc : Tone U χ) (he : Expands U A) : Majority χ (A*A) := by
  have hs : Signed.diagonal A ⊆ plus χ (A*A) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mul_mem_mul hx hx,hc.square (ha hx)⟩
  by_cases h₂ : 2≤A.card
  · by_cases hh : 2*A.card<U.card
    · have h₃ := card_le_card hs
      rw [interval_squares hu ha h₁ h₂ hh hm he] at h₃
      unfold Majority
      omega
    have hs' : Signed.diagonal U ⊆ plus χ (A*A) := by
      intro z hz
      refine mem_filter.mpr ⟨half_square hu ha (le_of_not_gt hh) hz,?_⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact hc.square hx
    exact odd_strict ho ((card_le_card (prod_sub hu ha ha)).trans
      ((squares_bound U).trans (Nat.mul_le_mul_left _ (card_le_card hs'))))
  have hn : (Signed.diagonal A).Nonempty := ⟨_,mem_image_of_mem _ h₁⟩
  have := card_pos.mpr (hn.mono hs)
  unfold Majority
  omega

end Directions.Corona.Parity
