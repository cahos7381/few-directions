/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Asymmetric.LowSizes
public import Critical31.Fan.FanEnd
public import Atlas31.Asymmetric.LowAsymDouble
public import Atlas31.Asymmetric.LowAsymSingle
public import Critical31.Mixed.MixedShape

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ScaledFan

open ShortAsym Complex
variable {P S : Finset ℂ} (C : ScaledFan P) {i j : ℤ} {a : ℝ}

def AtStart (i : ℤ) := C.front i=1 ∧ C.back i=C.T

def Reaches (x : ℂ) := x ∈ P ∧ (-C.T) • x ∈ P

theorem at_start (ht : 1<C.T) (f : ℤ → Prop) (hf : ∀ i, f i → f (i+C.s))
    (he : ∃ i, f i) : ∃ i, C.AtStart i ∧ f i := by
  obtain ⟨i,hi⟩ := he
  rcases C.orient i with hh|⟨h₁,h₂⟩
  · exact ⟨i,hh,hi⟩
  have ho : Odd (i+C.s-i) := by
    obtain ⟨k,hk⟩ := C.odd ht
    exact ⟨k,by omega⟩
  obtain ⟨h₃,h₄⟩ := C.swap ho
  exact ⟨i+C.s,⟨h₃.trans h₂,h₄.trans h₁⟩,hf i hi⟩

theorem any_start (ht : 1<C.T) : ∃ i, C.AtStart i := by
  obtain ⟨i,hi,_⟩ := C.at_start ht (fun _ => True) (by simp) ⟨0,trivial⟩
  exact ⟨i,hi⟩

theorem even_reaches (hi : C.AtStart i) (he : Even (j-i)) (ha : a ∈ C.A j) :
    C.Reaches (a • C.p j) := by
  obtain ⟨hf,hb⟩ := C.same he
  have hp := C.front_mem ha
  have hn := C.back_mem ha
  rw [hf,hi.1,one_smul] at hp
  rw [hb,hi.2] at hn
  exact ⟨hp,by rwa [neg_smul]⟩

theorem odd_reaches (hi : C.AtStart i) (ho : Odd (j-i)) (ha : a ∈ C.A j) :
    C.Reaches (a • (-C.p j)) := by
  obtain ⟨hf,hb⟩ := C.swap ho
  have hp := C.front_mem ha
  have hn := C.back_mem ha
  rw [hf,hi.2] at hp
  rw [hb,hi.1,one_smul] at hn
  rw [smul_neg]
  exact ⟨hn,by rwa [smul_neg,neg_smul,neg_neg]⟩

theorem first_reaches (hi : C.AtStart i) : C.Reaches (C.p i) := by
  simpa only [one_smul] using C.even_reaches hi (by rw [Int.even_iff];omega) (C.A_one i)

theorem next_reaches (hi : C.AtStart i) : C.Reaches (-C.p (i+1)) := by
  simpa only [one_smul] using C.odd_reaches hi (by rw [Int.odd_iff];omega) (C.A_one (i+1))

theorem third_reaches (hi : C.AtStart i) : C.Reaches (C.p (i+2)) := by
  simpa only [one_smul] using C.even_reaches hi (by rw [Int.even_iff];omega) (C.A_one (i+2))

theorem chart (i : ℤ) :
    ∃ L : ℂ ≃ₗ[ℝ] ℂ, L 1 = C.p i ∧ L I = C.p (i+1) := by
  let x := C.p i
  let y := C.p (i+1)
  have hd : x.re*y.im-y.re*x.im ≠ 0 := by
    rw [mul_comm y.re]
    exact (C.indexed.adj_pos i).ne'
  let F := changeAxes x.re y.re x.im y.im 0 0 hd
  have hf (z : ℂ) : F z = z.re • x + z.im • y := by
    apply Complex.ext <;> simp [F] <;> ring
  have hh (z : ℂ) : F.linear z = F z := by
    simpa [hf] using (affine_sub F z 0).symm
  exact ⟨F.linear,by rw [hh,hf]; simp [x],by rw [hh,hf]; simp [y]⟩

theorem in_list (L : ℂ ≃ₗ[ℝ] ℂ) (hS : S ∈ asymmetric) (hc : P.card ≤ S.card)
    (hm : ∀ x ∈ S, L x ∈ P) : AsymmetricModels P := by
  refine ⟨S,hS,L.symm.toAffineEquiv,?_⟩
  symm
  apply eq_of_subset_of_card_le
  · intro x hx
    exact mem_image.mpr ⟨L x,hm x hx,L.symm_apply_apply _⟩
  exact card_image_le.trans hc

theorem arms_listed (L : ℂ ≃ₗ[ℝ] ℂ) (hS : arms C.T S ∈ asymmetric)
    (hc : P.card ≤ (arms C.T S).card) (hm : ∀ x ∈ S, C.Reaches (L x)) :
    AsymmetricModels P := by
  apply in_list L hS hc
  intro z hz
  rcases mem_arms.mp hz with rfl|hs|⟨x,hx,rfl⟩
  · rw [map_zero]; exact C.bal.mem
  · exact (hm z hs).1
  rw [map_smul]
  exact (hm x hx).2

theorem single_card (hd : ∀ i, C.indexed.d i = 1) : P.card=2*C.s+1 := by
  rw [C.total,IndexedSpokes.weight]
  simp [hd]
  rfl

theorem three_card (hs : C.s=3) (i : ℤ) :
    P.card=2*(C.indexed.d i + C.indexed.d (i+1) + C.indexed.d (i+2))+1 := by
  have hs' : C.indexed.s=3 := hs
  rw [C.total,←C.indexed.mass_weight i,IndexedSpokes.mass,hs',sum_range_succ,sum_range_succ,
    sum_range_succ,sum_range_zero,zero_add,Nat.cast_zero,add_zero,Nat.cast_one,Nat.cast_ofNat]

end ScaledFan

end Directions.Critical
