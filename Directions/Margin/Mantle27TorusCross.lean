module

public import Directions.Margin.Mantle27TorusHalves

/-!
# Paired sign exceptions in a single imaginary coset
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Frame

variable {A : Frame} {S T : Finset (ℂ × ℂ)} {h : ℕ}

theorem signed_cross (hr : A.r = 0) (hp : A.R = twin)
    (hh : 0 < h)
    (hS : ∀ p ∈ S, A.F.Holds p.1 p.2)
    (hT : ∀ p ∈ T, A.F.Holds p.1 p.2)
    (h₁ : ∀ p ∈ S, p.1^(2*h) = 1 ∧ p.2^(2*h) = 1)
    (h₂ : ∀ p ∈ T, p.1^(2*h) = -1 ∧ p.2^(2*h) = -1) :
    T.card ≤ 8 ∧ (8 < S.card → ∀ p ∈ T, A.F.Holds (-p.1) (-p.2)) := by
  obtain ⟨G,hv,hg,hs⟩ := twin_halves hr hp hh
  have hg₁ (p) (h : p ∈ S) : G.Holds A.r p.1 p.2 := by
    simpa only [one_mul] using hg p.1 p.2 1 (.inl rfl) (h₁ p h).1 (h₁ p h).2 (hS p h)
  have hg₂ (p) (h : p ∈ T) : G.Holds A.r (-p.1) (-p.2) := by
    simpa only [neg_one_mul] using hg p.1 p.2 (-1) (.inr rfl) (h₂ p h).1 (h₂ p h).2 (hT p h)
  have hy₁ (p) (hp : p ∈ S) : p.2 ≠ 0 := by
    intro h₀
    have := (h₁ p hp).2
    rw [h₀,zero_pow (by omega : 2*h ≠ 0)] at this
    exact zero_ne_one this
  have hy₂ (p) (hp : p ∈ T) : p.2 ≠ 0 := by
    intro h₀
    have := (h₂ p hp).2
    rw [h₀,zero_pow (by omega : 2*h ≠ 0)] at this
    norm_num at this
  refine ⟨hs _ hT hy₂ hg₂,?_⟩
  intro hc p ht
  have hprice : A.price = 8 := by rw [price,hp,twin_degree]
  exact (linear hv (twin_nonsplit hr hp) hS hy₁ (by omega) hg₁).implies (hg₂ p ht)

def oppositePair (p : ℂ × ℂ) := (-p.1,-p.2)

theorem opposite_bound (hr : A.r = 0) (hp : A.R = twin)
    (he : ∀ p ∈ T, A.F.Holds p.1 p.2)
    (hg : ∀ p ∈ T, A.F.Holds (-p.1) (-p.2))
    (hy : ∀ p ∈ T, p.2 ≠ 0)
    (hn : ∀ p ∈ T, ∀ q ∈ T, p.2 ≠ -q.2) : T.card ≤ 4 := by
  have hu : A.R.eval 0 ≠ 0 := by rw [hp]; exact twin_zero_ne
  have hv : A.base.U = C A.F.d*twin := by rw [base,hp]
  let U := T ∪ T.image oppositePair
  have hsub (p) (h : p ∈ U) :
      A.F.Holds p.1 p.2 ∧ A.base.Holds A.r (-p.1) (-p.2) ∧ p.2 ≠ 0 := by
    rw [base_iff]
    rcases mem_union.mp h with h|h
    · exact ⟨he p h,hg p h,hy p h⟩
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    simp only [oppositePair,neg_neg,neg_ne_zero]
    exact ⟨hg q hq,he q hq,hy q hq⟩
  have hc : U.card ≤ 8 :=
    twin_eight hr hp (base_valid hu) (base_zero hu) A.F.hd hv
      (fun p h => (hsub p h).1) (fun p h => (hsub p h).2.2)
      (fun p h => (hsub p h).2.1)
  have hi : Function.Injective oppositePair := by
    intro p q
    simp only [oppositePair,Prod.mk.injEq,neg_inj]
    exact fun h => Prod.ext h.1 h.2
  have hd : Disjoint T (T.image oppositePair) := by
    apply disjoint_left.mpr
    intro p hp h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact hn _ hp q hq rfl
  unfold U at hc
  rw [card_union_of_disjoint hd,card_image_of_injective _ hi] at hc
  omega

end Frame

end Directions.Biquad
