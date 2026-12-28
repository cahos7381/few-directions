module

public import Directions.Occupancy.Monotone

/-!
# Applying the grid bound to a family of algebraic relations

The index may be any type. Each index has to supply a certificate of many
samples on a common grid, three-point uniqueness, and a monotone subset.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Grid

variable {ι α : Type*} {R : ι → Pt → Prop} {I : Finset ι}
variable {X Y : Finset ℝ} {K s : ℕ} {i : ι}

/-- The curve associated to i has at least n samples in X × Y. -/
def Hits (r : Pt → Prop) (X Y : Finset ℝ) (n : ℕ) : Prop :=
  ∃ S : Finset Pt, S ⊆ X ×ˢ Y ∧ n ≤ S.card ∧ ∀ p ∈ S, r p

theorem hits_of_injection {r : Pt → Prop} {D : Finset α} {f : α → Pt} {n : ℕ}
    (hn : n ≤ D.card) (hf : ∀ t ∈ D, f t ∈ X ×ˢ Y) (hr : ∀ t ∈ D, r (f t))
    (hi : Set.InjOn f ↑D) : Hits r X Y n := by
  refine ⟨D.image f, image_subset_iff.mpr hf, by rwa [card_image_of_injOn hi], ?_⟩
  intro p hp
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
  exact hr _ ht

def DeterminedByThree (R : ι → Pt → Prop) (I : Finset ι) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, ∀ p q r : Pt, p ≠ q → p ≠ r → q ≠ r →
    R i p → R i q → R i r → R j p → R j q → R j r → i = j

def Orderable (r : Pt → Prop) : Prop :=
  ∀ S : Finset Pt, (∀ p ∈ S, r p) → ∃ T ⊆ S, S.card ≤ 16 * T.card ∧ Ordered T

theorem orderable_of_quadratic {r : Pt → Prop} {u v : Quad ℝ}
    (h : ∀ p, r p → QuadraticSample u v p) : Orderable r := by
  intro S hs
  obtain ⟨T, ht, hc, ho⟩ := Fraction.extract (S := S) (fun p hp => h p (hs p hp))
  exact ⟨T, ht, by omega, ho⟩

theorem family_bound (hK : 0 < K) (hs : 8 ≤ s)
    (hx : X.card ≤ K * s) (hy : Y.card ≤ K * s)
    (hh : ∀ i ∈ I, Hits (R i) X Y (32 * s))
    (ho : ∀ i ∈ I, Orderable (R i)) (hd : DeterminedByThree R I) :
    I.card ≤ constant K * s := by
  classical
  have hT : ∀ i ∈ I, ∃ T : Finset Pt, T ⊆ X ×ˢ Y ∧ Ordered T ∧
      2 * s ≤ T.card ∧ ∀ p ∈ T, R i p := by
    intro i hi
    obtain ⟨S, hS, hn, hr⟩ := hh i hi
    obtain ⟨T, ht, hc, hto⟩ := ho i hi S hr
    exact ⟨T, ht.trans hS, hto, by omega, fun _ he => hr _ (ht he)⟩
  choose! T hsub hord hsize hrel using hT
  apply linear_bound hK hs hx hy hsub hord hsize
  intro i hi j hj hne
  by_contra! h
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := two_lt_card.mp h
  exact hne (hd i hi j hj p q r hpq hpr hqr
    (hrel i hi _ (mem_inter.mp hp).1) (hrel i hi _ (mem_inter.mp hq).1)
    (hrel i hi _ (mem_inter.mp hr).1) (hrel j hj _ (mem_inter.mp hp).2)
    (hrel j hj _ (mem_inter.mp hq).2) (hrel j hj _ (mem_inter.mp hr).2))

end Grid
end Directions
