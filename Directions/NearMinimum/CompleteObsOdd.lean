module

public import Directions.NearMinimum.CompleteObsDensity

/-!
# Deleting a vertex without losing a single recorded triple
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace RimRows

open Views.Spread LinearBound CompleteViews
open scoped Classical

variable {P A B X Y S : Finset ℂ} {a b : Tri} {x y z p q u v w : ℂ}
    {I J : Finset ℕ} {T : ℕ → Tri} {i j n m r h D H L N Q C k t s d g : ℕ}
namespace Rows
variable (rows : Rows h I T)
include rows

theorem avoid_opposite (ha : ∀ i ∈ I, Disjoint (T i).pts {x}) (hj : j ∈ I) :
    -x ∉ (T j).pts := by
  intro h
  obtain ⟨u,v,_,_,ht⟩ := rows.orbit
  obtain ⟨i,hi,he⟩ := mem_image.mp (rows.signs _
    (show (T j).a ∈ CompleteViews.roots I T from mem_image_of_mem _ hj))
  change (T i).a = -(T j).a at he
  apply disjoint_left.mp (ha i hi) _ (mem_singleton_self x)
  simp only [Tri.pts,mem_insert,mem_singleton,(ht j hj).1,(ht j hj).2] at h
  simp only [Tri.pts,mem_insert,mem_singleton,(ht i hi).1,(ht i hi).2,he,mul_neg]
  simpa only [neg_eq_iff_eq_neg] using h

theorem erase (ha : ∀ i ∈ I, Disjoint (T i).pts {x}) (hp : Built P h t)
    (hx : x ∈ poly h) : colors (P.erase x) I T = colors P I T := by
  apply Subset.antisymm
  · intro w hw
    obtain ⟨e,he,rfl⟩ := mem_image.mp hw
    obtain ⟨hi,hz,hn⟩ := at_row.mp he
    exact in_colors hi (mem_erase.mp hz).2 hn
  intro w hw
  obtain ⟨⟨i,z⟩,he,rfl⟩ := mem_image.mp hw
  obtain ⟨hi,hz,hn⟩ := at_row.mp he
  by_cases he : z=x
  · subst z
    have hx' : -x ∈ P.erase x := mem_erase.mpr ⟨fun h =>
      unit_ne (roots_unit rows.pos hx) (neg_eq_self.mp h),hp.symm _ (hp.sub hx)⟩
    obtain ⟨j,hj,he⟩ := rows.negative hi (-x)
    rw [neg_neg] at he
    change ink (T i) x ∈ _
    rw [he]
    exact in_colors hj hx' (rows.avoid_opposite ha hj)
  exact in_colors hi (mem_erase.mpr ⟨he,hz⟩) hn

theorem erased (ha : ∀ i ∈ I, Disjoint (T i).pts {x})
    (hp : Built P h t) : Config (P.erase x) I T where
  gen := hp.gen.mono (erase_subset ..)
  proper i hi := by
    have hm (z) (hz : z ∈ (T i).pts) : z ∈ P.erase x :=
      mem_erase.mpr ⟨fun he => disjoint_left.mp (ha i hi) hz (mem_singleton.mpr he),
        hp.sub (Tri.mem (rows.proper i hi) hz)⟩
    exact ⟨hm _ (by simp [Tri.pts]),hm _ (by simp [Tri.pts]),hm _ (by simp [Tri.pts]),
      (rows.proper _ hi).2.2.2⟩
  unique _ hi _ hj he := rows.injective hi hj (congrArg Tri.a he)

end Rows

theorem odd_exact (hh : 7 ≤ h) (he : Even h) (hk : 2*k+6 ≤ h)
    (hr₀ : r+6 ≤ h) (hs : Even r) (h₁ : 7 ≤ r) :
    ∃ P A I T, Exact P A (h-1+2*k) (2*k) ((k+1)*h+k^2) ∧
      Config P I T ∧ I.card=r ∧ (data P I T).card=h+k*r := by
  have h₀ : 0<h := by omega
  obtain ⟨t,ht⟩ := (show Even h from he)
  have ht' : 0 < t := by omega
  obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card
    (show (poly t).card < (poly h).card by rw [card_roots h₀,card_roots ht'];omega)
  have hr : poly t ⊆ (poly h).erase x := by
    intro y hy
    refine mem_erase.mpr ⟨fun h => hx' (h ▸ hy),?_⟩
    rw [mem_roots ht'] at hy
    rw [mem_roots h₀,ht,pow_add,hy,one_mul]
  obtain ⟨I,T,rows,hi,ha⟩ := choose_avoiding (B:={x}) hh he (by simpa using hr₀) hs h₁
  obtain ⟨P,hP,hc⟩ := rows.model hh he k
  have h₁ := card_erase_add_one hx
  rw [card_roots h₀] at h₁
  have h₂ := card_erase_add_one (hP.sub hx)
  rw [hP.size] at h₂
  refine ⟨P.erase x,(poly h).erase x,I,T,exact_of_polygon (erase_subset_erase x hP.sub)
    (hP.gen.mono (erase_subset ..)) (by omega) ?_ (by omega) (by omega) (by omega : 3 ≤ t) hr
    (fun _ hy => roots_unit h₀ (mem_erase.mp hy).2) ?_,rows.erased ha hP,hi,?_⟩
  · rw [card_lines,hP.erase (by omega) hx,←card_lines,hP.dirs]
  · intro y hy hn
    obtain ⟨hn',hy⟩ := mem_erase.mp hy
    exact hP.disk _ hy (fun h => hn (mem_erase.mpr ⟨hn',h⟩))
  rw [size,rows.erase ha hP hx,hc,hi]

end RimRows

end Directions
