/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalShift

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Clean ranks and comparisons of composed maps. -/

variable {A B E F G U V W D : Finset ℝ} {a b c x y z u v w : ℝ}
  {i j k n m r : ℕ} {f g : ℝ → ℝ}

variable {S : Finset (ℝ → ℝ)}

theorem holes_sub (A : Finset ℝ) (f : ℝ → ℝ) : holes A f ⊆ A :=
  union_subset (filter_subset ..) sdiff_subset

theorem Almost.relax (h : Almost A k f) (hk : k ≤ n) : Almost A n f :=
  ⟨h.mono,h.few.trans hk⟩

theorem clear_pair (ha : 10000 ≤ A.card) (hs : S.card ≤ 5) (hf : ∀ f ∈ S, Almost A 9 f) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ (∀ f ∈ S, Clear A f x) ∧ (∀ f ∈ S, Clear A f y) := by
  let bad := S.biUnion (holes A)
  let near := fun b => A.filter fun y => |(idx A y:ℤ) - (idx A b:ℤ)| ≤ 20
  have hb : bad.card ≤ 5 * 18 :=
    (card_biUnion_le_card_mul _ _ 18 (fun f h => (hf f h).holes_card)).trans (Nat.mul_le_mul_right _ hs)
  have hc : (bad.biUnion near).card ≤ 5 * 18 * 41 :=
    (card_biUnion_le_card_mul _ _ 41 (fun b _ => card_near A b 20)).trans (Nat.mul_le_mul_right _ hb)
  have hd : 1 < (A \ bad.biUnion near).card := by
    have he := card_sdiff_add_card A (bad.biUnion near)
    have hh := card_le_card (subset_union_left (s₁:=A) (s₂:=bad.biUnion near))
    omega
  have good {x : ℝ} (hx : x ∈ A \ bad.biUnion near) (f : ℝ → ℝ) (h : f ∈ S) : Clear A f x := by
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
    intro b hb
    rw [abs_sub_comm]
    by_contra! he
    exact hn (mem_biUnion.mpr ⟨b,mem_biUnion.mpr ⟨f,h,hb⟩,mem_filter.mpr ⟨ha,he⟩⟩)
  obtain ⟨x,hx,y,hy,h⟩ := one_lt_card.mp hd
  exact ⟨x,(mem_sdiff.mp hx).1,y,(mem_sdiff.mp hy).1,h,good hx,good hy⟩

namespace Clear

theorem apply_near (h : Clear A f x) (hy : y ∈ A)
    (he : |(idx A y:ℤ) - (idx A x:ℤ)| ≤ 20) : f y ∈ A := by
  by_contra hh
  exact he.not_gt (h y (mem_union_left _ (mem_filter.mpr ⟨hy,hh⟩)))

theorem apply (h : Clear A f x) (hx : x ∈ A) : f x ∈ A :=
  h.apply_near hx (by simp)

theorem same (h : Clear A f x) (hb : B ⊆ holes A f) (hy : y ∈ A) (hz : z ∈ A)
    (hey : |(idx A y:ℤ) - (idx A x:ℤ)| ≤ 20)
    (hez : |(idx A z:ℤ) - (idx A x:ℤ)| ≤ 20) : idx B y = idx B z := by
  apply congrArg card
  apply filter_congr
  intro w hw
  have h₁ := h w (hb hw)
  have h₂ := holes_sub A f (hb hw)
  rw [←idx_iff h₂ hy,←idx_iff h₂ hz]
  rw [lt_abs] at h₁
  rw [abs_le] at hey hez
  omega

theorem stable (h : Clear A f x) (hx : x ∈ A) (hf : Almost A 9 f)
    (hy : y ∈ A) (he : |(idx A y:ℤ) - (idx A x:ℤ)| ≤ 9) :
    f y ∈ A ∧ shift A f y = shift A f x := by
  have he' : |(idx A y:ℤ) - (idx A x:ℤ)| ≤ 20 := by omega
  have ho := h.apply_near hy he'
  refine ⟨ho,?_⟩
  rw [hf.balance,hf.balance,
      h.same (B:=missed A f) subset_union_left hy hx he' (by simp),
      h.same (B:=unused A f) subset_union_right ho (h.apply hx)]
  · have := hf.bounded y
    unfold shift at this
    rw [abs_le] at this he ⊢
    omega
  have := hf.bounded x
  unfold shift at this
  omega

theorem compose (h : Clear A f x) (hx : x ∈ A) (hf : Almost A 9 f)
    (h' : Clear A g x) (hg : Almost A 9 g) :
    f (g x) ∈ A ∧ (idx A (f (g x)):ℤ) = idx A x + shift A f x + shift A g x := by
  obtain ⟨hm,he⟩ := h.stable hx hf (h'.apply hx) (hg.bounded x)
  refine ⟨hm,?_⟩
  unfold shift at *
  omega

theorem commute (h : Clear A f x) (hx : x ∈ A) (hf : Almost A 9 f)
    (h' : Clear A g x) (hg : Almost A 9 g) : f (g x) = g (f x) := by
  obtain ⟨hm,he⟩ := h.compose hx hf h' hg
  obtain ⟨hn,hh⟩ := h'.compose hx hg h hf
  exact idx_inj hm hn (by omega)

end Clear

theorem commute_at (ha : 10000 ≤ A.card) (hf : Almost A 9 f) (hg : Almost A 9 g) :
    ∃ x ∈ A, f (g x) = g (f x) := by
  have hc : ({f,g} : Finset (ℝ → ℝ)).card ≤ 5 := by
    have := card_insert_le f ({g} : Finset (ℝ → ℝ))
    rw [card_singleton] at this
    omega
  obtain ⟨x,hx,_,_,_,h,_⟩ := clear_pair ha hc (by simp [hf,hg])
  exact ⟨x,hx,(h f (by simp)).commute hx hf (h g (by simp)) hg⟩

end Directions.Critical
