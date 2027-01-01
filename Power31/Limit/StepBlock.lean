/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.AlgebraicRead

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

open MeasureTheory Topology Function Average

namespace Reversal

variable {p q : ℤ → ℤ} {i k : ℤ}

/-- Key order property of a column in a genuine finite slope sweep.
If a particle moves up, it passes all the ranks up to its new one. -/
theorem pass (hp : Bijective p) (hq : Bijective q)
    (hn : ∀ a, p a < 0 → q a = p a)
    (ht : ∀ {a b c}, a ≠ b → Flip p q a c → Flip p q b c → Flip p q a b)
    (h₁ : p i < p k) (h₂ : p k ≤ q i) : Flip p q i k := by
  have hi : 0 ≤ p i := by
    by_contra! h
    have := hn i h
    omega
  by_contra hf
  have h₃ : q i < q k := by
    rcases lt_or_gt_of_ne (hq.1.ne (ne_of_apply_ne p h₁.ne)) with h|h
    · exact h
    exact (hf (.inl ⟨h₁,h⟩)).elim
  let f := p ∘ invFun q
  have hg : ∀ a, q (invFun q a) = a := rightInverse_invFun hq.2
  have hm : (Ico (0:ℤ) (q i)).image f ⊆ (Ico (0:ℤ) (p k)).erase (p i) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨hb₀,hb₁⟩ := mem_Ico.mp hb
    let c := invFun q b
    have hc : q c = b := hg b
    have h₀ : 0 ≤ p c := by
      by_contra! hh
      have := hn c hh
      omega
    have hne : p c ≠ p i := hp.1.ne (ne_of_apply_ne q (hc.trans_lt hb₁).ne)
    refine mem_erase.mpr ⟨hne,mem_Ico.mpr ⟨h₀,?_⟩⟩
    change p c < p k
    rcases lt_or_gt_of_ne (hp.1.ne (ne_of_apply_ne q ((hc.trans_lt hb₁).trans h₃).ne)) with h|h
    · exact h
    exact (hf (ht (ne_of_apply_ne p h₁.ne)
      (.inl ⟨h₁.trans h,hc.trans_lt hb₁⟩) (.inl ⟨h,(hc.trans_lt hb₁).trans h₃⟩))).elim
  have hfi : Injective f := hp.1.comp (rightInverse_invFun hq.2).injective
  have hc := card_le_card hm
  rw [card_image_of_injective _ hfi,card_erase_of_mem (mem_Ico.mpr ⟨hi,h₁⟩),
    Int.card_Ico,Int.card_Ico] at hc
  omega

end Reversal

namespace Projection.Raw
open Wiring
variable {P : Finset ℂ} {j i k a : ℤ}

private theorem tick_of_eq {x y : ℂ} {t : ℝ} (hx : x.re < y.re)
    (he : level t x = level t y) : tick P x y = Grid.rank (slopeSet P) t := by
  have h₁ := level_lt_right (r:=t) hx
  have hs : slope x y = t := by
    rcases lt_trichotomy (slope x y) t with h|h|h
    · exact (he.not_gt (h₁.2.mpr h)).elim
    · exact h
    exact (he.not_lt (h₁.1.mpr h)).elim
  rw [tick,hs]

theorem swap_class (hp : Clean P) (hne : i ≠ k)
    (hi : Swap P j i a) (hk : Swap P j k a) : Swap P j i k := by
  have hx := (swap_edge hp hi).fst
  have hy := (swap_edge hp hk).fst
  have h₁ := (swap_live hp hi).1
  have h₂ := (swap_live hp hk).1
  have hj := swap_valid hi
  have hd : point P i ≠ point P k := fun e => hne (point_injective hp h₁ h₂ e)
  refine swap_of_edge hp hj h₁ h₂ ⟨hx,hy,hd,?_⟩
  have he := (at_level hp hi).trans (at_level hp hk).symm
  rw [←(time_spec hj).2]
  rcases lt_or_gt_of_ne (hp.re_ne hx hy hd) with h|h
  · exact tick_of_eq h he
  rw [tick_symm]
  exact tick_of_eq h he.symm

private theorem agree_below (hp : Clean P) {j k i : ℤ} (hh : rank P j i < 0) :
    rank P k i = rank P j i := by
  have hn : ¬live P i := fun h => hh.not_ge (rank_live hp j h).1
  rw [rank_ext hn,rank_ext hn]

theorem passed (hp : Clean P) (h₁ : rank P j i < rank P j k)
    (h₂ : rank P j k ≤ rank P (j+1) i) : Swap P j i k :=
  Reversal.pass (rank_bij hp j) (rank_bij hp (j+1))
    (fun _ h => agree_below hp h) (fun hn h h' => swap_class hp hn h h') h₁ h₂

theorem passed_reverse (hp : Clean P) (h₁ : rank P (j+1) i < rank P (j+1) k)
    (h₂ : rank P (j+1) k ≤ rank P j i) : Swap P j i k :=
  (Reversal.pass (rank_bij hp (j+1)) (rank_bij hp j)
    (fun _ h => agree_below hp h)
    (fun hn h h' => Flip.reverse (swap_class hp hn h.reverse h'.reverse)) h₁ h₂).reverse

end Projection.Raw
end Directions.BandGap.Lift.Rank
