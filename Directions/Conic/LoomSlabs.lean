module

public import Directions.Conic.LoomTotals

/-!
A projection interval with some exceptions can be split at these
exceptions. The estimate loses only a constant number of labels per cut.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers
variable {P X Y A B V U T : Finset ℂ} {x y z : ℂ} {a b c r t : ℝ} {k i j : ℕ}

structure Span (P T : Finset ℂ) (t : ℝ) : Prop where
  sub : T ⊆ P
  full : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ P, level t x ≤ level t z → level t z ≤ level t y → z ∈ T

theorem span_clip (h : Span P T t) (ht : T.Nonempty) :
    ∃ a b, T=clip P t a b := by
  obtain ⟨x,hx,hl⟩ := T.exists_min_image (level t) ht
  obtain ⟨y,hy,hr⟩ := T.exists_max_image (level t) ht
  refine ⟨level t x,level t y,?_⟩
  ext z
  rw [in_clip]
  exact ⟨fun hz => ⟨h.sub hz,hl z hz,hr z hz⟩,
    fun ⟨hz,h₀,h₁⟩ => h.full _ hx _ hy _ hz h₀ h₁⟩

theorem split_span (h : Span P T t) (hi : Set.InjOn (level t) ↑P) (hz : z ∈ T) :
    ∃ A B, Span P A t ∧ Span P B t ∧ Disjoint A B ∧ z ∉ A ∧ z ∉ B ∧ insert z (A ∪ B)=T := by
  let A := T.filter fun x => level t x < level t z
  let B := T.filter fun x => level t z < level t x
  refine ⟨A,B,⟨(filter_subset ..).trans h.sub,?_⟩,
    ⟨(filter_subset ..).trans h.sub,?_⟩,?_,by simp [A],by simp [B],?_⟩
  · intro x hx y hy w hw h₀ h₁
    exact mem_filter.mpr ⟨h.full _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 _ hw h₀ h₁,
      lt_of_le_of_lt h₁ (mem_filter.mp hy).2⟩
  · intro x hx y hy w hw h₀ h₁
    exact mem_filter.mpr ⟨h.full _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 _ hw h₀ h₁,
      lt_of_lt_of_le (mem_filter.mp hx).2 h₀⟩
  · exact disjoint_left.mpr fun _ hx hy => (mem_filter.mp hx).2.not_gt (mem_filter.mp hy).2
  refine Subset.antisymm (insert_subset hz (union_subset (filter_subset ..) (filter_subset ..))) ?_
  intro w hw
  rcases lt_trichotomy (level t w) (level t z) with e|e|e
  · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hw,e⟩))
  · exact mem_insert.mpr (.inl (hi (h.sub hw) (h.sub hz) e))
  exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hw,e⟩))

theorem split_count (h : Disjoint A B) (ha : z ∉ A) (hb : z ∉ B)
    (hu : insert z (A ∪ B)=T) (X : Finset ℂ) :
    (T \ X).card ≤ (A \ X).card + (B \ X).card + 1 ∧
      (z ∉ X → (T \ X).card = (A \ X).card + (B \ X).card + 1) := by
  have hs : (A ∪ B) \ X = (A \ X) ∪ (B \ X) := by ext; simp;tauto
  have hd : Disjoint (A \ X) (B \ X) := h.mono sdiff_subset sdiff_subset
  have hn : z ∉ (A \ X) ∪ (B \ X) := by simp [ha,hb]
  by_cases hz : z ∈ X
  · have he : T \ X = (A ∪ B) \ X := by rw [←hu];ext; simp;grind
    rw [he,hs,card_union_of_disjoint hd]
    simp [hz]
  have he : T \ X = insert z ((A ∪ B) \ X) := by rw [←hu];ext;simp;grind
  rw [he,hs,card_insert_of_notMem hn,card_union_of_disjoint hd]
  simp

theorem unmarked_span (hp : Regular P) (hf : Full P X) (hk : 0 < k)
    (hi : Set.InjOn (level t) ↑P) (hs : Span P T t) :
    k * (T \ marks P X (5024*k)).card ≤ T.card + 10051*k*(T \ X).card + 10050*k := by
  suffices ∀ j : ℕ, ∀ V, (V \ X).card ≤ j → Span P V t →
      k * (V \ marks P X (5024*k)).card ≤ V.card + 10051*k*(V \ X).card + 10050*k from
    this _ _ le_rfl hs
  intro j
  induction j with
  | zero =>
    intro V hv hs
    rcases V.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨a,b,rfl⟩ := span_clip hs h
    have hv' : clip P t a b ⊆ X := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    have hu := unmarked_clip hp hf (by positivity : 0 < 5024*k) hv' hi
    have hh := Nat.div_mul_le_self (clip P t a b).card (5024*k)
    rw [show (clip P t a b \ X).card = 0 by omega]
    linarith only [hh,Nat.mul_le_mul_left k hu,Nat.zero_le k]
  | succ j ih =>
    intro V hv hs
    by_cases h : (V \ X).card ≤ j
    · exact ih _ h hs
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (V \ X).card by omega)
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    obtain ⟨A,B,hA,hB,hd,ha,hb,hu⟩ := split_span hs hi hz
    have he := (split_count hd ha hb hu X).2 hz'
    have he' := (split_count hd ha hb hu (marks P X (5024*k))).1
    have he'' := (split_count hd ha hb hu ∅).2 (notMem_empty _)
    simp only [sdiff_empty] at he''
    have h₁ := ih A (by omega) hA
    have h₂ := ih B (by omega) hB
    rw [he,he'']
    linarith only [h₁,h₂,Nat.mul_le_mul_left k he',Nat.zero_le k]
end Directions.Wiring.Sectors
