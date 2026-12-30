module

public import Addenda.Counting.Corona28RunnerTripleCount

/-!
# The exact runners-up at k=3e and k=3e+1
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {U V X Y C D T S A B : Finset ℂ} {h q k r : ℕ} {a b c d g z x y : ℂ}


variable {e : ℕ}

theorem words_strict (he : 2≤e) : (primitiveWords e).card<2^e := by
  have hp : 0<e := by omega
  have hn : ∅∉primitiveWords e := by
    intro h
    have hs : roots e⊆{1} := fun z hz => mem_singleton.mpr ((mem_filter.mp h).2 z hz (by simp))
    have hl := card_le_card hs
    rw [card_roots hp,card_singleton] at hl
    omega
  have hs : primitiveWords e ⊂ (roots e).powerset :=
    ⟨filter_subset ..,fun h => hn (h (mem_powerset.mpr (empty_subset _)))⟩
  have hl := card_lt_card hs
  rwa [card_powerset,card_roots hp] at hl

theorem word_comparison (he : 4≤e) :
    2^(3*e/5+1)<(primitiveWords e).card ∧
    (3*e%4=1 → 2^(3*e/4+1)<(primitiveWords e).card) := by
  by_cases hh : e≤8
  · have hv := reserve (show 0<e by omega)
    have hs : 2^(3*e/5+1)+lossBound e<2^e ∧
        (3*e%4=1 → 2^(3*e/4+1)+lossBound e<2^e) := by
      interval_cases e <;> decide
    omega
  have hm := half_words (show 8≤e by omega)
  constructor
  · exact (Nat.pow_lt_pow_right (by decide : 1<2) (by omega : 3*e/5+1<e-1)).trans_le hm
  exact fun _ => (Nat.pow_lt_pow_right (by decide : 1<2) (by omega : 3*e/4+1<e-1)).trans_le hm

theorem third_split (f : Solution A T) (hr : RigidChoice T) (hn : ¬Punctured T A.card)
    (hk : A.card=3*e) (he : 4≤e) :
    TripleForm T e ∨ (catalogue T).card<(primitiveWords e).card := by
  rcases four_cases f hr hn with w|⟨r,-,h,-⟩|w|h
  · exact .inl (w.triple_form f hk)
  · omega
  · right
    have hj : 3*e%4=1 := by obtain ⟨r,-,h,-⟩ := w;omega
    rw [w.value (by decide),hk]
    exact (word_comparison he).2 hj
  right
  rw [hk] at h
  exact h.trans_lt (word_comparison he).1

/-- Among the non-punctured supports at k=3e (e≥4), the entire equality
class consists of the rotated three-layer supports. -/
theorem third_best (ht : UnitSet T) (hr : RigidChoice T) (hw : 2*(3*e)=T.card+1)
    (hn : ¬Punctured T (3*e)) (he : 4≤e) :
    (catalogue T).card≤(primitiveWords e).card ∧
      ((catalogue T).card=(primitiveWords e).card ↔ TripleForm T e) := by
  have hp : 0<e := by omega
  have h : TripleForm T e ∨ (catalogue T).card<(primitiveWords e).card := by
    rcases (catalogue T).eq_empty_or_nonempty with h|⟨A,hA⟩
    · right;rw [h,card_empty];exact card_pos.mpr (primitive_nonempty hp)
    have f := (in_catalogue ht (by exact ⟨3*e-1,by omega⟩)).mp hA
    have hk : A.card=3*e := by have := f.width;omega
    exact third_split f hr (by rwa [hk]) hk he
  rcases h with h|h
  · exact ⟨(h.value hp).le,iff_of_true (h.value hp) h⟩
  exact ⟨h.le,fun he => (h.ne he).elim,fun w => w.value hp⟩

theorem third_one_gap (ht : UnitSet T) (hr : RigidChoice T) (hw : 2*(3*e+1)=T.card+1)
    (hn : ¬Punctured T (3*e+1)) (he : 0<e) :
    FringeForm T (3*e+1) 3 ∨ (catalogue T).card≤2^e := by
  rcases (catalogue T).eq_empty_or_nonempty with h|⟨A,hA⟩
  · right;rw [h,card_empty];exact Nat.zero_le _
  have f := (in_catalogue ht (by exact ⟨3*e,by omega⟩)).mp hA
  have hk : A.card=3*e+1 := by have := f.width;omega
  rcases four_cases f hr (by rwa [hk]) with ⟨j,b,-,h,-⟩|h|h|h
  · omega
  · exact .inl (hk ▸ h)
  · right
    rw [h.value (by decide)]
    obtain ⟨r,hr,h,-⟩ := h
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact .inr (h.trans (Nat.pow_le_pow_right (by decide) (by omega)))

/-- For k=3e+1 the maximum is attained by exactly one rotation class. -/
theorem third_one_best (ht : UnitSet T) (hr : RigidChoice T) (hw : 2*(3*e+1)=T.card+1)
    (hn : ¬Punctured T (3*e+1)) (he : 0<e) :
    (catalogue T).card≤2^(e+1) ∧ ((catalogue T).card=2^(e+1) ↔
      ∃ a:ℂ, ‖a‖=1 ∧ T=shift a (fringe 3 e)) := by
  have hc := third_bound ht hr hw hn
  rw [show (3*e+1)/3=e by omega] at hc
  refine ⟨hc,?_,?_⟩
  · intro hh
    rcases third_one_gap ht hr hw hn he with ⟨r,-,h,hz⟩|h
    · rwa [show e=r by omega]
    rw [hh] at h
    exact ((Nat.pow_lt_pow_right (by decide : 1<2) (by omega : e<e+1)).not_ge h).elim
  rintro ⟨a,ha,rfl⟩
  rw [catalogue_rotation (fringe_unit (by decide) _) (fringe_odd (by decide) _) ha,
    fringe_count (by decide)]

end Directions.Corona
