/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildSwap

/-!
# A single crossing time exists for each pair of distinct drifts
-/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank.Wild.Flow

variable {Ω : Type*} {F : Flow Ω} {ω : Ω} {x y l r : ℤ}

def Travelling (F : Flow Ω) (ω : Ω) :=
  ∀ i, Drift (fun j => F.rank ω j i) (F.speed ω i)

theorem Travelling.switch (h : F.Travelling ω) (hv : F.speed ω x < F.speed ω y) :
    ∃ j, F.Swap ω j x y := by
  have ht := Tendsto.eventually_lt (h x) (h y) hv
  obtain ⟨l,hl,hl'⟩ := ((ht.filter_mono atBot_le_cofinite).and
    (eventually_lt_atBot (0:ℤ))).exists
  have hneg : 0 < -(l:ℝ) := neg_pos.mpr (by exact_mod_cast hl')
  have hl' : F.rank ω l y < F.rank ω l x := by
    have hdiv : (F.rank ω l y:ℝ)/(-(l:ℝ)) < (F.rank ω l x:ℝ)/(-(l:ℝ)) := by
      simpa only [div_neg,neg_lt_neg_iff] using hl
    exact_mod_cast (div_lt_div_iff_of_pos_right hneg).mp hdiv
  obtain ⟨r,hr⟩ := eventually_atTop.mp ((ht.filter_mono atTop_le_cofinite).and
    (eventually_gt_atTop (0:ℤ)))
  have hb (j : ℤ) (hj : F.rank ω j y < F.rank ω j x) : j ≤ r := by
    by_contra! hn
    obtain ⟨ht',hp⟩ := hr j hn.le
    have he := (div_lt_div_iff_of_pos_right (show (0:ℝ) < j by exact_mod_cast hp)).mp ht'
    exact hj.not_ge (by exact_mod_cast he.le)
  obtain ⟨j,hj,hh⟩ := Int.exists_greatest_of_bdd ⟨r,hb⟩ ⟨l,hl'⟩
  have hne := (F.bij ω (j+1)).1.ne (ne_of_apply_ne _ hv.ne)
  refine ⟨j,Or.inr ⟨hj,?_⟩⟩
  exact lt_of_not_ge (fun hg => (show ¬j+1 ≤ j by omega) (hh _ (lt_of_le_of_ne hg hne.symm)))

theorem exists_swap (h : ∀ i, Drift (fun j => F.rank ω j i) (F.speed ω i))
    (i k : ℤ) (hh : F.speed ω i ≠ F.speed ω k) : ∃ t, F.Swap ω t i k := by
  rcases lt_or_gt_of_ne hh with hl|hl
  · exact Travelling.switch (F:=F) (ω:=ω) h hl
  obtain ⟨j,hj⟩ := Travelling.switch (F:=F) (ω:=ω) h hl
  exact ⟨j,hj.symm⟩

def Complete (F : Flow Ω) (ω : Ω) : Prop :=
  ∀ x y, x ≠ y → ∃ j, F.Swap ω j x y

theorem Travelling.complete (h : F.Travelling ω) (hi : Injective (F.speed ω)) : F.Complete ω := by
  intro i k hik
  exact exists_swap (F:=F) (ω:=ω) h i k (hi.ne hik)

theorem stable_order (h : l ≤ r) (hi : x ≠ y)
    (ha : ∀ j, l ≤ j → j < r → ¬F.Swap ω j x y) :
    (F.rank ω l x < F.rank ω l y ↔ F.rank ω r x < F.rank ω r y) := by
  suffices ∀ n : ℕ, l+n ≤ r → (F.rank ω l x < F.rank ω l y ↔
      F.rank ω (l+n) x < F.rank ω (l+n) y) by
    simpa only [show l+((r-l).toNat:ℤ)=r by omega] using this (r-l).toNat (by omega)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn
    rw [Nat.cast_succ,← add_assoc]
    apply (ih (by omega)).trans
    have hl := (F.bij ω (l+n)).1.ne hi
    have hr := (F.bij ω (l+n+1)).1.ne hi
    have hs := ha (l+n) (by omega) (by omega)
    unfold Swap Flip at hs
    omega

theorem Single.flip_iff (h : F.Single ω) (hlr : l ≤ r) {j : ℤ} (hs : F.Swap ω j x y) :
    Flip (F.rank ω l) (F.rank ω r) x y ↔ l ≤ j ∧ j < r := by
  have hi : x ≠ y := hs.ne
  constructor
  · intro hf
    by_contra hn
    have hp := stable_order (F:=F) (ω:=ω) hlr hi
      (fun k hkl hkr hk => hn (h hs hk ▸ And.intro hkl hkr))
    unfold Flip at hf
    omega
  rintro ⟨hl,hr⟩
  have ha := stable_order (F:=F) (ω:=ω) hl hi
    (fun k _ hkj hk => hkj.ne (h hk hs))
  have hb := stable_order (F:=F) (ω:=ω) (show j+1 ≤ r by omega) hi
    (fun k hkj _ hk => (show j < k by omega).ne (h hs hk))
  have hl' := (F.bij ω l).1.ne hi
  have hr' := (F.bij ω r).1.ne hi
  unfold Swap Flip at hs
  unfold Flip
  omega

end Directions.BandGap.Lift.Rank.Wild.Flow
