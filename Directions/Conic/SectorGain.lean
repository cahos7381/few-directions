module

public import Directions.Conic.SectorRecord

/-!
# Conic concentration in a rectangular array
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Views.Spread Observers
variable {P A B : Finset ℂ} {i j r D : ℕ} {x y u v : ℂ}

def budget (D : ℕ) := D * ((2*D+1)*(2*D+1))
def factor (D : ℕ) := 8 * 4^4 * (budget D)^2

theorem rectangular_gain (hp : Regular P) (ha : A ⊆ P) (hb : B ⊆ P)
    (hs : still P B i (i+D*r)) (hna : A.card = 3*r) (hnb : B.card = 3*r)
    (hc : ∀ x ∈ A, ∀ y ∈ B, meeting P i (i+D*r) x y)
    (hn : linearLimit 6 4 (budget D) < 6*r) :
    ∃ X ⊆ A ∪ B, OnConic X ∧ 6*r ≤ factor D * X.card ∧
      (A ∩ X).Nonempty ∧ 2*r ≤ factor D * (B ∩ X).card := by
  have hr : 0 < r := by omega
  have hab : Disjoint A B := disjoint_left.mpr (fun x hx hy => (lt_irrefl _) (hc x hx x hy).1)
  have hn' : (A ∪ B).card = 6*r := by
    rw [card_union_of_disjoint hab,hna,hnb]
    omega
  obtain ⟨f,hf,ho⟩ := enumerate_team hp hb i
  rw [hnb] at hf ho
  have hne (k l : ℕ) (hk : k < l) (hl : l < 3*r) : f k ≠ f l := fun e =>
    (ho k l hk hl).ne (congrArg (place P i) e)
  have hw : Sheet P A i r D f := ⟨ha,fun k hk => hb (hf k hk),
    fun x hx k hk => hc x hx _ (hf k hk),fun x hx k l hkl hl =>
      tick_row hp hb hs (ha hx) (hf k (hkl.trans hl)) (hf l hl)
        (hc x hx _ (hf k (hkl.trans hl))) (hc x hx _ (hf l hl)) (ho k l hkl hl)⟩
  have cfg : Observers.Sample (A ∪ B) (range r) (triples f) (retained P A D f) := by
    refine ⟨hp.gen.mono (union_subset ha hb),?_,?_,?_,?_⟩
    · intro a ha'
      have hlt := mem_range.mp ha'
      exact ⟨mem_union_right _ (hf _ (by omega)),mem_union_right _ (hf _ (by omega)),
        mem_union_right _ (hf _ (by omega)),hne _ _ (by omega) (by omega),
        hne _ _ (by omega) (by omega),hne _ _ (by omega) (by omega)⟩
    · intro a ha' b hb' he
      have ha₀ := mem_range.mp ha'
      have hb₀ := mem_range.mp hb'
      have he' : f (3*a) = f (3*b) := congrArg Tri.a he
      rcases lt_trichotomy a b with h|h|h
      · exact False.elim (hne _ _ (by omega) (by omega) he')
      · exact h
      exact False.elim (hne _ _ (by omega) (by omega) he'.symm)
    · intro a _ x hx
      exact mem_union_left _ (mem_filter.mp hx).1
    intro a ha' x hx
    have hlt := mem_range.mp ha'
    have h₀ (k : ℕ) (hk : k < 3*r) : x ≠ f k :=
      fun e => disjoint_left.mp hab (mem_filter.mp hx).1 (e ▸ hf _ hk)
    simpa only [Tri.pts,triples,mem_insert,mem_singleton,not_or] using
      (show x ≠ f (3*a) ∧ x ≠ f (3*a+1) ∧ x ≠ f (3*a+2) from
        ⟨h₀ _ (by omega),h₀ _ (by omega),h₀ _ (by omega)⟩)
  have hd : (range r).card * (A ∪ B).card ≤ 4 * mass (range r) (retained P A D f) := by
    have H := hw.density
    rw [hna] at H
    rw [hn',card_range]
    linarith only [H]
  have hb₀ : (A ∪ B).card ≤ 6 * (range r).card := by rw [hn',card_range]
  have hk : (observations (range r) (triples f) (retained P A D f)).card ≤
      budget D * (A ∪ B).card := by
    apply hw.records.trans
    rw [hn']
    exact (show _ = budget D * r by unfold budget;ring).le.trans (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨X,hX,hQ,hq⟩ := direction_joint_observations cfg hd hb₀ hk (hn'.symm ▸ hn)
  refine ⟨X,hX,hQ,?_,?_,?_⟩
  · have hq' := hq.trans (Nat.mul_le_mul_left _ (onTrace_bound ..))
    rw [card_range,hn'] at hq'
    apply Nat.le_of_mul_le_mul_left _ hr
    exact hq'.trans_eq (by unfold factor;ring)
  · by_contra hem
    have hz (a : ℕ) : (retained P A D f a ∩ X).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hy,hx'⟩ := mem_inter.mp hx
      exact hem ⟨x,mem_inter.mpr ⟨(mem_filter.mp hy).1,hx'⟩⟩
    simp only [onTrace,hz,sum_const_zero,mul_zero,card_range,hn'] at hq
    exact (Nat.mul_pos hr (show 0 < 6*r by omega)).not_ge hq
  let S := contained (range r) (triples f) X
  have hS : S.card ≤ (B ∩ X).card := by
    apply card_le_card_of_injOn (fun a => f (3*a))
    · intro a ha'
      obtain ⟨h,h'⟩ := mem_filter.mp ha'
      have hu := mem_range.mp h
      exact mem_inter.mpr ⟨hf _ (by omega),h' (by simp [triples,Tri.pts])⟩
    intro a ha' b hb' h
    have hu := mem_range.mp (mem_filter.mp ha').1
    have hv := mem_range.mp (mem_filter.mp hb').1
    rcases lt_trichotomy a b with hh|hh|hh
    · exact False.elim (hne _ _ (by omega) (by omega) h)
    · exact hh
    exact False.elim (hne _ _ (by omega) (by omega) h.symm)
  have hcount : onTrace (range r) (triples f) (retained P A D f) X ≤
      (B ∩ X).card * (3*r) := by
    have hi (a : ℕ) (_ : a ∈ S) : (retained P A D f a ∩ X).card ≤ 3*r :=
      (card_le_card inter_subset_left).trans ((card_filter_le A _).trans_eq hna)
    have hh := sum_le_sum hi
    rw [sum_const_nat (m := 3*r) (fun _ _ => rfl)] at hh
    exact hh.trans (Nat.mul_le_mul_right _ hS)
  have hq' := hq.trans (Nat.mul_le_mul_left _ hcount)
  rw [card_range,hn'] at hq'
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 3*r)
  unfold factor
  linarith only [hq']

theorem rectangular_conic (hp : Regular P) (ha : A ⊆ P) (hb : B ⊆ P)
    (hs : still P B i (i+D*r)) (hna : A.card = 3*r) (hnb : B.card = 3*r)
    (hc : ∀ x ∈ A, ∀ y ∈ B, meeting P i (i+D*r) x y)
    (hn : linearLimit 6 4 (budget D) < 6*r) :
    ∃ X ⊆ A ∪ B, OnConic X ∧ 6*r ≤ factor D * X.card := by
  obtain ⟨X,hX,hQ,hc',-⟩ := rectangular_gain hp ha hb hs hna hnb hc hn
  exact ⟨X,hX,hQ,hc'⟩

end Directions.Wiring.Sectors
