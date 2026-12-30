/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleCrossPower

/-!
# Charging a line of high relative density to consecutive spokes
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {ι α : Type*} [LinearOrder α] {F : ℂ → α} {J : Finset ι}
  {Q : Finset ℂ} {A₁ : ι → Finset ℂ} {G : ι → Finset ℝ} {D' : Finset ℝ}

def Precedes (F : ℂ → α) (X : Finset ℂ) (y x : ℂ) :=
  y ∈ X ∧ F y < F x ∧ ∀ z ∈ X, F z < F x → F z ≤ F y

def adjacent (F : ℂ → α) (X : Finset ℂ) (G : Finset ℝ) :=
  X.filter fun x => ∃ y, Precedes F X y x ∧ slope y x ∈ G

theorem Precedes.next (h : Precedes F X y x) (h' : Precedes F X y z)
    (hf : Set.InjOn F ↑X) (hx : x ∈ X) (hz : z ∈ X) : x = z := by
  rcases lt_trichotomy (F x) (F z) with he|he|he
  · exact (h.2.1.not_ge (h'.2.2 _ hx he)).elim
  · exact hf hx hz he
  exact (h'.2.1.not_ge (h.2.2 _ hz he)).elim

theorem precedes_exists (hy : y ∈ X) (hlt : F y < F x) : ∃ u, Precedes F X u x := by
  let U := X.filter fun z => F z < F x
  obtain ⟨u,hu,hm⟩ := exists_max_image U F ⟨y,mem_filter.mpr ⟨hy,hlt⟩⟩
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  exact ⟨u,hu,hu',fun _ hz hz' => hm _ (mem_filter.mpr ⟨hz,hz'⟩)⟩

theorem adjacent_count (hf : Set.InjOn F ↑X)
    (hq : Q ⊆ X) (hd : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → slope x y ∈ D') :
    2*Q.card ≤ X.card+(adjacent F X D').card+1 := by
  rcases X.eq_empty_or_nonempty with he|hne
  · have ho := card_le_card hq
    rw [he,card_empty] at ho
    omega
  obtain ⟨a,ha,hm⟩ := exists_min_image X F hne
  let E := (Q.erase a) \ adjacent F X D'
  have hu (x : ℂ) (hx : x ∈ E) : ∃ y ∈ X \ Q, Precedes F X y x := by
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    have ht := lt_of_le_of_ne (hm x (hq hx)) (fun heq => hne (hf (hq hx) ha heq.symm))
    obtain ⟨y,hy⟩ := precedes_exists ha ht
    refine ⟨y,mem_sdiff.mpr ⟨hy.1,?_⟩,hy⟩
    intro hy'
    exact hx' (mem_filter.mpr ⟨hq hx,y,hy,hd _ hy' _ hx (ne_of_apply_ne F hy.2.1.ne)⟩)
  choose! f h using hu
  have hs : E ⊆ X := (sdiff_subset.trans (erase_subset ..)).trans hq
  have hb : E.card ≤ (X \ Q).card := by
    apply card_le_card_of_injOn f
    · exact fun _ hx => (h _ hx).1
    intro x hx z hz he
    have h₁ := (h _ hx).2
    rw [he] at h₁
    exact h₁.next (h _ hz).2 hf (hs hx) (hs hz)
  have h₁ : Q ⊆ insert a (E ∪ adjacent F X D') := by
    intro x hx
    by_cases hn : x = a
    · exact mem_insert.mpr (Or.inl hn)
    apply mem_insert_of_mem
    by_cases ht : x ∈ adjacent F X D'
    · exact mem_union_right _ ht
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hn,hx⟩,ht⟩)
  have h₂ := (card_le_card h₁).trans (card_insert_le ..)
  have h₃ := card_union_le E (adjacent F X D')
  rw [card_sdiff_of_subset hq] at hb
  have h₄ := card_le_card hq
  omega

theorem adjacent_disjoint (hf : Set.InjOn F ↑P)
    (ha : ∀ i ∈ J, Bank F P (A₁ i)) (hg : (J : Set ι).PairwiseDisjoint G) :
    (J : Set ι).PairwiseDisjoint (fun i => adjacent F (A₁ i) (G i)) := by
  intro i hi j hj hne
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨hx,y,hy,hy'⟩ := mem_filter.mp hx
  obtain ⟨hx',z,hz,hz'⟩ := mem_filter.mp hx'
  have hyz : y = z := by
    apply hf ((ha _ hi).1 hy.1) ((ha _ hj).1 hz.1)
    rcases le_total (F y) (F z) with he|he
    · exact le_antisymm he (hy.2.2 _
        ((ha _ hi).2 _ hy.1 _ hx _ ((ha _ hj).1 hz.1) he hz.2.1.le) hz.2.1)
    exact le_antisymm (hz.2.2 _
      ((ha _ hj).2 _ hz.1 _ hx' _ ((ha _ hi).1 hy.1) he hy.2.1.le) hy.2.1) he
  exact disjoint_left.mp (hg hi hj hne) hy' (hyz ▸ hz')

end Directions.BandGap.Lift.Angles
