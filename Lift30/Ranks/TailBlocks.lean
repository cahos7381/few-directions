/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.TailGrid

/-!
# Bounding mixed exchanges by the exceptional windows
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Tail

variable {ι : Type*} {m k r B : ℕ} {g : Grid ι} {w : Window} {S : Finset (ι × ι)}

def Mixed (C : ι → Prop) (a : ι × ι) : Prop := C a.1 ∧ ¬C a.2

def Saturated (g : Grid ι) (k : ℕ) (C : ι → Prop) (w : Window) (B : ℕ) : Prop :=
  ∀ A : Finset ι, B < A.card → (∀ x ∈ A, inside g k w x ∧ C x) → ∀ u, inside g k w u → C u

def exceptional (g : Grid ι) (k : ℕ) (C : ι → Prop) (m B : ℕ) :=
  ((box m).filter fun w => ¬Saturated g k C w B).card

variable {C : ι → Prop}

theorem left_ne {a b : ι × ι} (ha : Mixed C a) (hb : Mixed C b)
    (hu : uses g k a w) (hv : uses g k b w) (hn : a ≠ b) : a.1 ≠ b.1 := by
  intro he
  have ea : a.1 ≠ a.2 := fun h => ha.2 (h ▸ ha.1)
  have eb : b.1 ≠ b.2 := fun h => hb.2 (h ▸ hb.1)
  have hi := hu.1.trans hv.1.symm
  rw [he] at hi ea
  exact hn (Prod.ext he (g.matching ea eb hi))

theorem block_bound (hc : ∀ a ∈ S, Mixed C a) (w : Window) (k : ℕ) (g : Grid ι) :
    (S.filter (fun a => uses g k a w)).card ≤ k+1 := by
  have he : (Icc w.2 (w.2+k)).card = k+1 := by rw [Int.card_Icc]; omega
  rw [← he]
  apply card_le_card_of_injOn (fun a => g.rank w.1 a.1)
  · exact fun a ha => (mem_filter.mp ha).2.2.1
  intro a ha b hb hi
  have ha' := mem_filter.mp ha
  have hb' := mem_filter.mp hb
  exact of_not_not fun hn => left_ne (hc a ha'.1) (hc b hb'.1) ha'.2 hb'.2 hn
    (g.injective w.1 hi)

theorem good_bound (hc : ∀ a ∈ S, Mixed C a) (h : Saturated g k C w B) :
    (S.filter (fun a => uses g k a w)).card ≤ B := by
  by_contra! he
  let A := S.filter fun a => uses g k a w
  have hinj : Set.InjOn Prod.fst (A : Set (ι × ι)) := by
    intro a ha b hb hab
    obtain ⟨ha,hua⟩ := mem_filter.mp ha
    obtain ⟨hb,hub⟩ := mem_filter.mp hb
    exact of_not_not fun hn => left_ne (hc a ha) (hc b hb) hua hub hn hab
  have hinside : ∀ x ∈ A.image Prod.fst, inside g k w x ∧ C x := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hua⟩ := mem_filter.mp ha
    exact ⟨hua.2.1,(hc a ha).1⟩
  obtain ⟨a,ha⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) he)
  obtain ⟨ha,hua⟩ := mem_filter.mp ha
  exact (hc a ha).2 (h _ (by rw [card_image_of_injOn hinj]; exact he) hinside _ hua.2.2)

theorem double_count (B : ℕ) (hc : ∀ a ∈ S, Mixed C a)
    (h : ∀ a ∈ S, localPair g r a) (hk : r+k ≤ m) :
    k*S.card ≤ B*(2*m+1)^2 + (k+1)*exceptional g k C m B := by
  apply (count_incident g S h hk).trans
  calc
    _ ≤ ∑ w ∈ box m, (B+(k+1)*(if ¬Saturated g k C w B then 1 else 0)) := by
      apply sum_le_sum
      intro w _
      split
      · exact (block_bound hc w k g).trans (by simp)
      next hw => exact (good_bound hc (of_not_not hw)).trans (Nat.le_add_right _ _)
    _ = _ := by
      rw [sum_add_distrib, sum_const, ← mul_sum, sum_boole, Nat.cast_id, smul_eq_mul,
        size_box, mul_comm _ B]
      rfl

end Directions.BandGap.Lift.Tail
