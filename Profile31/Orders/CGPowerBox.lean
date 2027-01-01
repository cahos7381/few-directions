/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Laurent.CGLaurent

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace PowerBox

/-- Keep the finite rotation subgroup built into the multiplicative box
while enlarging one coordinate. -/
def Stable (S : Finset Chart) (ξ : Chart → ℂ) (Y : Finset ℂ) : Prop :=
  (∀ u∈Y, u≠0) ∧ ∀ z∈S, ∀ u∈Y, ξ z*u∈Y

theorem seed (S : Finset Chart) (ξ : Chart → ℂ)
    (h : ∀ z∈S, ∃ m : ℕ, 0<m ∧ (ξ z)^m=1) :
    ∃ Y : Finset ℂ, 1∈Y ∧ Stable S ξ Y := by
  let R := S.image (fun z => (ξ z,(0:ℂ)))
  have ht : ∀ r∈R, ∃ m : ℕ, 0<m ∧ r.1^m=1 := by
    intro r hr
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
    exact h z hz
  obtain ⟨Y,hy,h₁,h₂⟩ := Easy.rotations ht
  exact ⟨Y,hy,h₁,fun z hz => h₂ _ (mem_image_of_mem _ hz)⟩

theorem Stable.tube {ξ : Chart → ℂ} (h : Stable S ξ U)
    {v : ℂ} (hv : v≠0) (m : ℕ) : Stable S ξ (Easy.tube (v*·) U m) := by
  induction m with
  | zero => simp [Easy.tube,Stable]
  | succ m ih =>
    rw [Easy.tube]
    constructor
    · intro u hu
      rcases mem_union.mp hu with hy|hy
      · exact h.1 _ hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mul_ne_zero hv (ih.1 _ hx)
    intro z hz u hu
    rcases mem_union.mp hu with hy|hy
    · exact mem_union_left _ (h.2 _ hz _ hy)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_union_right _ (mem_image.mpr ⟨_,ih.2 _ hz _ hx,mul_left_comm ..⟩)

theorem power_box (hq : ∀ i, q i≠0) {Y : Finset ℂ} {ξ : Chart → ℂ}
    (hY : Stable S ξ Y) (hm : 0<m) (I : Finset (Fin d)) :
    ∃ U : Finset ℂ, Y⊆U ∧ U.card ≤ m^I.card*Y.card ∧ Stable S ξ U ∧
      ∀ i∈I, ∃ B : Finset ℂ, U=Easy.tube (q i*·) B m := by
  induction I using Finset.induction_on with
  | empty => exact ⟨Y,Subset.rfl,by simp,hY,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨U,hsub,hcard,hstable,hbox⟩ := ih
    refine ⟨Easy.tube (q i*·) U m,Subset.trans hsub (Easy.tube_contains _ _ hm),?_,
      hstable.tube (hq i) m,?_⟩
    · rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
      exact (Easy.tube_card ..).trans (Nat.mul_le_mul_left _ hcard)
    intro j hj
    rcases mem_insert.mp hj with rfl|h
    · exact ⟨U,rfl⟩
    obtain ⟨B,rfl⟩ := hbox j h
    exact ⟨_,Easy.tube_commute (show Function.Commute (q i*·) (q j*·) from
      fun x => mul_left_comm ..) B m m⟩

theorem represent (hs : ∀ z∈S, Laurent q z.1) :
    ∃ (ξ : Chart → ℂ) (e : Chart → Fin d → ℤ) (M : ℕ), 0<M ∧
      (∀ z∈S, ∃ m : ℕ, 0<m ∧ (ξ z)^m=1) ∧
      (∀ z∈S, z.1=ξ z*∏ i, q i^e z i) ∧
      (∀ z∈S, (∑ i, (e z i).natAbs) ≤ M) := by
  have he (z : Chart) : ∃ (ξ : ℂ) (e : Fin d → ℤ), z∈S →
      (∃ m : ℕ, 0<m ∧ ξ^m=1) ∧ z.1=ξ*∏ i, q i^e i := by
    by_cases hz : z∈S
    · obtain ⟨ξ,e,h⟩ := hs z hz
      exact ⟨ξ,e,fun _ => h⟩
    exact ⟨1,0,fun h => (hz h).elim⟩
  choose ξ e hh using he
  let w := fun z => ∑ i, (e z i).natAbs
  refine ⟨ξ,e,S.sup w + 1,Nat.succ_pos _,fun z hz => (hh z hz).1,
    fun z hz => (hh z hz).2,fun z hz => ?_⟩
  exact (le_sup (f:=w) hz).trans (Nat.le_succ _)

end PowerBox

end ComplexGap


end Directions.Critical
