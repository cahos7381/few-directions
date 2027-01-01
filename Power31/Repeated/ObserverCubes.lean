/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Repeated.ObserverSparse

/-!
# Paying for every square around a physical root

The centre of an edge uses its physical column and its first endpoint's
rank in that column, before the simultaneous reversals.
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw Wiring Angles

variable {ι : Type*} [DecidableEq ι] {E : Finset ι}
  {f : ι → Tail.Window} {V : Finset Tail.Window} {q T : ℕ}
  {w z : Tail.Window}

def square (w : Tail.Window) (r : ℕ) :=
  Icc (w.1-(r:ℤ)) (w.1+r) ×ˢ Icc (w.2-(r:ℤ)) (w.2+r)

theorem square_size (w : Tail.Window) (hr : 0 < T) :
    (square w (2*T)).card ≤ 25*T^2 := by
  unfold square
  rw [card_product,Int.card_Icc,Int.card_Icc]
  have h (a : ℤ) : (a+(↑(2*T:ℕ):ℤ)+1-(a-(↑(2*T:ℕ):ℤ))).toNat ≤ 5*T := by omega
  exact (Nat.mul_le_mul (h _) (h _)).trans_eq (by ring)

theorem square_meet {u : Tail.Window} {r : ℕ} (hr : r ≤ T)
    (hx : u ∈ square w T) (hy : u ∈ square z r) :
    z ∈ square w (2*T) := by
  simp only [square,mem_product,mem_Icc] at *
  omega

theorem square_self (w : Tail.Window) (T : ℕ) : w ∈ square w T := by
  simp only [square,mem_product,mem_Icc]
  omega

def bill (E : Finset ι) (f : ι → Tail.Window) (w : Tail.Window) (T : ℕ) :=
  E.filter fun e => f e ∈ square w T

def Good (E : Finset ι) (f : ι → Tail.Window) (q : ℕ) (w : Tail.Window) :=
  ∀ T : ℕ, 0 < T → q*(bill E f w T).card < T^2

omit [DecidableEq ι] in
theorem bill_mono {r : ℕ} (ht : T ≤ r) : bill E f w T ⊆ bill E f w r := by
  intro e he
  simp only [bill,mem_filter,square,mem_product,mem_Icc] at he ⊢
  exact ⟨he.1,by omega⟩

theorem cover (hn : ∀ w ∈ V, ¬Good E f q w) :
    V.card ≤ 25*q*E.card := by
  simp only [Good,not_forall,not_lt] at hn
  choose! r hr hq using hn
  let A := fun w => bill E f w (r w)
  have hc (U : Finset Tail.Window) (hu : U ⊆ V) : U.card ≤ 25*q*(U.biUnion A).card := by
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      rcases U.eq_empty_or_nonempty with h|h
      · simp [h]
      obtain ⟨w,hw,hm⟩ := exists_max_image U r h
      let S := U ∩ square w (2*r w)
      have hs : S ⊆ U := inter_subset_left
      have hs' : S.Nonempty := ⟨w,mem_inter.mpr ⟨hw,square_self ..⟩⟩
      have hi := ih _ (sdiff_ssubset hs hs') (sdiff_subset.trans hu)
      have hd : Disjoint (A w) ((U \ S).biUnion A) := by
        apply disjoint_left.mpr
        intro e hw' he
        obtain ⟨z,hz,he⟩ := mem_biUnion.mp he
        obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
        exact hz' (mem_inter.mpr ⟨hz,square_meet (hm _ hz)
          (mem_filter.mp hw').2 (mem_filter.mp he).2⟩)
      have h₁ : A w ∪ ((U \ S).biUnion A) ⊆ U.biUnion A :=
        union_subset (fun _ he => mem_biUnion.mpr ⟨w,hw,he⟩)
          (biUnion_subset_biUnion_of_subset_left A sdiff_subset)
      have h₂ : S.card ≤ 25*q*(A w).card := by
        rw [mul_assoc]
        exact (card_le_card inter_subset_right).trans
          ((square_size w (hr _ (hu hw))).trans (Nat.mul_le_mul_left _ (hq _ (hu hw))))
      apply le_trans _ (Nat.mul_le_mul_left _ (card_le_card h₁))
      rw [card_union_of_disjoint hd,←card_sdiff_add_card_eq_card hs,mul_add,add_comm]
      exact Nat.add_le_add h₂ hi
  exact (hc V (Subset.refl _)).trans
    (Nat.mul_le_mul_left _ (card_le_card (biUnion_subset.mpr fun _ _ => filter_subset ..)))

variable {B : ℝ} {P : ℕ → Finset ℂ} {h : Boards P B}

def site (Q : Finset ℂ) (e : ℂ × ℂ) : Tail.Window :=
  ((label Q e:ℤ) - Projection.Raw.first Q, OneSide.slot Q (label Q e) e.1)

def Small (P : ℕ → Finset ℂ) (L a R m : ℕ) (A : ℝ) (q n : ℕ) (w : Tail.Window) :=
  Good (linesAt P L a R m A n) (site (P n)) q w

theorem small_bound (h : Boards P B) {D : ℕ} (hs : SlowLines P D) (ho : ObserverBounds P)
    (q c L a R : ℕ) {A : ℝ} (hA : 8 ≤ A) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ n in atTop,
      c * #{w ∈ Projection.Raw.box (P n) | ¬Small P L a R m A q n w} ≤ (Projection.Raw.box (P n)).card := by
  obtain ⟨C,hC,hB⟩ := h.area
  obtain ⟨m,hm⟩ := lines_sparse h hs ho (C*c*(25*q)) L a R hA
  refine ⟨m+1,Nat.succ_pos _,?_⟩
  filter_upwards [hm (m+1) (Nat.le_succ _)] with n hn
  have h₁ : #{w ∈ Projection.Raw.box (P n) | ¬Small P L a R (m+1) A q n w} ≤
      25*q*(linesAt P L a R (m+1) A n).card :=
    cover (f:=site (P n)) fun _ h => (mem_filter.mp h).2
  apply Nat.le_of_mul_le_mul_left _ hC
  rw [←mul_assoc]
  exact (Nat.mul_le_mul_left _ h₁).trans (by rw [←mul_assoc]; exact hn.trans (hB n))

end Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated
