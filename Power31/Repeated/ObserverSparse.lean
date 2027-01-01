/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Repeated.ObserverHorizon
public import Power31.Repeated.ObserverMark

/-!
# Sparse marked lines and finite lists of ratio tests
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw Wiring Angles Angles.Repeated

variable {B : ℝ} {D : ℕ} {P : ℕ → Finset ℂ} {A α : ℝ}
  {L a R m I b n : ℕ}

def linesAt (P : ℕ → Finset ℂ) (L a R m : ℕ) (A : ℝ) (n : ℕ) :=
  lineMarks (P n) L a R m (horizon P n) A

def ratiosAt (P : ℕ → Finset ℂ) (L a R b : ℕ) (A α : ℝ) (n : ℕ) :=
  ratioMarks (P n) L a R b (horizon P n) A α

def prize (r p : ℕ) : ℝ := -((r:ℝ)+1) / ((p:ℝ)+1)

def finiteTests (I : ℕ) := range (I+1) ×ˢ range (I+1) ×ˢ range (I+1)

def terms (P : ℕ → Finset ℂ) (L a : ℕ) (A : ℝ) (k : ℕ × ℕ × ℕ) (b n : ℕ) :=
  ratiosAt P L a k.1 b A (prize k.2.1 k.2.2) n

def bundle (P : ℕ → Finset ℂ) (L a I b : ℕ) (A : ℝ) (n : ℕ) :=
  (finiteTests I).biUnion fun k => terms P L a A k b n

theorem prize_neg (r p : ℕ) : prize r p < 0 :=
  div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)

theorem term_mono (k : ℕ × ℕ × ℕ) {c : ℕ} (h : b ≤ c) :
    terms P L a A k c n ⊆ terms P L a A k b n := by
  intro e he
  obtain ⟨he,hs,u,hu,hd,z,hz,h₁,h₂,h₃,hr⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he,hs,u,hu,hd,z,hz,h₁,h₂,h.trans h₃,hr⟩

theorem bundle_mono {J : ℕ} (h : I ≤ J) :
    bundle P L a I b A n ⊆ bundle P L a J b A n := by
  apply biUnion_subset_biUnion_of_subset_left
  have h' := range_mono (Nat.succ_le_succ h)
  exact product_subset_product h' (product_subset_product h' h')

theorem bundle_mem {p r : ℕ} {e : ℂ × ℂ}
    (hr : r ≤ I) (hp : p ≤ I) (hR : R ≤ I)
    (he : e ∈ ratiosAt P L a R b A (prize r p) n) :
    e ∈ bundle P L a I b A n :=
  mem_biUnion.mpr ⟨(R,r,p),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hR),
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hr),mem_range.mpr (Nat.lt_succ_of_le hp)⟩⟩,he⟩

theorem board_cap (h : Boards P B) (hs : SlowLines P D) (k : ℕ) :
    ∀ᶠ n in atTop, ∃ M, LineBound (P n) M ∧ k*M ≤ (P n).card := by
  obtain ⟨b,hb,hb'⟩ := hs.bound
  filter_upwards [hb' 2,h.size.eventually (eventually_ge_atTop (k*k))] with n hn hk
  refine ⟨b n,hb n,?_⟩
  rcases le_total k (b n) with h₁|h₁
  · exact (Nat.mul_le_mul (h₁.trans (Nat.le_succ _)) (Nat.le_succ _)).trans
      (by simpa only [sq] using hn.le)
  exact (Nat.mul_le_mul_left _ h₁).trans hk

theorem spill_sparse (h : Boards P B) (hs : SlowLines P D)
    (q L a R : ℕ) (hA : 8 ≤ A) (hm : 0 < m) :
    ∀ᶠ n in atTop, q * (spill (P n) (2*(2*q)) D L a R m A).card ≤ (P n).card^2 := by
  filter_upwards [board_cap h hs (18*(12*(2*(2*(2*q))+1)))] with n hn
  obtain ⟨M,hM,hk⟩ := hn
  exact spill_bound q D L a R hA (h.regular n) hM
    ((by decide : 0 < 2).trans_le (h.large n)) hk (hs.count n) hm

theorem lines_sparse (h : Boards P B) (hs : SlowLines P D) (ho : ObserverBounds P)
    (q L a R : ℕ) (hA : 8 ≤ A) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ n in atTop,
      q * (linesAt P L a R m A n).card ≤ (P n).card^2 := by
  let k := 2*(2*(2*q))
  obtain ⟨m₀,hm₀⟩ := ho.line (by linarith : 1 ≤ A) (factor_one k D L a R A) L (2*q)
    (horizon_slow h hs)
  refine ⟨m₀+1,fun m hm => ?_⟩
  filter_upwards [hm₀ m (by omega),spill_sparse h hs (2*q) L a R hA (by omega : 0 < m)]
    with n hu hv
  exact (Nat.mul_le_mul_left q (card_le_card (line_inclusion k D L a R m (horizon P n) hA))).trans
    (union_cost hv hu.le)

theorem ratio_sparse (h : Boards P B) (hs : SlowLines P D) (ho : ObserverBounds P)
    (q L a R : ℕ) (hA : 8 ≤ A) (hα : α ≠ 0) (hα' : α ≠ 1) :
    ∃ b : ℕ, ∀ᶠ n in atTop, q * (ratiosAt P L a R b A α n).card ≤ (P n).card^2 := by
  let k := 2*(2*(2*q))
  obtain ⟨b,hb⟩ := ho.ratio (by linarith : 1 ≤ A) (factor_one k D L a R A) hα hα' L (2*q)
    (horizon_slow h hs)
  refine ⟨b,?_⟩
  filter_upwards [hb,spill_sparse h hs (2*q) L a R hA (by decide : 0 < 1)] with n hu hv
  exact (Nat.mul_le_mul_left q
    (card_le_card (ratio_inclusion k D L a R b (horizon P n) hA α))).trans (union_cost hv hu.le)

theorem finite_sparse (h : Boards P B) (hs : SlowLines P D) (ho : ObserverBounds P)
    (q L a : ℕ) (hA : 8 ≤ A) (J : Finset (ℕ × ℕ × ℕ)) :
    ∃ b : ℕ, ∀ᶠ n in atTop,
      q * (J.biUnion fun k => terms P L a A k b n).card ≤ (P n).card^2 := by
  induction J using Finset.induction_on generalizing q with
  | empty => exact ⟨0,Eventually.of_forall (fun n => by simp)⟩
  | @insert k J hk ih =>
    have hn := prize_neg k.2.1 k.2.2
    obtain ⟨b₁,h₁⟩ := ratio_sparse h hs ho (2*q) L a k.1 hA hn.ne (hn.trans zero_lt_one).ne
    obtain ⟨b₂,h₂⟩ := ih (2*q)
    refine ⟨max b₁ b₂,?_⟩
    filter_upwards [h₁,h₂] with n h₁ h₂
    rw [biUnion_insert]
    apply union_cost
    · exact (Nat.mul_le_mul_left _ (card_le_card (term_mono k (le_max_left ..)))).trans h₁
    apply le_trans _ h₂
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro e he
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨i,hi,term_mono i (le_max_right ..) hx⟩

theorem bundle_sparse (h : Boards P B) (hs : SlowLines P D) (ho : ObserverBounds P)
    (q L a I : ℕ) (hA : 8 ≤ A) :
    ∃ b : ℕ, ∀ᶠ n in atTop, q * (bundle P L a I b A n).card ≤ (P n).card^2 :=
  finite_sparse h hs ho q L a hA (finiteTests I)

end Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated
