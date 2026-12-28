module

public import Directions.Reduction.JamisonUngar

/-!
# Reduction to the odd critical case via positive layers
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Charge

open Occupancy

variable {P V A B D C : Finset ℂ} {o a b c d e x y z u v : ℂ} {w M : ℂ → ℕ}

theorem subtract_const (A : Finset ℂ) (f : ℂ → ℕ) (t : ℕ)
    (h : ∀ x∈A, t ≤ f x) :
    (∑ x∈A, (f x - t)) + t * A.card = ∑ x∈A, f x := by
  rw [mul_comm,← smul_eq_mul,← sum_const,← sum_add_distrib]
  exact sum_congr rfl fun x hx => Nat.sub_add_cancel (h x hx)

theorem strip (hm : capacity V w M) (hp : ∀ x∈V, 1 ≤ w x) :
    capacity V (fun x => w x-1) (fun d => M d-2) := by
  intro d hd S hs hs' he
  have h := hm d hd S hs hs' he
  have hh := subtract_const S w 1 (fun x hx => hp _ (hs hx))
  dsimp
  omega

theorem strip_budget (hm : capacity V w M) (hp : ∀ x∈V, 1 ≤ w x) :
    (∑ d∈codes V, (M d-2)) + 2*(codes V).card = ∑ d∈codes V, M d := by
  apply subtract_const
  intro d hd
  obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_codes.mp hd
  exact (Nat.add_le_add (hp x hx) (hp y hy)).trans (pair_capacity hm hx hy hxy)

theorem empty_layer (hn : ¬Collinear ℝ (V : Set ℂ)) (hm : capacity V w M)
    (hc : Collinear ℝ (↑(Occupancy.layer V w 0) : Set ℂ)) :
    2*(∑ x∈V, w x) ≤ ∑ d∈codes V, M d := by
  obtain ⟨a,ha,b,hb,c,hc',hab,hac,_,ht,h₁,h₂,hh⟩ := heavy_triangle hn w
  have he : w c = 0 := by
    by_contra he
    have hpos := Nat.pos_of_ne_zero he
    apply ht
    apply (collinear_iff_turn hab hac).mp
    refine hc.subset (Set.insert_subset (mem_filter.mpr ⟨ha,hpos.trans_le h₁⟩) ?_)
    exact Set.insert_subset (mem_filter.mpr ⟨hb,hpos.trans_le h₂⟩)
      (Set.singleton_subset_iff.mpr (mem_filter.mpr ⟨hc',hpos⟩))
  simpa only [he,mul_zero,Nat.sub_zero] using high hm ha hb hc' hab ht h₁ h₂ hh

theorem reduce_critical
    (hc : ∀ S : Finset ℂ, ¬Collinear ℝ (S : Set ℂ) → (codes S).card + 1 = S.card →
      ∀ w M : ℂ → ℕ, capacity S w M → 2*(∑ x∈S, w x) ≤ ∑ d∈codes S, M d)
    (hn : ¬Collinear ℝ (V : Set ℂ)) (hm : capacity V w M) :
    2*(∑ x∈V, w x) ≤ ∑ d∈codes V, M d := by
  generalize hsum : (∑ x∈V, w x) = r
  induction r using Nat.strong_induction_on generalizing V w M with
  | ind r ih =>
    by_cases h : Collinear ℝ (↑(Occupancy.layer V w 0) : Set ℂ)
    · rw [← hsum]
      exact empty_layer hn hm h
    let S := Occupancy.layer V w 0
    have hs : S ⊆ V := filter_subset ..
    have hp (x : ℂ) (hx : x ∈ S) : 1 ≤ w x := (mem_filter.mp hx).2
    have hq : capacity S w M := fun d hd A ha => hm d (codes_mono hs hd) A (ha.trans hs)
    have he : ∑ x∈S, w x = r := by
      refine Eq.trans (sum_subset hs ?_) hsum
      exact fun x hx h' => Nat.eq_zero_of_not_pos (fun t => h' (mem_filter.mpr ⟨hx,t⟩))
    refine le_trans ?_ (sum_le_sum_of_subset (codes_mono hs))
    by_cases hs' : (codes S).card+1 = S.card
    · rw [← he]
      exact hc S h hs' w M hq
    have hi : S.card ≤ (codes S).card := by
      have := Ungar.direction (P:=S) h
      omega
    have hr := subtract_const S w 1 hp
    have hl := strip_budget hq hp
    obtain ⟨x,hx,_⟩ := heavy_triangle (V:=S) h w
    have ht : 0 < S.card := card_pos.mpr ⟨x,hx⟩
    have hh := ih _ (show (∑ x∈S, (w x - 1)) < r by omega) (V:=S) h (strip hq hp) rfl
    omega

end Charge
end Directions
