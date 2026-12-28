module

public import Directions.Conic.LoomArms

/-!
For a target team lying on one graph branch, all observers see most
disjoint triples in short time intervals. No condition on changes
of order within the target team is needed.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers Sweep Sweep.Equation
variable {P A B X U : Finset ℂ} {i j r D k t a b u : ℕ} {x y z v : ℂ}
    {F : Branch} {f : ℕ → ℂ} {G : Finset ℝ} {d : Bool}

theorem comp_mono (G : Finset ℝ) {a b : ℝ} (h : a ≤ b) :
    compartment G a ≤ compartment G b := by
  apply Nat.add_le_add <;> apply card_le_card
  · exact fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_of_lt_of_le (mem_filter.mp hx).2 h⟩
  exact fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,le_trans (mem_filter.mp hx).2 h⟩

theorem crossing_cut (hy : faced P i j d x y) (hz : faced P i j d x z)
    (he : precedes P t y x ↔ precedes P t z x) :
    tick P x y < t ↔ tick P x z < t := by
  unfold precedes at he
  rw [tick_symm P y x,tick_symm P z x] at he
  cases d
  · have h₁ := (show meeting P i j y x from hy).1
    have h₂ := (show meeting P i j z x from hz).1
    simp only [h₁,h₂,h₁.not_gt,h₂.not_gt,true_and,false_and,or_false] at he
    exact not_le.symm.trans (he.not.trans not_le)
  have h₁ := (show meeting P i j x y from hy).1
  have h₂ := (show meeting P i j x z from hz).1
  simpa only [h₁,h₂,h₁.not_gt,h₂.not_gt,true_and,false_and,false_or] using he

theorem guard_at (hp : Regular P) (hx : x ∈ P) (F : Branch) (t : ℕ) :
    ∃ G : Finset ℝ, G.card ≤ 39 ∧
      ∀ y ∈ P, ∀ z ∈ P, IsHit F y → IsHit F z → y.re ≤ z.re → Uncut G y.re z.re →
      (precedes P t y x ↔ precedes P t z x) := by
  obtain ⟨α,h⟩ := hp.ordered t
  obtain ⟨G,hG,hg⟩ := F.guard (lineGraph α (level α x))
  refine ⟨G,hG,?_⟩
  intro y hy z hz hh hh' he hu
  have hv := hg _ _ he hu
  dsimp only at hv
  rw [hh,hh',line_height,line_height,Real.exp_lt_exp,Real.exp_lt_exp] at hv
  rw [h _ hy _ hx,h _ hz _ hx]
  unfold level at hv
  exact (show level α y < level α x ↔ y.im < α*y.re+(x.im-α*x.re) by
    unfold level; constructor <;> intro <;> linarith).trans
    (hv.trans (by unfold level;constructor <;> intro <;> linarith))

def band (P : Finset ℂ) (i D : ℕ) (x y : ℂ) := (tick P x y - i)/(256*D)

theorem band_lt (h : faced P i (i+D*r) d x y) :
    band P i D x y < r/256+1 := by
  obtain ⟨h₀,h₁⟩ := faced_tick h
  have hd : 0 < D := Nat.pos_of_mul_pos_right (show 0 < D*r by omega)
  have hr : r < (r/256+1)*256 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mp (Nat.lt_succ_self _)
  exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 256*D)).mpr
    ((show tick P x y-i < D*r by omega).trans_le
      ((Nat.mul_le_mul_left D hr.le).trans_eq (by ring)))

theorem band_equal (hy : faced P i (i+D*r) d x y) (hz : faced P i (i+D*r) d x z)
    (he : ∀ k < r/256+1,
      precedes P (i+k*(256*D)) y x ↔ precedes P (i+k*(256*D)) z x) :
    band P i D x y = band P i D x z := by
  obtain ⟨h₀,h₁⟩ := faced_tick hy
  have hd : 0 < D := Nat.pos_of_mul_pos_right (show 0 < D*r by omega)
  have hh (k) (hk : k < r/256+1) : band P i D x y < k ↔ band P i D x z < k := by
    have := (faced_tick hz).1
    have := crossing_cut hy hz (he k hk)
    unfold band
    rw [Nat.div_lt_iff_lt_mul (by positivity),Nat.div_lt_iff_lt_mul (by positivity)]
    omega
  exact le_antisymm (le_of_not_gt fun h => lt_irrefl _ ((hh _ (band_lt hy)).mpr h))
    (le_of_not_gt fun h => lt_irrefl _ ((hh _ (band_lt hz)).mp h))

def stableBand (P : Finset ℂ) (i D : ℕ) (x : ℂ) (f : ℕ → ℂ) (a : ℕ) :=
  band P i D x (f (3*a)) = band P i D x (f (3*a+1)) ∧
  band P i D x (f (3*a)) = band P i D x (f (3*a+2))

structure Arc (P : Finset ℂ) (F : Branch) (f : ℕ → ℂ) (r : ℕ) : Prop where
  mem : ∀ k < 3*r, f k ∈ P
  hit : ∀ k < 3*r, IsHit F (f k)
  inc : ∀ k l, k < l → l < 3*r → (f k).re < (f l).re

theorem guard_union (hp : Regular P) (hx : x ∈ P)
    (hf : Arc P F f r)
    (hc : ∀ k < 3*r, faced P i (i+D*r) d x (f k)) :
    ∃ G : Finset ℝ, G.card ≤ 39*(r/256+1) ∧ ∀ a < r,
      compartment G (f (3*a)).re = compartment G (f (3*a+2)).re →
      stableBand P i D x f a := by
  choose U hu ht using fun k : ℕ => guard_at hp hx F (i+k*(256*D))
  let G := (range (r/256+1)).biUnion U
  refine ⟨G,?_,?_⟩
  · apply card_biUnion_le.trans
    apply (sum_le_sum fun k _ => hu k).trans
    simp [mul_comm]
  intro a ha he
  have h₀ := hf.inc (3*a) (3*a+2) (by omega) (by omega)
  have h₁ (l : ℕ) (hl : 3*a < l) (hl' : l ≤ 3*a+2) :
      band P i D x (f (3*a)) = band P i D x (f l) := by
    apply band_equal (hc _ (by omega)) (hc _ (by omega))
    intro k hk
    have h₂ := hf.inc _ _ hl (by omega)
    have h₃ : (f l).re ≤ (f (3*a+2)).re := by
      rcases hl'.eq_or_lt with rfl|h
      · exact le_rfl
      exact (hf.inc _ _ h (by omega)).le
    have h₄ := uncut_compartment h₀.le he h₂.le h₃
    exact ht k _ (hf.mem _ (by omega)) _ (hf.mem _ (by omega)) (hf.hit _ (by omega))
      (hf.hit _ (by omega)) h₂.le (fun z hz => h₄ z (mem_biUnion.mpr ⟨k,mem_range.mpr hk,hz⟩))
  exact ⟨h₁ _ (by omega) (by omega),h₁ _ (by omega) (by omega)⟩

theorem many_stable (hp : Regular P) (hx : x ∈ P)
    (hf : Arc P F f r) (hr : 512 ≤ r)
    (hc : ∀ k < 3*r, faced P i (i+D*r) d x (f k)) :
    r ≤ 2*((range r).filter (stableBand P i D x f)).card := by
  obtain ⟨G,hG,hg⟩ := guard_union hp hx hf hc
  let S := (range r).filter fun a => ¬stableBand P i D x f a
  let c (k : ℕ) := compartment G (f k).re
  have hmono (k l : ℕ) (hkl : k < l) (hl : l < 3*r) : c k ≤ c l :=
    comp_mono G (hf.inc k l hkl hl).le
  have hs (a : ℕ) (ha : a ∈ S) : a < r ∧ c (3*a) < c (3*a+2) := by
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    have h₀ := mem_range.mp ha
    exact ⟨h₀,lt_of_le_of_ne (hmono _ _ (by omega) (by omega)) (fun e => h (hg _ h₀ e))⟩
  have hcount : S.card ≤ 2*G.card := by
    rw [← card_range (2*G.card)]
    apply card_le_card_of_injOn (fun a => c (3*a))
    · exact fun a ha => mem_range.mpr ((hs a ha).2.trans_le (compartment_bound ..))
    intro a ha b hb he
    rcases lt_trichotomy a b with h|h|h
    · exact False.elim (((hs a ha).2.trans_le
        (hmono _ _ (by omega) (by have := (hs b hb).1;omega))).ne he)
    · exact h
    exact False.elim (((hs b hb).2.trans_le
      (hmono _ _ (by omega) (by have := (hs a ha).1;omega))).ne he.symm)
  have ht := card_filter_add_card_filter_not (s:=range r) (stableBand P i D x f)
  rw [card_range] at ht
  change _ + S.card = _ at ht
  omega


end Directions.Wiring.Sectors
