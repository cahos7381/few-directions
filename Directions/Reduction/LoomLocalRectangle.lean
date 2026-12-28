module

public import Directions.Conic.LoomOne

/-!
# Local rectangles in an interval of directions

Only the directions in the chosen interval enter the first cost term.
The labels for the other term are still charged against the full point set.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers
variable {P A B X U : Finset ℂ} {i j t k u p r s C D a b q : ℕ}
    {x y z : ℂ}

private theorem scene_row_bound (hp : Regular P) (ha : A ⊆ P) (hb : B ⊆ P) (i j : ℕ) :
    (scene P i j A B).card ≤ A.card * (j - i) := by
  apply (scene_card ..).trans
  convert sum_le_sum (s := A) (g := fun _ => j - i)
    (fun x hx => row_le (i := i) (j := j) hp hb (ha hx)) using 1
  simp

private theorem scene_partition (hij : i ≤ j) (hjk : j ≤ k) (P A B : Finset ℂ) :
    (scene P i k A B).card = (scene P i j A B).card + (scene P j k A B).card := by
  have h : scene P i k A B = scene P i j A B ∪ scene P j k A B := by
    ext e
    simp only [scene,active,mem_filter,mem_union]
    by_cases h : tick P e.1 e.2 < j
    · have h' : tick P e.1 e.2 < k := h.trans_le hjk
      simp [h,h',h.not_ge]
    · have h' : i ≤ tick P e.1 e.2 := hij.trans (le_of_not_gt h)
      simp [h,h',le_of_not_gt h]
  rw [h,card_union_of_disjoint]
  rw [disjoint_left]
  intro e he he'
  exact ((mem_filter.mp (mem_filter.mp he).1).2.2).not_ge
    (mem_filter.mp (mem_filter.mp he').1).2.1

private theorem labels_partition (hij : i ≤ j) (hjk : j ≤ k) (P : Finset ℂ) (p u : ℕ) :
    (labels P p u i k).card = (labels P p u i j).card + (labels P p u j k).card := by
  have h : labels P p u i k = labels P p u i j ∪ labels P p u j k := by
    ext e
    simp only [labels,mem_filter,mem_union]
    by_cases h : tick P e.1 e.2 < j
    · have h' : tick P e.1 e.2 < k := h.trans_le hjk
      simp [h,h',h.not_ge]
    · have h' : i ≤ tick P e.1 e.2 := hij.trans (le_of_not_gt h)
      simp [h,h',le_of_not_gt h]
  rw [h,card_union_of_disjoint]
  rw [disjoint_left]
  intro e he he'
  exact (mem_filter.mp he).2.2.not_ge (mem_filter.mp he').2.1

private theorem scene_open_once (hp : Regular P) (ha : A ⊆ P) (hb : B ⊆ P)
    (hs : A.card+B.card ≤ P.card) (h : OpenBlock p r s C u) (i : ℕ) :
    (scene P i (i+blockRate p*r) A B).card ≤
      P.card*(16*p*r) + blockRate p*(labels P p u i (i+blockRate p*r)).card +
      blockRate p*r*(scene P i (i+blockRate p*r) A A).card := by
  let j := i+blockRate p*r
  let U := (scene P i j A A).image Prod.fst
  have hu : U ⊆ A := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp he).2.1
  have hs₀ : still P (A \ U) i j := by
    intro x hx y hy hn ht
    obtain ⟨hx,hxu⟩ := mem_sdiff.mp hx
    obtain ⟨hy,hyu⟩ := mem_sdiff.mp hy
    rcases lt_or_gt_of_ne (hp.re_ne (ha hx) (ha hy) hn) with hxy | hxy
    · exact hxu <| mem_image.mpr ⟨(x,y),mem_filter.mpr
        ⟨mem_active.mpr ⟨ha hx,ha hy,hxy,ht⟩,hx,hy⟩,rfl⟩
    rw [tick_symm] at ht
    exact hyu <| mem_image.mpr ⟨(y,x),mem_filter.mpr
      ⟨mem_active.mpr ⟨ha hy,ha hx,hxy,ht⟩,hy,hx⟩,rfl⟩
  have hcov : OneScreen P i j 1 (scene P i j (A \ U) B) := by
    refine ⟨{(A \ U,B)},?_,?_,?_⟩
    · simp only [guardCost,sum_singleton,one_mul]
      exact (Nat.add_le_add_right (card_le_card sdiff_subset) _).trans hs
    · intro f hf
      obtain rfl := mem_singleton.mp hf
      exact ⟨sdiff_subset.trans ha,hb,Or.inl hs₀⟩
    intro e he
    exact ⟨_,mem_singleton_self _,(mem_filter.mp he).2⟩
  have hgood := one_screen_count hp h (filter_subset ..) hcov
  rw [one_mul] at hgood
  have hbad := scene_row_bound hp (hu.trans ha) hb i j
  have hsub : scene P i j A B ⊆ scene P i j (A \ U) B ∪ scene P i j U B := by
    intro e he
    obtain ⟨he,he₁,he₂⟩ := mem_filter.mp he
    by_cases hx : e.1 ∈ U
    · exact mem_union_right _ (mem_filter.mpr ⟨he,hx,he₂⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨he,mem_sdiff.mpr ⟨he₁,hx⟩,he₂⟩)
  apply ((card_le_card hsub).trans (card_union_le ..)).trans
  apply Nat.add_le_add hgood
  apply hbad.trans
  rw [show j-i = blockRate p*r by unfold j; omega,mul_comm]
  exact Nat.mul_le_mul_left _ card_image_le


private theorem scene_open_many (hp : Regular P) (ha : A ⊆ P) (hb : B ⊆ P)
    (hs : A.card+B.card ≤ P.card) (h : OpenBlock p r s C u) (i a : ℕ) :
    (scene P i (i+a*(blockRate p*r)) A B).card ≤
      a*(P.card*(16*p*r)) + blockRate p*(labels P p u i (i+a*(blockRate p*r))).card +
      blockRate p*r*(scene P i (i+a*(blockRate p*r)) A A).card := by
  induction a with
  | zero =>
    have hx := scene_row_bound hp ha hb i i
    simp only [Nat.sub_self,mul_zero,nonpos_iff_eq_zero] at hx
    simp [hx]
  | succ a ih =>
    rw [Nat.succ_mul,←Nat.add_assoc]
    let j := i+a*(blockRate p*r)
    have hl : i ≤ j := Nat.le_add_right _ _
    have hr : j ≤ j+blockRate p*r := Nat.le_add_right _ _
    rw [scene_partition hl hr P A B,scene_partition hl hr P A A,
      labels_partition hl hr P p u,Nat.succ_mul,mul_add,mul_add]
    exact (Nat.add_le_add ih (scene_open_once hp ha hb hs h j)).trans_eq (by unfold j; ac_rfl)

/-- A local version of the one-sided screen estimate. The cost of crossing
the incomplete final block is at most one block length times the population. -/
theorem local_scene_count (hp : Regular P) (ha : A ⊆ P) (hb : B ⊆ P)
    (hs : A.card+B.card ≤ P.card) (h : OpenBlock p r s C u) (hij : i ≤ j) :
    (scene P i j A B).card ≤
      ((j-i)/(blockRate p*r))*(P.card*(16*p*r)) +
      blockRate p*(tagged P (pen p) u).card +
      blockRate p*r*((scene P i j A A).card+P.card) := by
  let L := blockRate p*r
  let a := (j-i)/L
  let k := i+a*L
  have hL : 0 < L := Nat.mul_pos h.broad.pos.2.2.1 h.broad.pos.2.1
  have hik : i ≤ k := Nat.le_add_right _ _
  have hkj : k ≤ j := (Nat.add_le_add_left (Nat.div_mul_le_self (j-i) L) i).trans_eq
    (Nat.add_sub_of_le hij)
  have hk : j-k ≤ L := by
    have hm : j-i < (a+1)*L := (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self _)
    rw [Nat.succ_mul] at hm
    unfold k
    omega
  have hu := scene_open_many hp ha hb hs h i a
  have ht : (scene P i k A A).card ≤ (scene P i j A A).card := by
    rw [scene_partition hik hkj P A A]
    exact Nat.le_add_right _ _
  rw [scene_partition hik hkj P A B, mul_add (blockRate p*r),←Nat.add_assoc]
  apply Nat.add_le_add
  · apply hu.trans
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_filter_le ..)) _)
      (Nat.mul_le_mul_left _ ht)
  rw [mul_comm]
  exact (scene_row_bound hp ha hb k j).trans (Nat.mul_le_mul (card_le_card ha) hk)


/-- Many crossings between separated teams in a short interval force a
large conic, unless many of the left team's own crossings occur there. -/
theorem local_rectangle_gain (hp : Regular P) (ha : A ⊆ P) (hb : B ⊆ P)
    (h : OpenBlock p r s C u) (hu : 0 < u) (hw : 2*D*q ≤ p)
    (hq : 4*(2*q*blockRate p)*toll (pen p) ≤ u) (hn : 0 < P.card)
    (hij : i ≤ j) (hd : j-i ≤ D*P.card)
    (hc : ∀ x ∈ A, ∀ y ∈ B, meeting P i j x y)
    (hm : P.card^2 + q*(blockRate p*r)*((scene P i j A A).card+P.card) ≤
      q*(A.card*B.card)) :
    ∃ X, Full P X ∧ P.card < 4*(2*q*blockRate p)*X.card := by
  have hsep : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    exact lt_irrefl _ (hc x hx x hy).1
  have hs : A.card+B.card ≤ P.card := by
    rw [← card_union_of_disjoint hsep]
    exact card_le_card (union_subset ha hb)
  have hx : A.card*B.card ≤ (scene P i j A B).card := by
    rw [←card_product]
    apply card_le_card
    intro e he
    obtain ⟨he₁,he₂⟩ := mem_product.mp he
    exact mem_filter.mpr ⟨mem_active.mpr ⟨ha he₁,hb he₂,hc _ he₁ _ he₂⟩,he₁,he₂⟩
  have hnum : (j-i)/(blockRate p*r)*(blockRate p*r) ≤ D*P.card :=
    (Nat.div_mul_le_self _ _).trans hd
  have hcost : 2*q*((j-i)/(blockRate p*r)*(P.card*(16*p*r))) ≤ P.card^2 := by
    apply Nat.le_of_mul_le_mul_left _ h.broad.rate
    have hc' := Nat.mul_le_mul_left (2*q*P.card) hnum
    have ht := Nat.mul_le_mul_right (P.card^2) hw
    unfold blockRate at hc' ⊢
    linarith only [hc',ht]
  have hbound := hx.trans (local_scene_count hp ha hb hs h hij)
  apply score_gain hp hn h.broad.pos.2.2.2 hu hq
  linarith only [Nat.mul_le_mul_left (2*q) hbound,hm,hcost]

/-- Only the specified interval of slopes needs to have at most D times
the population many distinct labels. -/
theorem local_rectangle_sparse (D q : ℕ) :
    ∃ L K : ℕ, 0 < L ∧ 0 < K ∧
    ∀ (P A B : Finset ℂ) (i j : ℕ), Regular P → A ⊆ P → B ⊆ P →
      0 < P.card → i ≤ j → j-i ≤ D*P.card →
      (∀ x ∈ A, ∀ y ∈ B, meeting P i j x y) →
      (∀ X, Full P X → K*X.card ≤ P.card) →
      q*(A.card*B.card) < P.card^2 + q*L*((scene P i j A A).card+P.card) := by
  let p := 2*(D+1)*q+1
  have hp₀ : 0 < p := Nat.succ_pos _
  let K := 4*(2*q*blockRate p)
  let u := K*toll (pen p)+1
  obtain ⟨r,s,C,h⟩ := make_open_block hp₀ u
  have hw : 2*D*q ≤ p := by
    unfold p
    nlinarith
  refine ⟨blockRate p*r,K+1,Nat.mul_pos h.broad.pos.2.2.1 h.broad.pos.2.1,
    Nat.succ_pos _,?_⟩
  intro P A B i j hp ha hb hn hij hd hc hf
  by_contra! hm
  obtain ⟨X,hX,hg⟩ :=
    local_rectangle_gain hp ha hb h (Nat.succ_pos _) hw (Nat.le_succ _) hn hij hd hc hm
  exact hg.not_ge ((Nat.mul_le_mul_right X.card (Nat.le_succ K)).trans (hf X hX))

end Directions.Wiring.Sectors
