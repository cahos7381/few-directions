/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Two.TwoMotion

/-!
# Observers on both sides in nested blocks
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.TwoObserver

open Wiring Rank.Projection


variable {P X Y U V : Finset ℂ} {E F : Finset (ℂ × ℂ)} {e f g : ℂ × ℂ}
  {K D C S N A b c k L T H R M i j t q l m a s : ℕ} {r : ℤ} {x y u v p w : ℂ}

open Shelves Angles

def Side (up : Bool) (t i : ℕ) := if up then t < i else i < t

def portion (P : Finset ℂ) (E : Finset (ℂ × ℂ)) (S : ℕ) (e : ℂ × ℂ) (up : Bool) :=
  E.filter fun f => f.2=e.2 ∧ time P f/S=time P e/S ∧ Side up (time P e) (time P f)

def Plentiful (P : Finset ℂ) (E : Finset (ℂ × ℂ)) (S m : ℕ) (e : ℂ × ℂ) :=
  ∀ up, m < (portion P E S e up).card

def rowCode (P : Finset ℂ) (S : ℕ) (e : ℂ × ℂ) := (e.2,time P e/S)

variable {up : Bool} {G : Finset (ℂ × ℂ)}

theorem extremum (h : G.Nonempty) (P : Finset ℂ) (up : Bool) :
    ∃ e ∈ G, ∀ f ∈ G, Side up (time P e) (time P f) ∨ time P f = time P e := by
  cases up
  · obtain ⟨e,he,hf⟩ := exists_max_image G (time P) h
    exact ⟨e,he,fun f h => (hf f h).lt_or_eq⟩
  obtain ⟨e,he,hf⟩ := exists_min_image G (time P) h
  exact ⟨e,he,fun f h => (hf f h).lt_or_eq.imp_right Eq.symm⟩

theorem portion_fiber (hc : Rank.Projection.Clean P)
    (he : ∀ e ∈ E, Angles.Short P K e)
    (hf : G ⊆ E) (hu : ∀ e ∈ G, (portion P E S e up).card ≤ m)
    (hr : ∀ e ∈ G, ∀ f ∈ G, rowCode P S e = rowCode P S f) :
    G.card ≤ m+K := by
  rcases G.eq_empty_or_nonempty with rfl|hg
  · simp
  obtain ⟨e,he',hh⟩ := extremum hg P up
  let H := G.filter fun f => time P f=time P e
  have hH : H.card ≤ K := by
    have h₁ (f) (h : f ∈ H) : Angles.Short P K f := he _ (hf (mem_filter.mp h).1)
    have h₂ (f) (h : f ∈ H) : f.2=e.2 ∧ Close 0 (time P e) (tick P f.1 f.2) := by
      obtain ⟨hg,hf⟩ := mem_filter.mp h
      exact ⟨(Prod.mk.inj (hr f hg e he')).1,by rw [←hf];exact ⟨le_rfl,le_rfl⟩⟩
    simpa using short_batch hc h₁ h₂
  have hs : G ⊆ portion P E S e up ∪ H := by
    intro f h
    rcases hh f h with ho|ho
    · obtain ⟨h₁,h₂⟩ := Prod.mk.inj (hr f h e he')
      exact mem_union_left _ (mem_filter.mpr ⟨hf h,h₁,h₂,ho⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h,ho⟩)
  exact ((card_le_card hs).trans (card_union_le ..)).trans (Nat.add_le_add (hu _ he') hH)

theorem portion_bound (hc : Rank.Projection.Clean P)
    (he : ∀ e ∈ E, Angles.Short P K e) (hn : (lines P).card ≤ D*P.card)
    (hs : 0 < S) (hs' : S ≤ P.card) (hq : q*(m+K)*(D+1) ≤ S) (up : Bool) :
    q*(E.filter fun e => (portion P E S e up).card ≤ m).card ≤ P.card^2 := by
  let G := E.filter fun e => (portion P E S e up).card ≤ m
  have hh : G.card ≤ (m+K)*(P ×ˢ bins (lines P).card S).card := by
    apply card_le_mul_card_image_of_maps_to (f:=rowCode P S)
    · intro e h
      have h₁ := he e (mem_filter.mp h).1
      exact mem_product.mpr ⟨(mem_offDiag.mp h₁.1).2.1,short_bin h₁ _⟩
    intro a _
    apply portion_fiber (up:=up) hc he
    · exact fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
    · exact fun _ h => (mem_filter.mp (mem_filter.mp h).1).2
    exact fun _ h _ h' => (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
  rw [card_product] at hh
  apply Nat.le_of_mul_le_mul_right _ hs
  calc
    _ ≤ q*((m+K)*(P.card*(bins (lines P).card S).card))*S :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)
    _ = q*(m+K)*P.card*((bins (lines P).card S).card*S) := by ring
    _ ≤ q*(m+K)*P.card*((D+1)*P.card) := Nat.mul_le_mul_left _ (bins_size hn hs')
    _ = P.card^2*(q*(m+K)*(D+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hq

theorem plentiful_bound (hc : Rank.Projection.Clean P)
    (he : ∀ e ∈ E, Angles.Short P K e) (hn : (lines P).card ≤ D*P.card)
    (hs : 0 < S) (hs' : S ≤ P.card) (hq : 2*q*(m+K)*(D+1) ≤ S) :
    q*(E.filter fun e => ¬Plentiful P E S m e).card ≤ P.card^2 := by
  let H (up) := E.filter fun e => (portion P E S e up).card ≤ m
  have hu : (E.filter fun e => ¬Plentiful P E S m e) ⊆ H true ∪ H false := by
    intro e h
    obtain ⟨he,hn⟩ := mem_filter.mp h
    by_cases ha : (portion P E S e true).card ≤ m
    · exact mem_union_left _ (mem_filter.mpr ⟨he,ha⟩)
    refine mem_union_right _ (mem_filter.mpr ⟨he,le_of_not_gt fun h => hn ?_⟩)
    rintro (_|_)
    · exact h
    exact lt_of_not_ge ha
  have h₁ : 2*q*(H true).card ≤ P.card^2 := portion_bound hc he hn hs hs' hq true
  have h₂ : 2*q*(H false).card ≤ P.card^2 := portion_bound hc he hn hs hs' hq false
  apply (Nat.mul_le_mul_left q ((card_le_card hu).trans (card_union_le ..))).trans
  rw [mul_add]
  rw [mul_assoc] at h₁ h₂
  omega

theorem Plentiful.far (hc : Rank.Projection.Clean P)
    (he : ∀ e ∈ E, Angles.Short P K e)
    (h : Plentiful P E S (K*(2*L+1)) e) (up : Bool) :
    ∃ f ∈ portion P E S e up, L < delta (time P e) (time P f) := by
  by_contra! h'
  apply (h up).not_ge
  apply short_batch (y:=e.2) (t:=time P e) hc
  · exact fun _ h => he _ (mem_filter.mp h).1
  intro f hf
  refine ⟨(mem_filter.mp hf).2.1,?_⟩
  have h₁ := h' f hf
  unfold delta time at h₁
  unfold Close time
  omega

end Directions.BandGap.Lift.TwoObserver
