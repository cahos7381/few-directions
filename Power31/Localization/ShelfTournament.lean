/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.ShelfRecord

/-!
# A directed two-star on one side of its source
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Shelves

open Wiring Rank.Projection Angles
variable {P U V : Finset ℂ} {C H R L M B S K D q n i j t t₁ t₂ a b k : ℕ}
  {x y z u v : ℂ} {up : Bool} {e : ℂ × ℂ} {E : Finset (ℂ × ℂ)}


variable {Q : Bool → ℂ → Finset ℂ}

theorem no_star (U : Finset ℂ) (up : Bool)
    (hn : ∀ x ∈ U, ∀ u ∈ U, ∀ v ∈ U,
      u ∈ Q up x → v ∈ Q up x → u = v) :
    (U.offDiag.filter fun e => e.2 ∈ Q up e.1).card ≤ U.card := by
  apply card_le_card_of_injOn Prod.fst
  · exact fun _ h => (mem_offDiag.mp (mem_filter.mp h).1).1
  rintro ⟨x,u⟩ hu ⟨y,v⟩ hv he
  change x=y at he
  subst y
  obtain ⟨hu₁,hu₂⟩ := mem_filter.mp hu
  obtain ⟨hv₁,hv₂⟩ := mem_filter.mp hv
  obtain ⟨hx,hu',_⟩ := mem_offDiag.mp hu₁
  exact Prod.ext rfl (hn x hx u hu' v (mem_offDiag.mp hv₁).2.1 hu₂ hv₂)

theorem star (hs : 6 ≤ U.card)
    (h : ∀ x ∈ U, ∀ u ∈ U, x ≠ u → ∃ up, u ∈ Q up x ∨ x ∈ Q up u) :
    ∃ up, ∃ x ∈ U, ∃ u ∈ U, ∃ v ∈ U, u ∈ Q up x ∧ v ∈ Q up x ∧ u ≠ v := by
  by_contra! hn
  let A := U.offDiag.filter fun e => e.2 ∈ Q true e.1
  let B := U.offDiag.filter fun e => e.2 ∈ Q false e.1
  let F := A ∪ B
  have hf : F.card ≤ U.card+U.card := (card_union_le ..).trans (Nat.add_le_add
    (no_star U true (hn true)) (no_star U false (hn false)))
  have hh {x u : ℂ} {up : Bool} (he : (x,u) ∈ U.offDiag) (hw : u ∈ Q up x) :
      (x,u) ∈ F := by
    cases up
    · exact mem_union_right _ (mem_filter.mpr ⟨he,hw⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨he,hw⟩)
  have hu : U.offDiag ⊆ F ∪ F.image Prod.swap := by
    rintro ⟨x,u⟩ he
    obtain ⟨hx,hu,hne⟩ := mem_offDiag.mp he
    obtain ⟨up,hh'|hh'⟩ := h x hx u hu hne
    · exact mem_union_left _ (hh he hh')
    exact mem_union_right _ (mem_image.mpr ⟨(u,x),
      hh (mem_offDiag.mpr ⟨hu,hx,hne.symm⟩) hh',rfl⟩)
  have hm := (card_le_card hu).trans ((card_union_le ..).trans
    (Nat.add_le_add hf (card_image_le.trans hf)))
  rw [offDiag_card] at hm
  have := Nat.mul_le_mul_right U.card hs
  omega

/-- The width of a short angular interval inside its parent block. -/
theorem parent_bounds (hs : 0 < S) (k : ℕ) :
    k/S*S*S ≤ k*S ∧ (k+1)*S ≤ (k/S+1)*S*S := by
  exact ⟨Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..),Nat.mul_le_mul_right _
    ((Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self _))⟩

theorem point_left (hc : Rank.Projection.Clean P) (hs : 0 < S) (hx : x ∈ P) (hu : u ∈ P)
    (hi : k/S*S*S ≤ t) (hj : t ≤ (k/S+1)*S*S)
    (h₁ : place P (k/S*S*S) x < place P (k/S*S*S) u)
    (h₂ : place P ((k/S+1)*S*S) x < place P ((k/S+1)*S*S) u)
    (hd : place P t u-place P t x ≤ ↑L) :
    ∃ up, u ∈ pool P S L P.card k up x ∨ x ∈ pool P S L P.card k up u := by
  obtain ⟨hstart,hend⟩ := parent_bounds hs k
  have hab : k*S ≤ (k+1)*S := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have ha : Aside P (k/S*S*S) ((k/S+1)*S*S) true x u := ⟨h₁,h₂⟩
  have hb : Aside P (k/S*S*S) ((k/S+1)*S*S) false u x :=
    ⟨neg_lt_neg h₁,neg_lt_neg h₂⟩
  rcases point_to_one_global hc hx hu hi hj h₁ h₂ hd with h|h
  · exact ⟨true,Or.inl (mem_filter.mpr ⟨h,hu,ha.sub hc hx hu hstart hab hend⟩)⟩
  exact ⟨false,Or.inr (mem_filter.mpr ⟨h,hx,hb.sub hc hu hx hstart hab hend⟩)⟩

theorem point_pair (hc : Rank.Projection.Clean P) (hs : 0 < S) (hx : x ∈ P) (hu : u ∈ P)
    (hi : k/S*S*S ≤ t) (hj : t ≤ (k/S+1)*S*S) (hne : x ≠ u)
    (hfar : ¬(k/S*S*S ≤ tick P x u ∧ tick P x u < (k/S+1)*S*S))
    (hd : |place P t u-place P t x| ≤ ↑L) :
    ∃ up, u ∈ pool P S L P.card k up x ∨ x ∈ pool P S L P.card k up u := by
  have h₀ : place P (k/S*S*S) x ≠ place P (k/S*S*S) u :=
    fun he => hne (SpanCount.order_inj hc _ hx hu he)
  have h₁ : place P ((k/S+1)*S*S) x ≠ place P ((k/S+1)*S*S) u :=
    fun he => hne (SpanCount.order_inj hc _ hx hu he)
  have h₂ := (flip_iff (up:=true) hc hx hu (hi.trans hj)).not.mp
    (show ¬(x ≠ u ∧ k/S*S*S ≤ tick P x u ∧ tick P x u < (k/S+1)*S*S) from fun h => hfar h.2)
  simp only [position,ite_true] at h₂
  rw [abs_le] at hd
  rcases lt_or_gt_of_ne h₀ with ha|ha
  · exact point_left hc hs hx hu hi hj ha (by omega) hd.2
  obtain ⟨up,hup⟩ := point_left hc hs hu hx hi hj ha (by omega)
    (show place P t x-place P t u ≤ ↑L by omega)
  exact ⟨up,hup.symm⟩

end Directions.BandGap.Lift.Shelves
