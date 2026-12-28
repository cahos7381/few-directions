module

public import Directions.Conic.SectorInterval

/-!
# Ordered teams and monotone crossing times
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

variable {α β : Type*} {A : Finset α} {B : Finset β} {r : ℕ}

variable {P U V : Finset ℂ} {x y z : ℂ} {i j : ℕ}

theorem rank_lt_iff (hp : Regular P) (hx : x ∈ P) (hy : y ∈ P) :
    place P i x < place P i y ↔ precedes P i x y := by
  refine ⟨fun h => ?_,hp.earlier hx hy⟩
  obtain ⟨s,hs⟩ := hp.ordered i
  refine (hs x hx y hy).mpr ?_
  rcases lt_trichotomy (level s x) (level s y) with h₁|h₁|h₁
  · exact h₁
  · have he : place P i x = place P i y := by
      unfold place
      congr 2
      apply filter_congr
      intro a ha
      rw [hs a ha x hx,hs a ha y hy,h₁]
    exact False.elim (h.ne he)
  exact False.elim (h.not_ge (hp.earlier hy hx ((hs y hy x hx).mpr h₁)).le)

def meeting (P : Finset ℂ) (i j : ℕ) (x y : ℂ) :=
  x.re < y.re ∧ i ≤ tick P x y ∧ tick P x y < j

theorem meeting_iff (hp : Regular P) (hx : x ∈ P) (hy : y ∈ P) (hij : i ≤ j) :
    meeting P i j x y ↔ place P i x < place P i y ∧ place P j y < place P j x := by
  rw [rank_lt_iff hp hx hy,rank_lt_iff hp hy hx]
  unfold precedes meeting
  rw [tick_symm P y x]
  constructor
  · rintro ⟨h,h',h''⟩
    exact ⟨Or.inl ⟨h,h'⟩,Or.inr ⟨h,h''⟩⟩
  rintro ⟨⟨h,h'⟩|⟨h,h'⟩,⟨g,g'⟩|⟨g,g'⟩⟩
  · exact False.elim (h.not_ge g.le)
  · exact ⟨h,h',g'⟩
  · omega
  exact False.elim (h.not_ge g.le)

def still (P U : Finset ℂ) (i j : ℕ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬ (i ≤ tick P x y ∧ tick P x y < j)

theorem still_le (hp : Regular P) (hu : U ⊆ P) (hij : i ≤ j) (h : still P U i j)
    (hx : x ∈ U) (hy : y ∈ U) (he : place P i x ≤ place P i y) :
    place P j x ≤ place P j y := by
  by_contra! hc
  have hn : x ≠ y := by
    intro e
    subst y
    exact lt_irrefl _ hc
  have hl : place P i x < place P i y :=
    he.lt_of_ne (fun e => hn (hp.place_inj i (hu hx) (hu hy) e))
  exact h x hx y hy hn ((meeting_iff hp (hu hx) (hu hy) hij).mpr ⟨hl,hc⟩).2

def segment (P U W : Finset ℂ) (i : ℕ) : Prop :=
  ∀ x ∈ W, ∀ y ∈ U, ∀ z ∈ W, place P i x ≤ place P i y → place P i y ≤ place P i z → y ∈ W

theorem meeting_rectangle (hp : Regular P) (hu : U ⊆ P) (hv : V ⊆ P)
    (hij : i ≤ j) (su : still P U i j) (sv : still P V i j) (hr : 0 < r)
    (hd : (U.card+V.card)*(r-1) <
      ∑ a ∈ U, (V.filter (meeting P i j a)).card) :
    ∃ X ⊆ U, ∃ Y ⊆ V, r ≤ X.card ∧ r ≤ Y.card ∧
      (∀ x ∈ X, ∀ y ∈ Y, meeting P i j x y) ∧ segment P U X i ∧ segment P V Y i := by
  have hrow : ∀ a ∈ U, ∀ b ∈ V, ∀ c ∈ V, ∀ d ∈ V,
      place P i b ≤ place P i c → place P i c ≤ place P i d →
      meeting P i j a b → meeting P i j a d → meeting P i j a c := by
    intro a ha b hb c hc d hD hbc hcd hab had
    rw [meeting_iff hp (hu ha) (hv hb) hij] at hab
    rw [meeting_iff hp (hu ha) (hv hD) hij] at had
    rw [meeting_iff hp (hu ha) (hv hc) hij]
    exact ⟨hab.1.trans_le hbc,lt_of_le_of_lt (still_le hp hv hij sv hc hD hcd) had.2⟩
  obtain ⟨X,hX,Y,hY,hx,hy,hxy,hs⟩ := row_rectangle (meeting P i j) (place P i) hrow hr hd
  let W := U.filter fun x => ∀ y ∈ Y, meeting P i j x y
  have hW : X ⊆ W := fun a ha => mem_filter.mpr ⟨hX ha,hxy a ha⟩
  refine ⟨W,filter_subset _ _,Y,hY,hx.trans (card_le_card hW),hy,fun x h => (mem_filter.mp h).2,
    ?_,hs⟩
  intro a ha b hb c hc hab hbc
  obtain ⟨hau,ha'⟩ := mem_filter.mp ha
  obtain ⟨hcu,hc'⟩ := mem_filter.mp hc
  refine mem_filter.mpr ⟨hb,?_⟩
  intro y hyy
  have ha₀ := (meeting_iff hp (hu hau) (hv (hY hyy)) hij).mp (ha' y hyy)
  have hc₀ := (meeting_iff hp (hu hcu) (hv (hY hyy)) hij).mp (hc' y hyy)
  rw [meeting_iff hp (hu hb) (hv (hY hyy)) hij]
  exact ⟨lt_of_le_of_lt hbc hc₀.1,ha₀.2.trans_le (still_le hp hu hij su hau hb hab)⟩


theorem still_lt (hp : Regular P) (hu : U ⊆ P) (h : still P U i j)
    (hx : x ∈ U) (hy : y ∈ U) (he : place P i x < place P i y)
    {t : ℕ} (hit : i ≤ t) (htj : t ≤ j) : place P t x < place P t y := by
  have ht : still P U i t := fun a ha b hb hn hq =>
    h a ha b hb hn ⟨hq.1,hq.2.trans_le htj⟩
  have hne : place P t x ≠ place P t y := fun e =>
    he.ne (congrArg (place P i) (hp.place_inj t (hu hx) (hu hy) e))
  exact (still_le hp hu hit ht hx hy he.le).lt_of_ne hne

theorem tick_row (hp : Regular P) (hv : V ⊆ P) (sv : still P V i j)
    (hx : x ∈ P) (hy : y ∈ V) (hz : z ∈ V)
    (hxy : meeting P i j x y) (hxz : meeting P i j x z)
    (hyz : place P i y < place P i z) : tick P x y < tick P x z := by
  by_contra! h
  have hab : place P (tick P x z) x < place P (tick P x z) y :=
    hp.earlier hx (hv hy) (.inl ⟨hxy.1,h⟩)
  have hbc := still_lt hp hv sv hy hz hyz hxz.2.1 hxz.2.2.le
  have hac := (hp.right_step (show Edge P (tick P x z) x z from
    ⟨hx,hv hz,fun e => hxz.1.ne (congrArg Complex.re e),rfl⟩) hxz.1).2.2
  omega

theorem tick_column (hp : Regular P) (hu : U ⊆ P) (su : still P U i j)
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ P)
    (hxz : meeting P i j x z) (hyz : meeting P i j y z)
    (hxy : place P i x < place P i y) : tick P y z < tick P x z := by
  by_contra! h
  have hab := still_lt hp hu su hx hy hxy hxz.2.1 hxz.2.2.le
  have hbc : place P (tick P x z) y < place P (tick P x z) z :=
    hp.earlier (hu hy) hz (.inl ⟨hyz.1,h⟩)
  have hac := (hp.right_step (show Edge P (tick P x z) x z from
    ⟨hu hx,hz,fun e => hxz.1.ne (congrArg Complex.re e),rfl⟩) hxz.1).2.2
  omega

end Directions.Wiring.Sectors
