/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.PacketPairCount

/-!
# Ordering the crossings of any two classes
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

variable {P : Flow Ω} {ω : Ω} {i j k x y z t : ℤ} {Q D : ℤ → ℂ} {N J : ℕ} {G : Set ℂ}

theorem Single.contact_of (hs : P.Single ω) (h : P.Swap ω t i j) :
    P.contact ω i j = t := by
  have he : ∃ t, P.Swap ω t i j := ⟨_,h⟩
  rw [contact,dite_eq_left he]
  exact hs he.choose_spec h

theorem Single.agree (hs : P.Single ω) (i j : ℤ) :
    P.contact ω i j = P.contact ω j i := by
  by_cases he : ∃ t, P.Swap ω t i j
  · obtain ⟨t,ht⟩ := he
    rw [hs.contact_of ht,hs.contact_of ht.symm]
  have hh : ¬∃ t, P.Swap ω t j i := fun ⟨t,h⟩ => he ⟨t,h.symm⟩
  simp [contact,he,hh]

theorem Travelling.before (hd : P.Travelling ω) (hs : P.Single ω)
    (hv : P.speed ω i < P.speed ω j) (t : ℤ) :
    P.rank ω t j < P.rank ω t i ↔ t ≤ P.contact ω i j := by
  have ht := Tendsto.eventually_lt (hd i) (hd j) hv
  obtain ⟨r,hr,hr₁,hr₂,hr₃⟩ := ((ht.filter_mono atTop_le_cofinite).and
    ((eventually_gt_atTop (0:ℤ)).and
    ((eventually_gt_atTop t).and (eventually_gt_atTop (P.contact ω i j))))).exists
  have hr' : P.rank ω r i < P.rank ω r j := by
    have h' := (div_lt_div_iff_of_pos_right (show (0:ℝ)<r by exact_mod_cast hr₁)).mp hr
    exact_mod_cast h'
  have h := hs.flip_iff hr₂.le (hd.contacts hv.ne)
  unfold Flip at h
  omega

theorem Separated.ranks (he : P.Separated ω) (hv : P.speed ω i = P.speed ω j)
    (h : i ≤ j) (t : ℤ) : P.rank ω t i ≤ P.rank ω t j := by
  rcases h.eq_or_lt with h|h
  · exact h ▸ le_rfl
  simpa only [renumber,sub_zero] using ((he.order hv t 0).mpr h).le

theorem Travelling.contacts_mono (hd : P.Travelling ω) (hs : P.Single ω)
    (he : P.Separated ω) (hv : P.speed ω i = P.speed ω j) (h : i ≤ j)
    (hu : P.speed ω i < P.speed ω y) : P.contact ω i y ≤ P.contact ω j y := by
  rw [hd.before hs (hv ▸ hu) _ |>.symm]
  exact ((hd.before hs hu _).mpr le_rfl).trans_le (he.ranks hv h _)

theorem Travelling.contacts_anti (hd : P.Travelling ω) (hs : P.Single ω)
    (he : P.Separated ω) (hv : P.speed ω i = P.speed ω j) (h : i ≤ j)
    (hu : P.speed ω y < P.speed ω i) : P.contact ω j y ≤ P.contact ω i y := by
  rw [hs.agree j,hs.agree i,←hd.before hs hu]
  exact (he.ranks hv h _).trans_lt ((hd.before hs (hv ▸ hu) _).mpr le_rfl)

def BetweenRows (v : ℤ → ℝ) (f : ℤ → ℤ → ℤ) :=
  ∀ ⦃i j k y : ℤ⦄, v i = v j → v j = v k → v j ≠ v y → i ≤ j → j ≤ k →
    min (f i y) (f k y) ≤ f j y ∧ f j y ≤ max (f i y) (f k y)

theorem Travelling.between_rows (hd : P.Travelling ω) (hs : P.Single ω)
    (he : P.Separated ω) : BetweenRows (P.speed ω) (P.contact ω) := by
  intro i j k y hv hw hu hij hjk
  rcases lt_or_gt_of_ne hu with h|h
  · exact ⟨(min_le_left ..).trans (hd.contacts_mono hs he hv hij (hv.symm ▸ h)),
      (hd.contacts_mono hs he hw hjk h).trans (le_max_right ..)⟩
  exact ⟨(min_le_right ..).trans (hd.contacts_anti hs he hw hjk h),
    (hd.contacts_anti hs he hv hij (hv.symm ▸ h)).trans (le_max_left ..)⟩

theorem RayPlot.hidden (hp : P.RayPlot ω J N Q D G) (he : P.Separated ω)
    (hx : x ∈ Tail.axis N) (hy : y ∈ Tail.axis N) (hz : z ∈ Tail.axis N)
    (hxz : P.speed ω x ≠ P.speed ω z) (hxy : P.speed ω x = P.speed ω y)
    (hn : x ≠ y) : ¬ Collinear ℝ ({Q x,Q y,Q z} : Set ℂ) := by
  have hxz' := ne_of_apply_ne _ hxz
  rw [collinear_iff_code (hp.injective.ne hx hy hn) (hp.injective.ne hx hz hxz')]
  intro h
  obtain ⟨t,_,ht⟩ := hp.trace hx hz hy hxz' hn (hp.visible hx hz hxz) h.symm
  exact he t x y ht hxy

theorem RayPlot.injective_contact (hp : P.RayPlot ω J N Q D G) (he : P.Separated ω)
    (hd : P.Travelling ω) (hx : x ∈ Tail.axis N) (hy : y ∈ Tail.axis N)
    (hz : z ∈ Tail.axis N) (hxy : P.speed ω x ≠ P.speed ω y)
    (hyz : P.speed ω y = P.speed ω z) (hh : P.contact ω x y = P.contact ω x z) : y=z := by
  by_contra hn
  apply hp.hidden he hy hz hx hxy.symm hyz hn
  rw [show ({Q y,Q z,Q x} : Set ℂ) = {Q x,Q y,Q z} by rw [Set.pair_comm (Q z),Set.insert_comm (Q y)]]
  have hxz : P.speed ω x ≠ P.speed ω z := hxy.trans_eq hyz
  rw [collinear_iff_code (hp.injective.ne hx hy (ne_of_apply_ne _ hxy))
    (hp.injective.ne hx hz (ne_of_apply_ne _ hxz))]
  rw [hp.reads hx hy (hd.contacts hxy),hp.reads hx hz (hd.contacts hxz),hh]

end Flow

end Directions.BandGap.Lift.Rank.Wild
