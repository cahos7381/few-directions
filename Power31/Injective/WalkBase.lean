/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.WalkCenter

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}

open _root_.Lift30
namespace Walking

variable {L M : ℝ}

theorem live_at (x : State B) (L : ℝ) (j a : ℤ) :
    Column.Live L ((system B).root x j a) ↔ j ∈ labels x L := by
  have he : (system B).root x j a = (system B).space.move a (Column.row x j) := by
    rw [Column.row,Flow.root,Flow.root,(system B).space.zero]
  rw [he]
  constructor
  · rintro ⟨i,k,h⟩
    obtain ⟨p,hp⟩ := ((system B).bij x j).2 (i+a)
    obtain ⟨q,hq⟩ := ((system B).bij x j).2 (k+a)
    rw [Column.link_space,←hp,←hq,Column.link_row] at h
    exact ⟨⟨p,h.1⟩,⟨q,h.2.1⟩,h.2.2⟩
  rintro ⟨p,q,h⟩
  refine ⟨(system B).rank x j p-a,(system B).rank x j q-a,?_⟩
  rw [Column.link_space,sub_add_cancel,sub_add_cancel,Column.link_row]
  exact ⟨p.property,q.property,h⟩

theorem sees (x : State B) (L : ℝ) (j i : ℤ) :
    (0:ℤ) ∈ people ((system B).root x j ((system B).rank x j i)) L ↔ i ∈ people x L := by
  have he := velocity_root x j ((system B).rank x j i) i
  rw [sub_self] at he
  simp only [people,Set.mem_ofPred_eq,he]

theorem signal_at {x : State B} (hc : ∀ t i, center L ((system B).root x t i) = center L x)
    (j : ℤ) (i : people x L) :
    signal L ((system B).root x j ((system B).rank x j i)) = along x L i-center L x := by
  have he := velocity_root x j ((system B).rank x j i) i
  rw [sub_self] at he
  have hi : |velocity x i| < L := i.property
  rw [signal,wave,mass,hc,he,ite_eq_left hi,ite_eq_left hi,mul_one]
  rfl

abbrev Base := Bool × Bool × Second.Bounded 2

def notice (L : ℝ) (x : State B) : Base :=
  (if (0:ℤ) ∈ people x L then true else false,
    if Column.Live L x then true else false,Second.clip 2 (signal L x))

theorem notice_measurable (h : (system B).Stationary μ) (L : ℝ) :
    Measurable (notice (B:=B) L) := by
  have he : Measurable (fun x : State B => Second.clip 2 (signal L x)) := by
    apply Measurable.subtype_mk
    change Measurable (fun x : State B => (Second.clip 2 (signal L x):ℝ))
    simp_rw [fun x => Second.clip_eq (signal_bound L x)]
    exact signal_measurable h _
  exact (Measurable.ite (Column.people_measurable h L 0) measurable_const measurable_const).prodMk
    ((Measurable.ite (Column.live_measurable h L) measurable_const measurable_const).prodMk he)

theorem notice_in (x : State B) (L : ℝ) :
    (notice L x).1 = true ↔ (0:ℤ) ∈ people x L := by simp [notice]

theorem notice_live (x : State B) (L : ℝ) :
    (notice L x).2.1 = true ↔ Column.Live L x := by simp [notice]

theorem notice_signal (x : State B) (L : ℝ) :
    ((notice L x).2.2:ℝ) = signal L x := Second.clip_eq (signal_bound ..)

end Walking
end Drawing
end Directions.BandGap.Lift.Rank.Wild
