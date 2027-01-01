/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.KitCenter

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
open Rich.Witness

namespace Bands
variable {L : ℝ} {d m n K : ℕ} {J : Finset ℤ}
  {a b : labels x L} {p q r : people x L} {P : Finset (people x L)}

variable {Z S : ℝ}

namespace Kit
variable {D : Kit x L} {n : ℕ}

variable {W : Set (labels x L)} {Y : Set (people x L)} {C : Fin 6 → Finset (people x L)}
  {i₀ i₁ i₂ : Fin 6} {f : Fin 6 → people x L}

abbrev Central (D : Kit x L) (n : ℕ) :=
  Pools D n (D.offset (D.middle n)) (D.middle n)

theorem repair_partner (h : D.Stage n) (H : D.Central n C)
    {i : Fin 6} (hp : p ∈ C i) (hq : q ∈ C i) (hne : p ≠ q)
    (he : joins x L r p a) (he' : joins x L r q a) :
    a ∈ D.repaired :=
  Or.inr ⟨p,q,hne,D.drawn.join he he' hne,cover_in_pool h H hp hq⟩

theorem repair_small (h : D.Stage n) (H : D.Central n C) (z : people x L) (i : Fin 6) :
    (D.miss D.repaired (D.middle n) (C i) z).card ≤ D.width n := by
  let f := fun p : people x L => (system B).timeOf x z p
  let M := D.miss D.repaired (D.middle n) (C i) z
  have edge (p : people x L) (hp : p ∈ M) :
      ∃ a : labels x L, joins x L z p a ∧ f p = a.val ∧ a.val ∈ D.lights n ∧ a ∉ D.repaired := by
    obtain ⟨_,hne,hv,hn⟩ := mem_filter.mp hp
    obtain ⟨a,ha⟩ := D.drawn.edges hne
    obtain ⟨hb,ht⟩ := hit h (center h) hv ha
    have hr : a ∉ D.repaired := fun hh => hn ⟨a,hh,ha,hb⟩
    exact ⟨a,ha,D.drawn.single.timeOf_eq ha,
      (tags_iff h.ranges).mpr ⟨ht,fun hw => hr (.inl hw)⟩,hr⟩
  apply le_trans _ h.narrow
  apply card_le_card_of_injOn f
  · intro p hp
    obtain ⟨a,_,he,ht,_⟩ := edge p hp
    exact he.symm ▸ ht
  intro p hp q hq he
  obtain ⟨a,ha,ea,_,hne⟩ := edge p hp
  obtain ⟨b,hb,eb,_,_⟩ := edge q hq
  have e : a = b := Subtype.ext (ea.symm.trans (he.trans eb))
  subst b
  by_contra hh
  exact hne (repair_partner h H (mem_filter.mp hp).1 (mem_filter.mp hq).1 hh ha hb)

theorem cover (D : Kit x L) (p q r : people x L) :
    frame x L D.repaired {p,q,r} := by
  have ht : Tendsto (fun n : ℕ => 13*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  obtain ⟨n,h,hp,hq,hr⟩ := (D.stages.and ((ht.eventually (eventually_ge_atTop |high x L p|)).and
    ((ht.eventually (eventually_ge_atTop |high x L q|)).and
      (ht.eventually (eventually_ge_atTop |high x L r|))))).exists
  obtain ⟨C,hC⟩ := pools h (center h)
  obtain ⟨f,hf⟩ := hC.select h (center h) (W:=D.repaired) (fun _ hh => .inl hh)
    (h.mid_aim hp) (h.mid_aim hq) (h.mid_aim hr) (fun z _ i =>
      (repair_small h hC z i).trans (Nat.le_mul_of_pos_left _ (by decide)))
  exact hf.marked (Set.Subset.refl _) (fun _ hh _ => hh)

theorem repair (D : Kit x L) :
    Exact.Repair (along x L) (high x L) (whenAt x L) (joins x L) D.W D.start :=
  ⟨seed_finite D.drawn.toNormal _,active,fun _ _ _ => edge_ne,D.shorten,D.cover⟩

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
