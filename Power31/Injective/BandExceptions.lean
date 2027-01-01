/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.BandStock

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open Rich.Witness

namespace Bands
variable {L : ℝ} {d m n K : ℕ} {J : Finset ℤ}
  {a b : labels x L} {p q r : people x L} {P : Finset (people x L)}

def neighbors (P : Finset (people x L)) (J : Finset ℤ) (p : people x L) :=
  P.filter fun q => ∃ a : labels x L, a.val ∈ J ∧ joins x L p q a

def bad (P : Finset (people x L)) (J : Finset ℤ) (m : ℕ) :=
  P.filter fun p => 2*m ≤ (neighbors P J p).card

theorem bad_small (hx : Drawn x) (hm : moment P J ≤ m^2) :
    m*(bad P J m).card ≤ mass P J := by
  let X := bad P J m
  let A : Class x L → Finset (people x L) := fun C => C.2 ∩ X
  have hs := separated hx P J
  have hs' : Separated (classes P J) A :=
    hs.of_subset fun _ _ => inter_subset_left
  have ha : ∀ C ∈ classes P J, A C ⊆ X := fun _ _ => inter_subset_right
  refine exceptional hs' ha ?_ hm
  refine ray_lower (cover:=neighbors P J) (fun _ hp => (mem_filter.mp hp).2) ?_
  intro p hp q hq
  obtain ⟨hq,a,ha,he⟩ := mem_filter.mp hq
  obtain ⟨C,hC,_,hp',hq'⟩ := occurs (mem_filter.mp hp).1 hq ha he
  exact ⟨C,hC,mem_inter.mpr ⟨hp',hp⟩,hq'⟩

variable {A N : ℕ}

def core (x : State B) (L R : ℝ) (A n : ℕ) : Finset (people x L) :=
  ((Tail.axis (A*n)).subtype fun i => i ∈ people x L).filter (fun p => |high x L p| ≤ R*n)

def tags (x : State B) (L R : ℝ) (A n d K : ℕ) : Finset ℤ :=
  (Column.light L d K x (A*n)).filter (fun t => |time x t| ≤ R*n)

variable {R : ℝ}

theorem core_axis (hp : p ∈ core x L R A n) : p.val ∈ Tail.axis (A*n) :=
  mem_subtype.mp (mem_filter.mp hp).1

theorem core_iff (h : Ranges x L R A n) : p ∈ core x L R A n ↔ |high x L p| ≤ R*n :=
  ⟨fun hp => (mem_filter.mp hp).2,
    fun hp => mem_filter.mpr ⟨mem_subtype.mpr (h.origin _ hp),hp⟩⟩

theorem core_ranks (h : Ranges x L R A n) :
    InRanks (core x L R A n) (tags x L R A n d K) (A*n) :=
  fun t ht p hp => h.shifted t (mem_filter.mp ht).2 p ((core_iff h).mp hp)

theorem tags_iff (h : Ranges x L R A n) :
    a.val ∈ tags x L R A n d K ↔ |whenAt x L a| ≤ R*n ∧ a ∉ stock x L d K := by
  constructor
  · intro h'
    obtain ⟨ht,hh⟩ := mem_filter.mp h'
    exact ⟨hh,(mem_filter.mp ht).2.2⟩
  rintro ⟨ht,hn⟩
  obtain ⟨i,k,_,hk⟩ := active a
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨h.times _ ht,⟨_,_,
    (Column.link_row x a i k).mpr ⟨i.property,k.property,hk⟩⟩,hn⟩,ht⟩

theorem bound_mass (hx : Drawn x) (h : Ranges x L R A n)
    {s : ℕ} (hb : Column.Budget L x A n d K s) :
    s*(d+1)*mass (core x L R A n) (tags x L R A n d K) ≤ n^2 := by
  apply le_trans _ hb.sites
  apply Nat.mul_le_mul_left
  exact (class_weight hx (core_ranks h)).trans (sum_le_sum_of_subset (filter_subset _ _))

theorem bound_tags {s : ℕ} (hb : Column.Budget L x A n d K s) :
    s*(tags x L R A n d K).card ≤ n :=
  (Nat.mul_le_mul_left _ (card_filter_le _ _)).trans hb.tags

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
