module

public import Directions.Conic.WireCorridor

/-!
# Counting edges by the number of nearby columns they visit
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep
variable {T : ℕ} {U : Finset (Path P r)} {a₀ a₁ : Path P r}
variable {v₀ v₁ : Slot P r} {D Z : Finset (Slot P r)} {L : ℕ}

namespace Board
variable (G : Board P)

theorem traffic_sum (hP : Regular P) (U : Finset (Path P r)) (ht : 0<T) :
    (∑ v∈G.keep U T, (G.traffic U T v).card) ≤ P.card*(24000*T^2) := by
  have he (v) (_ : v∈G.keep U T) :
      (G.traffic U T v).card=∑ i∈range P.card,if i∈G.traffic U T v then 1 else 0 := by
    rw [←card_filter]
    congr 1
    ext i
    exact ⟨fun h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,h⟩,fun h => (mem_filter.mp h).2⟩
  rw [sum_congr rfl he,sum_comm]
  simpa only [card_filter,sum_const,smul_eq_mul,card_range] using
    sum_le_sum (s:=range P.card) fun i _ => G.column_bound hP U ht i

theorem few_targets (U : Finset (Path P r)) (T L i : ℕ) :
    ((G.near U T i).filter fun j => j≠i ∧ (G.stretch U T i j).card<L).card≤2*L := by
  let A := (G.near U T i).filter fun j => j≠i ∧ (G.stretch U T i j).card<L
  let F := A.filter fun j => i<j
  let B := A.filter fun j => ¬i<j
  have hf : F.card ≤ L := by
    rcases F.eq_empty_or_nonempty with hh|hh
    · simp [hh]
    have hk := max'_mem F hh
    have ha := (mem_filter.mp (mem_filter.mp hk).1).2.2
    apply le_trans _ ha.le
    apply card_le_card
    intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hj).1).1,
      Or.inl ⟨(mem_filter.mp hj).2,le_max' F j hj⟩⟩
  have hb : B.card ≤ L := by
    rcases B.eq_empty_or_nonempty with hh|hh
    · simp [hh]
    have hk := min'_mem B hh
    have ha := (mem_filter.mp (mem_filter.mp hk).1).2.2
    apply le_trans _ ha.le
    apply card_le_card
    intro j hj
    have hr := (mem_filter.mp hj).2
    have hs := (mem_filter.mp (mem_filter.mp hj).1).2.1
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hj).1).1,
      Or.inr ⟨min'_le B j hj,by omega⟩⟩
  change A.card≤_
  have : F.card+B.card=A.card := card_filter_add_card_filter_not (fun j => i<j)
  omega

def closePairs (U : Finset (Path P r)) (T L : ℕ) := (range P.card).biUnion fun i =>
  ((G.near U T i).filter fun j => j≠i ∧ (G.stretch U T i j).card<L).image fun j => (i,j)

theorem pairs_bound (U : Finset (Path P r)) (T L : ℕ) :
    (G.closePairs U T L).card ≤ P.card*(2*L) := by
  apply card_biUnion_le.trans
  rw [←card_range P.card,←smul_eq_mul,←sum_const,card_range]
  apply sum_le_sum
  intro i _
  exact card_image_le.trans (G.few_targets U T L i)

end Board

namespace Board
variable (G : Board P)

def short (U : Finset (Path P r)) (T L : ℕ) :=
  (G.keep U T).filter fun v => (G.traffic U T v).card<L

theorem short_le (hP : Regular P) (H : Pack U T) (ht : 0<T) (L : ℕ) :
    (G.short U T L).card ≤ P.card*(2*L)*(2001*T) := by
  let f (v : Slot P r) := (G.source v,G.target v)
  have hf : Set.MapsTo f ↑(G.short U T L) ↑(G.closePairs U T L) := by
    intro v hv
    obtain ⟨hv,hk⟩ := mem_filter.mp hv
    have hs := (G.good hv).1
    have hi := (slot_iff.mp hs).2
    have hne : G.target v≠G.source v := by
      obtain ⟨hl,hr⟩ := link_pair hP hs
      exact fun he => (v.1.distinct hP).ne (by omega : v.2+7<v.2+8) (by omega) (G.inj hr hl he)
    exact mem_biUnion.mpr ⟨G.source v,mem_range.mpr (G.bound _ (link_pair hP hs).1),
      mem_image.mpr ⟨G.target v,mem_filter.mpr ⟨G.distance hP hv,hne,hk⟩,rfl⟩⟩
  have hh (z) (_ : z∈G.closePairs U T L) :
      ((G.short U T L).filter fun v => f v=z).card ≤ 2001*T := by
    apply le_trans _ (G.keep_le hP H ht (G.read z.1,G.read z.2))
    apply card_le_card
    intro v hv
    obtain ⟨hs,hz⟩ := mem_filter.mp hv
    subst z
    have hk : v∈G.keep U T := (mem_filter.mp hs).1
    obtain ⟨h₀,h₁⟩ := link_pair hP (U:=U) (v₀:=v) (G.good hk).1
    refine mem_filter.mpr ⟨hk,?_⟩
    change link v=(G.read (G.col (link v).1),G.read (G.col (link v).2))
    rw [G.right _ h₀,G.right _ h₁]
  rw [card_eq_sum_card_fiberwise hf]
  apply (sum_le_sum hh).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (G.pairs_bound ..)

theorem dichotomy (hP : Regular P) (H : Pack U T) (ht : 0<T) (L : ℕ) :
    L*(G.keep U T).card ≤ L*(P.card*(2*L)*(2001*T)) + P.card*(24000*T^2) := by
  let D := (G.keep U T).filter fun v => ¬ (G.traffic U T v).card < L
  have h : L*D.card ≤ P.card*(24000*T^2) := by
    apply le_trans _ (G.traffic_sum hP U ht)
    apply le_trans _ (sum_le_sum_of_subset (show D⊆G.keep U T from filter_subset ..))
    rw [mul_comm,←smul_eq_mul,←sum_const]
    exact sum_le_sum fun _ hv => le_of_not_gt (mem_filter.mp hv).2
  have he : (G.short U T L).card + D.card=(G.keep U T).card :=
    card_filter_add_card_filter_not _
  rw [←he,mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (G.short_le hP H ht L)) h

end Board

end Wiring

end Directions
