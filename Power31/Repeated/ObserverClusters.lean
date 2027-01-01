/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Repeated.ObserverTracks
public import Frontier.Windows.PacketPencils

/-!
# Recovering many neighbours on an actual rich class-line

The buckets are in the current physical column. The two points used
as the charging pair are in the whole initial spatial window.
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw Wiring Angles Angles.Repeated

variable {B : ℝ} {x : State B} {Q : ℤ → ℂ} {v w : ℂ}
  {L a N T R m J : ℕ} {A : ℝ} {d i k : ℤ} {e f : ℤ × ℤ}

def Cluster (x : State B) (Q : ℤ → ℂ) (N R m : ℕ) (e : ℤ × ℤ) : Prop :=
  ∃ X ⊆ Tail.axis N, e.1 ∈ X ∧ m < X.card ∧ ∃ v w : ℂ, ∀ k ∈ X,
    (system B).speed x e.1 = (system B).speed x k ∧
    ((system B).rank x (whenAt x e) k - whereAt x e).natAbs ≤ R*m ∧
    Q k ∈ affineSpan ℝ ({v,w} : Set ℂ)

def miss (x : State B) (Q : ℤ → ℂ) (A : ℝ) (L a N T R m J : ℕ) (d : ℤ) :=
  (tracks x A L a N T d).filter fun e =>
    (system B).LongLine x Q N J e.1 ∧ ¬Cluster x Q N R m e

def key (x : State B) (K : ℕ) (e : ℤ × ℤ) := (whenAt x e, whereAt x e / (K:ℤ))

def taxes (x : State B) (Q : ℤ → ℂ) (N : ℕ) (e : ℤ × ℤ) (p : ℂ × ℂ) :=
  (system B).respects x Q N e.1 p

theorem common_speed (hq : Set.InjOn Q (Tail.axis N : Set ℤ))
    (hv : v ∈ ((system B).peers x i N).image Q)
    (hv' : v ∈ ((system B).peers x k N).image Q) :
    (system B).speed x i = (system B).speed x k := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  obtain ⟨u',hu',he⟩ := mem_image.mp hv'
  obtain ⟨hu,h₁⟩ := mem_filter.mp hu
  obtain ⟨hu',h₂⟩ := mem_filter.mp hu'
  rw [hq hu' hu he] at h₂
  exact h₁.symm.trans h₂

theorem clustered_of_fiber (hq : Set.InjOn Q (Tail.axis N : Set ℤ))
    (hR : 0 < R*m) {U : Finset (ℤ × ℤ)}
    (hu : U ⊆ tracks x A L a N T d) (he : e ∈ U)
    (hk : ∀ f ∈ U, key x (R*m) f = key x (R*m) e)
    (ht : ∀ f ∈ U, taxes x Q N f (v,w)) (hm : m < U.card) :
    Cluster x Q N R m e := by
  have hb (f : ℤ × ℤ) (hf : f ∈ U) : whenAt x f = whenAt x e :=
    congrArg Prod.fst (hk _ hf)
  have hi : Set.InjOn Prod.fst (U : Set (ℤ × ℤ)) := by
    intro f hf g hg heq
    have hh := (hb _ hf).trans (hb _ hg).symm
    exact (mem_tracks.mp (hu hf)).unique (mem_tracks.mp (hu hg)) hh
      (by unfold whereAt; rw [hh,heq])
  refine ⟨U.image Prod.fst,?_,mem_image_of_mem Prod.fst he,
    by rwa [card_image_iff.mpr hi],v,w,?_⟩
  · intro i hi
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hi
    exact (mem_tracks.mp (hu hf)).first
  intro i hi
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hi
  refine ⟨common_speed hq (ht _ he).1 (ht _ hf).1,?_,Flow.respects_line (ht _ hf)⟩
  have hgap : (whereAt x f - whereAt x e).natAbs ≤ R*m :=
    Flow.Bands.bucket_close hR (congrArg Prod.snd (hk _ hf))
  unfold whereAt at hgap
  rw [hb _ hf] at hgap
  exact hgap

theorem few_misses (hq : Set.InjOn Q (Tail.axis N : Set ℤ)) (hR : 0 < R*m)
    (v w : ℂ) :
    (bipartiteBelow (taxes x Q N) (miss x Q A L a N T R m J d) (v,w)).card ≤
      m * ((Tail.axis T) ×ˢ (Tail.axis (T/(R*m)+1))).card := by
  let U := bipartiteBelow (taxes x Q N) (miss x Q A L a N T R m J d) (v,w)
  have hu : U ⊆ tracks x A L a N T d := (filter_subset ..).trans (filter_subset ..)
  refine Flow.Bands.charge (key x (R*m)) ?_ ?_
  · intro e he
    have hv := mem_tracks.mp (hu he)
    dsimp only [key]
    exact mem_product.mpr ⟨mem_Icc.mpr (by have := hv.time;omega),
      Flow.Bands.bucket hR (mem_Icc.mpr (by have := hv.place;omega))⟩
  intro b _
  by_contra! ht
  let V := U.filter fun e => key x (R*m) e = b
  obtain ⟨e,he⟩ : V.Nonempty := card_pos.mp ((Nat.zero_le _).trans_lt ht)
  have hn := (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).2.2
  apply hn
  apply clustered_of_fiber (x:=x) (v:=v) (w:=w) hq hR ((filter_subset ..).trans hu) he _ _ ht
  · intro f hf
    exact (mem_filter.mp hf).2.trans (mem_filter.mp he).2.symm
  exact fun f hf => (mem_filter.mp (mem_filter.mp hf).1).2

theorem misses_bound (hq : Set.InjOn Q (Tail.axis N : Set ℤ)) (hR : 0 < R*m) :
    (miss x Q A L a N T R m J d).card * J^2 ≤
      (Tail.axis N).card^2 * (m * ((Tail.axis T).card * (Tail.axis (T/(R*m)+1)).card)) := by
  have h := card_mul_le_card_mul (taxes x Q N)
    (s:=miss x Q A L a N T R m J d)
    (t:=(Tail.axis N).image Q ×ˢ (Tail.axis N).image Q)
    (m:=J^2)
    (fun _ he => Flow.long_respects (mem_filter.mp he).2.1)
    (fun p _ => few_misses hq hR p.1 p.2)
  apply h.trans
  rw [card_product,card_product,sq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul card_image_le card_image_le)

end Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated
