/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Repeated.ObserverCost
public import Frontier.Windows.DiffuseIntensity

/-!
# Open support conditions and renumbered observations
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw Wiring Angles Angles.Repeated

variable {B : ℝ} {P : ℕ → Finset ℂ} {h : Boards P B} {x : State B}
  {p : ℕ → ℕ} {w : ℕ → Tail.Window} {z u : ℤ → ℝ} {g : ℕ → ℝ}
  {S : ℕ → Sheet B} {i k l j d : ℤ}
  {D L N T H K C a R m q I b : ℕ} {A : ℝ} {t r : ℤ}


def failed (B A : ℝ) (L : ℕ) (d : ℤ) : Set (State B) :=
  {x | ∃ (S : Sheet B) (w : Tail.Window), S.state w = x ∧
    ¬ TwoSided S.points A L (S.pointAt w 0,S.pointAt w d)}

def gate (B A : ℝ) (L : ℕ) (d : ℤ) : Set (State B) := (closure (failed B A L d))ᶜ

theorem gate_open (B A : ℝ) (L : ℕ) (d : ℤ) : IsOpen (gate B A L d) :=
  isClosed_closure.isOpen_compl

theorem read_renumber (hd : Reads x S w) (t r i : ℤ) :
    ∀ᶠ n in atTop, (S n).pointAt (w n + (t,r)) ((system B).renumber x t r i) =
      bead S w n i := by
  filter_upwards [hd.ranks t i] with n hn
  rw [Sheet.rank_at] at hn
  have hw : (S n).board.tag (w n + (t,r)) ((system B).renumber x t r i) =
      (S n).board.tag (w n) i := by
    apply ((S n).board.bij ((w n).1+t)).1
    rw [show (w n).1+t = (w n + (t,r)).1 from rfl,(S n).board.rank_tag]
    change (system B).rank x t i - r + ((w n).2+r) =
      rank (S n).points ((w n).1+t) ((S n).board.tag (w n) i)
    omega
  rw [bead,Sheet.pointAt,hw,Sheet.pointAt]

theorem gate_supported (he : (system B).root x t r ∈ gate B A L d)
    (hi : (system B).renumber x t r i = 0) (hl : (system B).renumber x t r l = d) :
    Supported x A L i l := by
  intro S w hd
  have hc : Tendsto (fun n => (system B).root ((S n).state (w n)) t r) atTop
      (𝓝 ((system B).root x t r)) := by
    simp_rw [system,Paths.root_eq]
    exact (continuous_shift (t,r)).continuousAt.tendsto.comp hd.conv
  filter_upwards [hc.eventually ((gate_open B A L d).mem_nhds he),
    read_renumber hd t r i,read_renumber hd t r l] with n hn h₁ h₂
  rw [hi] at h₁
  rw [hl] at h₂
  by_contra hbad
  apply hn
  exact subset_closure ⟨S n,w n+(t,r),((S n).state_root _ _ _).symm,
    by rwa [h₁,h₂]⟩

def sight (B A : ℝ) (L a C : ℕ) (d : ℤ) : Set (State B) :=
  {x | x ∈ gate B A L d ∧ (system B).Beacon x a 0 0 d ∧
    ∃ k j, (system B).Clear x L 0 0 k d j ∧
      ∀ i ∈ ({0,k,d,j} : Finset ℤ), (system B).BoundedTrack x C i}

theorem sight_unpack (he : (system B).root x t r ∈ sight B A L a C d)
    (hs : (system B).Separated x) :
    (system B).Three x ∧ ¬Injective ((system B).speed x) := by
  obtain ⟨_,_,k,j,hc,_⟩ := he
  obtain ⟨i,hi⟩ := ((system B).renumber_bij x t r).2 0
  obtain ⟨k',rfl⟩ := ((system B).renumber_bij x t r).2 k
  obtain ⟨l,rfl⟩ := ((system B).renumber_bij x t r).2 d
  obtain ⟨j',rfl⟩ := ((system B).renumber_bij x t r).2 j
  have h₁ := (hs.clear L t r i k' l j').mp (by rw [hi];exact hc)
  obtain ⟨⟨hf,hxy,⟨s,_,hxz⟩,⟨s',_,hyz⟩,_⟩,_⟩ := h₁
  exact ⟨⟨i,l,j',hs _ _ _ hxy,hs _ _ _ hxz,hs _ _ _ hyz⟩,fun hj => hf.1.ne (hj hf.2.1)⟩

theorem sight_tracks {t r : ℕ}
    (he : (system B).root x t r ∈ sight B A L a C d)
    (hs : (system B).Separated x) (hs' : (system B).Single x)
    (ht : t < T) (hr : r < T) :
    ∃ e ∈ tracks x A L a ((C+1)*T) T d, whenAt x e = t ∧ whereAt x e = r := by
  obtain ⟨hg,hb,k,j,hc,htb⟩ := he
  obtain ⟨i,hi⟩ := ((system B).renumber_bij x t r).2 0
  obtain ⟨k',rfl⟩ := ((system B).renumber_bij x t r).2 k
  obtain ⟨l,hl⟩ := ((system B).renumber_bij x t r).2 d
  obtain ⟨j',rfl⟩ := ((system B).renumber_bij x t r).2 j
  have h₁ := (hs.clear L t r i k' l j').mp (by rw [hi,hl];exact hc)
  have h₂ : (system B).Beacon x a t i l :=
    Flow.Beacon.unroot (t:=t) (r:=r) (by rw [hi,hl];exact hb)
  have hwhen : whenAt x (i,l) = t := hs'.contact_of h₂.crosses
  have hwhere : whereAt x (i,l) = r := by
    rw [whereAt,hwhen]
    exact sub_eq_zero.mp hi
  rw [←hi,←hl] at htb
  refine ⟨(i,l),mem_tracks.mpr ?_,hwhen,hwhere⟩
  refine ⟨?_,by rw [hwhen];exact h₂,by omega,by omega,?_,gate_supported hg hi hl⟩
  · refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,t,mem_Icc.mpr (by omega),k',?_,j',?_,h₁⟩
    all_goals exact Flow.BoundedTrack.inside (htb _ (by simp)) ht hr
  rw [hwhen,hwhere,add_comm]
  exact sub_eq_iff_eq_add.mp hl

theorem sight_count (hs : (system B).Separated x) (hs' : (system B).Single x) :
    #{v ∈ range T ×ˢ range T | (system B).root x v.1 v.2 ∈ sight B A L a C d} ≤
      (tracks x A L a ((C+1)*T) T d).card := by
  apply card_le_card_of_surjOn (fun e => ((whenAt x e).toNat,(whereAt x e).toNat))
  rintro ⟨t,r⟩ hmem
  obtain ⟨hmem,he⟩ := mem_filter.mp hmem
  obtain ⟨ht,hr⟩ := mem_product.mp hmem
  obtain ⟨e,h₁,ht',hr'⟩ := sight_tracks he hs hs' (mem_range.mp ht) (mem_range.mp hr)
  exact ⟨e,h₁,by simp only [ht',hr',Int.toNat_natCast]⟩

end Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated
