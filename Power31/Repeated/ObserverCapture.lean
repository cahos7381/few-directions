/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Repeated.ObserverClusters

/-!
# A captured class-line incurs a finite observer charge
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
  {D L N T H K C a R m q I b : ℕ} {A : ℝ} {J : ℕ}


theorem injective_read (hd : Reads x S w) (N : ℕ) :
    ∀ᶠ n in atTop, Set.InjOn (bead S w n) (Tail.axis N : Set ℤ) := by
  suffices aux : ∀ᶠ n in atTop, ∀ i ∈ Tail.axis N, ∀ k ∈ Tail.axis N,
      bead S w n i = bead S w n k → i = k by
    filter_upwards [aux] with n hn i hi k hk e
    exact hn _ hi _ hk e
  apply (eventually_all_finset _).mpr
  intro i hi
  apply (eventually_all_finset _).mpr
  intro k hk
  by_cases he : i = k
  · exact Eventually.of_forall fun _ _ => he
  filter_upwards [hd.ne he] with n hn hq
  exact (hn hq).elim

theorem Trial.captured (hd : Trial h x L a R m q I b A p w z u g)
    (hs : SlowLines P D) (ha : 0 < a) (hr : 0 < R) (hm : 0 < m)
    (he : Tracked x A L a N T d (i,l)) :
    ∀ᶠ n in atTop, let Q := bead (sheet h ∘ p) w n
      Cluster x Q N R m (i,l) → (Q i,Q l) ∈ linesAt P L a R m A (p n) := by
  let U := (Tail.axis N).filter fun k =>
    (system B).speed x i = (system B).speed x k ∧ i ≠ k ∧
    ((system B).rank x (whenAt x (i,l)) k - whereAt x (i,l)).natAbs ≤ R*m
  have steps : ∀ᶠ n in atTop, ∀ k ∈ U, let Q := bead (sheet h ∘ p) w n
      Q k ∈ P (p n) ∧ Q i ≠ Q k ∧
      m^2 ≤ length (P (p n)) (Q i,Q k) (Q l) ∧
      length (P (p n)) (Q i,Q k) (Q l) ≤ horizon P (p n) ∧
      Mark (P (p n)) a R m (Q i,Q l) (Q k) := by
    apply (eventually_all_finset _).mpr
    intro k hk
    obtain ⟨_,hv,hn,hgap⟩ := mem_filter.mp hk
    filter_upwards [hd.data.mem k,hd.data.ne hn,
      hd.control hs hv hn he.beacon.crosses (m^2),marked hd.toRealRead he.beacon ha hr hm hv hn hgap]
      with n h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃.1,h₃.2,h₄⟩
  filter_upwards [steps,hd.data.mem i,hd.data.mem l,hd.data.ne he.beacon.crosses.ne,
    he.support _ _ hd.data,injective_read hd.data N] with n h₁ hi hl hne htwo hinj
  let Q := bead (sheet h ∘ p) w n
  dsimp only
  intro hc
  obtain ⟨X,hX,hix,hmx,v,v',hx⟩ := hc
  let Y := X.erase i
  let Z := Y.image Q
  have hy : Y ⊆ U := by
    intro k hk
    obtain ⟨hne,hk⟩ := mem_erase.mp hk
    exact mem_filter.mpr ⟨hX hk,(hx k hk).1,hne.symm,(hx k hk).2.1⟩
  have hZ : m ≤ Z.card := by
    have h : Set.InjOn Q (Y : Set ℤ) := hinj.mono (fun _ hk => hX (mem_erase.mp hk).2)
    rw [show Z = Y.image Q from rfl,card_image_iff.mpr h,card_erase_of_mem hix]
    omega
  have hsub : Z ⊆ P (p n) := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    exact (h₁ k (hy hk)).1
  obtain ⟨r,hr',hmax⟩ := exists_max_image Z (Angles.reach (Q i))
    (card_pos.mp (hm.trans_le hZ))
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hr'
  obtain ⟨hmem,hne',ht,hb,hmark⟩ := h₁ k (hy hk)
  refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨hi,hl,hne⟩,htwo,Q k,hmem,hne',ht,hb,hmark,Z,hsub,
    hr',hZ,?_⟩
  intro r hr
  obtain ⟨k',hk',rfl⟩ := mem_image.mp hr
  have hn := (h₁ k' (hy hk')).2.1
  refine ⟨hn,?_,hmax _ hr⟩
  have hcol := collinear_triple_of_mem_affineSpan_pair (hx _ hix).2.2
    (hx k' (mem_erase.mp hk').2).2.2 (hx k (mem_erase.mp hk).2).2.2
  change tick _ (Q i) (Q k') = tick _ (Q i) (Q k)
  rw [tick,tick,slope,slope,(collinear_iff_code hn hne').mp hcol]

theorem Trial.charged (hd : Trial h x L a R m q I b A p w z u g)
    (hs : SlowLines P D) (ha : 0 < a) (hr : 0 < R) (hm : 0 < m)
    (he : Tracked x A L a N T d (i,l)) :
    ∀ᶠ n in atTop, let Q := bead (sheet h ∘ p) w n
      Cluster x Q N R m (i,l) →
      (Q i,Q l) ∈ bill (linesAt P L a R m A (p n)) (site (P (p n))) (w n) T := by
  have ht : (whenAt x (i,l)).natAbs ≤ T := by
    have := he.time
    omega
  have hp : (whereAt x (i,l)).natAbs ≤ T := by
    have := he.place
    omega
  filter_upwards [hd.captured hs ha hr hm he,read_bill (F:=linesAt P L a R m A ∘ p)
    hd.data he.beacon.crosses ht hp] with n h₁ h₂
  dsimp only
  exact fun hc => h₂ (h₁ hc)

theorem Trial.count (hd : Trial h x L a R m q I b A p w z u g)
    (hs : SlowLines P D) (ha : 0 < a) (hr : 0 < R) (hm : 0 < m)
    (hc : Covers x N T H I) (ht : 0 < T) (K C J : ℕ) (d : ℤ) :
    ∀ᶠ n in atTop, let Q := bead (sheet h ∘ p) w n
      q * (tracks x A L a N T d).card <
        q * ((system B).unpaired x Q L N T H K C J).card +
        q * (miss x Q A L a N T R m J d).card + T^2 := by
  let F := tracks x A L a N T d
  let G := fun n => bill (linesAt P L a R m A (p n)) (site (P (p n))) (w n) T
  have hforce := (eventually_all_finset F).mpr (fun e he =>
    hd.forced hs hc ha (mem_tracks.mp he) K C J)
  have hcost := (eventually_all_finset F).mpr (fun e he =>
    hd.charged hs ha hr hm (mem_tracks.mp he))
  filter_upwards [hforce,hcost,injective_read hd.data N] with n hforce hcost hinj
  let Q := bead (sheet h ∘ p) w n
  let U := (system B).unpaired x Q L N T H K C J
  let V := miss x Q A L a N T R m J d
  let W := F.filter fun e => Flow.paired Q e ∈ G n
  have hb : W.card ≤ (G n).card := by
    apply card_le_card_of_injOn (Flow.paired Q) (fun _ he => (mem_filter.mp he).2)
    intro e he f hf hEq
    have hx := mem_tracks.mp (mem_filter.mp he).1
    have hy := mem_tracks.mp (mem_filter.mp hf).1
    exact Prod.ext (hinj hx.first hy.first (congrArg Prod.fst hEq))
      (hinj hx.second hy.second (congrArg Prod.snd hEq))
  have hsub : F ⊆ U ∪ V ∪ W := by
    intro e he
    by_cases hmat : (system B).Matched x Q L N T H K C J e.1 e.2
    · by_cases hcl : Cluster x Q N R m e
      · exact mem_union_right _ (mem_filter.mpr ⟨he,hcost e he hcl⟩)
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
        ⟨he,hforce e he hmat,hcl⟩))
    exact mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨(mem_tracks.mp he).event,hmat⟩))
  have hw : F.card ≤ U.card + V.card + (G n).card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) hb))
  calc
    q * F.card ≤ q * (U.card + V.card + (G n).card) := Nat.mul_le_mul_left q hw
    _ = q * U.card + q * V.card + q * (G n).card := by rw [mul_add,mul_add]
    _ < _ := Nat.add_lt_add_left (hd.budget n T ht) _

end Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated
