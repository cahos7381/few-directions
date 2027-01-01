/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Repeated.ObserverReady

/-!
# Physical slots and exclusions at fixed offsets
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw Wiring
open Projection (point point_spec spot point_place place_live)

variable {B : ℝ} {P : ℕ → Finset ℂ} {h : Boards P B}
  {x : State B} {S : ℕ → Sheet B} {p : ℕ → ℕ} {w : ℕ → Tail.Window}
  {z u : ℤ → ℝ} {g : ℕ → ℝ} {i k l j c : ℤ}
  {L a R m q I b : ℕ} {A : ℝ}

theorem read_slot (hd : Reads x S w) (j i : ℤ) :
    ∀ᶠ n in atTop, Angles.OneSide.slot (S n).points (col S w n j) (bead S w n i) =
      (w n).2 + (system B).rank x j i := by
  filter_upwards [hd.ranks j i,hd.flags (0,i)] with n hr hi
  rw [Sheet.rank_at,rank_eq ((S n).member _ _ hi)] at hr
  unfold Angles.OneSide.slot col bead Sheet.pointAt
  omega

theorem read_site (hd : Reads x S w) (hs : (system B).Swap x j i l) :
    ∀ᶠ n in atTop, site (S n).points (bead S w n i,bead S w n l) =
      w n + (j,(system B).rank x j i) := by
  filter_upwards [hd.cut_eq hs,hd.valid j,read_slot hd j i] with n hc hv hr
  unfold site
  change ((cut S w n i l:ℤ) - Projection.Raw.first (S n).points,
    Angles.OneSide.slot (S n).points (cut S w n i l) (bead S w n i)) = _
  rw [hc,hr]
  unfold col
  rw [column_eq hv]
  have := hv.1
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Nat.cast_add]
  omega

theorem read_bill {F : ℕ → Finset (ℂ × ℂ)} {T : ℕ} (hd : Reads x S w)
    (hs : (system B).Swap x j i l) (ht : j.natAbs ≤ T)
    (hr : ((system B).rank x j i).natAbs ≤ T) :
    ∀ᶠ n in atTop, (bead S w n i,bead S w n l) ∈ F n →
      (bead S w n i,bead S w n l) ∈ bill (F n) (site (S n).points) (w n) T := by
  filter_upwards [read_site hd hs] with n hn he
  refine mem_filter.mpr ⟨he,?_⟩
  rw [hn]
  simp only [square,mem_product,mem_Icc,Prod.fst_add,Prod.snd_add]
  omega

theorem skip_fixed {U : ℕ → Finset (ℂ × ℂ)} (hd : Reads x S w)
    (hu : ∀ n, w n ∉ excluded (S n).points I (U n))
    (hs : (system B).Swap x j i l) (hj : j.natAbs ≤ I) (hi : i.natAbs ≤ I) :
    ∀ᶠ n in atTop, (bead S w n i,bead S w n l) ∉ U n := by
  filter_upwards [hd.cut_eq hs,hd.valid j,hd.flags (0,i)] with n ht hv hi' hm
  have ho : (j,i) ∈ offsets I := mem_product.mpr
    ⟨mem_Icc.mpr (by omega),mem_Icc.mpr (by omega)⟩
  apply hu n
  refine mem_image.mpr ⟨((bead S w n i,bead S w n l),(j,i)),mem_product.mpr ⟨hm,ho⟩,?_⟩
  have he : (cut S w n i l:ℤ) - Projection.Raw.first (S n).points - j = (w n).1 := by
    rw [ht,col,column_eq hv]
    have := hv.1
    omega
  simp only [center,cut,bead,Sheet.pointAt] at he ⊢
  rw [he,(point_spec (S n).regular ((S n).member _ _ hi')).2,(S n).rank_tag]
  ext <;> simp

theorem Trial.skip (hd : Trial h x L a R m q I b A p w z u g)
    (hs : (system B).Swap x j i l) (hj : j.natAbs ≤ I) (hi : i.natAbs ≤ I) :
    ∀ᶠ n in atTop, (bead (sheet h ∘ p) w n i,bead (sheet h ∘ p) w n l) ∉
      bundle P L a I b A (p n) :=
  skip_fixed (U:=bundle P L a I b A ∘ p) hd.data hd.clean hs hj hi

theorem horizontal_close (hd : RealRead x S w z u g)
    (hxy : (system B).speed x i < (system B).speed x l)
    (he : (system B).speed x i = (system B).speed x k) :
    ∀ᶠ n in atTop, let Q := bead S w n
      Angles.reach (Q i) (Q k) ≤ Angles.reach (Q i) (Q l) ∧
      Angles.reach (Q k) (Q l) ≤ 2 * Angles.reach (Q i) (Q l) ∧
      0 < (Q k).re - (Q l).re ∧ Angles.reach (Q i) (Q l) < 2*((Q k).re - (Q l).re) := by
  have hr := hd.model.regular
  have h₃ := hd.model.many
  obtain ⟨_,hu,_,_⟩ := hd.data.recover hr h₃ hxy
  obtain ⟨hc,_⟩ := hd.data.model hr h₃
  have hz := (hu.equal i k).mp he
  have ht := hc.anchored_gap hxy.ne' k i
  rw [hz,sub_self] at ht
  filter_upwards [ht.abs.eventually_lt_const (by norm_num : |(0:ℝ)| < 1/2),
    hc.order hxy] with n hn hs
  rw [abs_div,abs_of_pos (sub_pos.mpr hs),div_lt_iff₀ (sub_pos.mpr hs)] at hn
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hn
  dsimp only [Angles.reach,bead,Xcoord,Complex.sub_re] at *
  rw [abs_of_neg (sub_neg.mpr hs)]
  exact ⟨abs_le.mpr ⟨by linarith only [hs,h₁],by linarith only [hs,h₂]⟩,
    abs_le.mpr ⟨by linarith only [hs,h₂],by linarith only [hs,h₁]⟩,
    by linarith only [hs,h₁],by linarith only [hs,h₁]⟩

end Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated
