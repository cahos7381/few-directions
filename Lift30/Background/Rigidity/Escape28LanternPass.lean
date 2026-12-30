module

public import Lift30.Background.Rigidity.Escape28LanternTail

/-!
# Additive energy of the limiting velocity-intercept set

No injectivity, general position, or absence of collinear triples is
required of the real-part projection of the limit set. Close-to-vertical
pairs and the diagonal are charged to the explicitly given loss.
-/

@[expose] public section
noncomputable section

open Finset Filter
open scoped Classical Topology

namespace Directions.BandGap.Escape28.Shift

variable {P : Finset ℂ} {x y : ℂ} {p : ℕ → ℂ → ℂ} {C K : ℕ} {I : Finset ℤ}

def band (w : ℂ) := ⌊w.im/w.re⌋

def interior (I : Finset ℤ) (x y : ℂ) :=
  x.re ≠ y.re ∧ band (y-x) ∈ I

def sector (P : Finset ℂ) (i : ℤ) :=
  (slopeSet P).filter fun s => |s-(i:ℝ)| ≤ 2

def Reads (P : Finset ℂ) (m : ℤ → ℕ) (I : Finset ℤ) : Prop :=
  ∃ p : ℕ → ℂ → ℂ,
    (∀ x ∈ P, Tendsto (fun n => (p n x).re) atTop (𝓝 x.re) ∧
      Tendsto (fun n => (p n x).im) atTop (𝓝 x.im)) ∧
    (∀ᶠ n in atTop, Set.InjOn (p n) ↑P ∧ General (P.image (p n))) ∧
    ∀ i ∈ I, ∀ᶠ n in atTop, (sector (P.image (p n)) i).card ≤ m i

theorem register {i : ℤ} (hx : x ∈ P) (hy : y ∈ P) (he : x.re ≠ y.re)
    (h : |(y.im-x.im)/(y.re-x.re)-i| ≤ 2) :
    code (y-x) ∈ (sector P i).image wrap := by
  rcases lt_or_gt_of_ne he with ht|ht
  · refine mem_image.mpr ⟨slope x y,mem_filter.mpr ⟨slope_mem hx hy ht,?_⟩,slope_code ht⟩
    rwa [slope_eq ht]
  rw [code_sub_swap]
  refine mem_image.mpr ⟨slope y x,mem_filter.mpr ⟨slope_mem hy hx ht,?_⟩,slope_code ht⟩
  rw [slope_eq ht,← neg_sub y.im,← neg_sub y.re,neg_div_neg_eq]
  exact h

theorem lookup (hx : x ∈ P) (hy : y ∈ P) (hr : interior I x y)
    (h : ∀ t ∈ P, Tendsto (fun n => (p n t).re) atTop (𝓝 t.re) ∧
      Tendsto (fun n => (p n t).im) atTop (𝓝 t.im)) :
    ∀ᶠ n in atTop, code (p n y-p n x) ∈ (sector (P.image (p n)) (band (y-x))).image wrap := by
  have hu := (h y hy).2.sub (h x hx).2
  have hv := (h y hy).1.sub (h x hx).1
  have he := sub_ne_zero.mpr hr.1.symm
  have ht := ((hu.div hv he).sub_const ((band (y-x)):ℝ)).abs
  have hd : |(y.im-x.im)/(y.re-x.re)-(band (y-x):ℝ)| < 2 := by
    unfold band
    rw [Complex.sub_im,Complex.sub_re]
    let v := (y.im-x.im)/(y.re-x.re)
    change |v-(⌊v⌋:ℝ)| < 2
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le v))]
    linarith only [Int.lt_floor_add_one v]
  filter_upwards [hv.eventually_ne he,ht.eventually (gt_mem_nhds hd)] with n hn hc
  exact register (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) (sub_ne_zero.mp hn).symm hc.le

theorem Reads.sparse {m : ℤ → ℕ} (h : Reads P m I)
    (hn : energyThreshold C K ≤ P.card)
    (hw : toll C*(waste P (interior I)+P.card*tail I m K) ≤ P.card^2) :
    C*Dilations.additive P < P.card^3 := by
  obtain ⟨p,hp,hg,hc⟩ := h
  have ha : ∀ᶠ n in atTop,
      ∀ x ∈ (↑P : Set ℂ), ∀ y ∈ (↑P : Set ℂ), interior I x y →
        code (p n y-p n x) ∈ (sector (P.image (p n)) (band (y-x))).image wrap := by
    apply (eventually_all_finite P.finite_toSet).mpr
    intro x hx
    apply (eventually_all_finite P.finite_toSet).mpr
    intro y hy
    by_cases hr : interior I x y
    · exact (lookup hx hy hr hp).mono (fun _ hn _ => hn)
    exact Eventually.of_forall (fun _ hh => (hr hh).elim)
  obtain ⟨n,⟨hi,hj⟩,hk,hr⟩ := (hg.and (((eventually_all_finite I.finite_toSet).mpr hc).and ha)).exists
  let H (i : ℤ) := if i ∈ I then (sector (P.image (p n)) i).image wrap else ∅
  apply transfer (H:=H) (c:=band) hj hi _ _ hn hw
  · intro i
    unfold H
    split
    · exact card_image_le.trans (hk i (by assumption))
    simp
  intro x hx y hy hh
  exact ⟨ne_of_apply_ne _ hh.1,hh.2,by simpa only [H,ite_eq_left hh.2] using hr x hx y hy hh⟩

end Directions.BandGap.Escape28.Shift
