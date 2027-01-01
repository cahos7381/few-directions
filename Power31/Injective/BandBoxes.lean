/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.BandDiffuse

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open _root_.Lift30.Row
variable {L : ℝ}

open _root_.Lift30
variable {ξ : ProbabilityMeasure Speed}

structure Adequate (x : State B) (L : ℝ) : Prop where
  one : 1 ≤ L
  seen : ∀ i : Fin 6, (i.val:ℤ) ∈ people x L

theorem Adequate.pos (h : Adequate x L) : 0 < L := one_pos.trans_le h.one

theorem adequate_eventually (x : State B) : ∀ᶠ m : ℕ in atTop, Adequate x m := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 1),(eventually_all_finset (univ:Finset (Fin 6))).mpr
    (fun i _ => ht.eventually (eventually_gt_atTop |velocity x (i.val:ℤ)|))]
    with n h₀ hn
  exact ⟨h₀,fun i => hn i (mem_univ _)⟩

theorem BandLaw.centers (h : BandLaw x L ξ) (ha : Adequate x L) :
    ∃ (w : Fin 6 → ℝ) (c g : ℝ), SixCenters c g w ∧
      ∀ i, w i/2 ∈ h.spatial.ξ.support := by
  let f : Fin 6 → people x L := fun i => ⟨i.val,ha.seen i⟩
  have hf : Injective f := fun _ _ he => Fin.ext (Int.ofNat_injective (congrArg Subtype.val he))
  let s := univ.image (along x L ∘ f)
  have hs : s.card = 6 := by
    unfold s
    rw [card_image_of_injective _ ((h.along_injective L).comp hf)]
    simp
  let w : Fin 6 → ℝ := s.orderEmbOfFin hs
  have hw (i) : ∃ a : people x L, w i = along x L a := by
    obtain ⟨k,_,hk⟩ := mem_image.mp (s.orderEmbOfFin_mem hs i)
    exact ⟨f k,hk.symm⟩
  obtain ⟨c,g,hc⟩ := centers_of_ordered (s.orderEmbOfFin hs).strictMono
    (show ∀ i, |w i| ≤ 1 from fun i => by
      obtain ⟨a,ha⟩ := hw i
      rw [ha]
      exact (along_lt ..).le)
  refine ⟨w,c,g,hc,fun i => ?_⟩
  obtain ⟨a,ha⟩ := hw i
  rw [ha,←marker_eq]
  exact h.root a

structure BoxPack (x : State B) (L : ℝ) where
  w : Fin 6 → ℝ
  c : ℝ
  g : ℝ
  ρ : ℝ
  M : ℝ
  centers : SixCenters c g w
  density : 0 < ρ
  threshold : 0 ≤ M
  boxes : ∀ Z t, M < |t| → |Z| ≤ 8*|t| →
    RichBoxes (along x L) (high x L) w c g ρ Z t

theorem BandLaw.boxes (h : BandLaw x L ξ) (ha : Adequate x L) : Nonempty (BoxPack x L) := by
  obtain ⟨w,c,g,hc,hw⟩ := h.centers ha
  have hL := ha.pos
  have hg := hc.scale.pos
  have hd : 0 < g^2/8192 := by positivity
  have hd' : g^2/8192 ≤ 1 := by linarith [hc.scale.square,hc.scale.small]
  have hb (i : Fin 6) : |anchorArc c (w i)| ≤ 13 :=
    NearArc.height hc.scale ⟨hc.bounded i,by rw [sub_self,abs_zero];positivity⟩
  choose r m hr hm hh using fun i =>
    h.spatial.rectangles (Trend.of_cofinite h.position_growth) (hw i) hd hd'
      (anchorArc c (w i)) (hb i)
  obtain ⟨a,_,ha'⟩ := exists_min_image univ r univ_nonempty
  obtain ⟨b,_,hb'⟩ := exists_max_image univ m univ_nonempty
  refine ⟨⟨w,c,g,r a,m b,hc,hr a,hm b,?_⟩⟩
  intro Z t ht hZ
  have hs : |t| ≤ |L*t| := by
    rw [abs_mul,abs_of_pos hL]
    exact le_mul_of_one_le_left (abs_nonneg _) ha.one
  have hZ' : |L*Z| ≤ 8*|L*t| := by
    rw [abs_mul,abs_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hZ (abs_nonneg _)
  choose F hF hbox using fun i =>
    hh i (L*Z) (L*t) (((hb' i (mem_univ i)).trans_lt ht).trans_le hs) hZ'
  have hi (i : Fin 6) (k : ℤ) (hk : k ∈ F i) : k ∈ people x L := by
    by_contra hn
    have ht := (hbox i k hk).1
    have hv : 3/4 < short x L k := marker_large hn
    linarith only [abs_le.mp ht,hv,abs_le.mp (hc.bounded i),hc.scale.square,hc.scale.small]
  refine ⟨fun i => (F i).subtype (fun k => k ∈ people x L),fun i => ⟨?_,?_⟩⟩
  · rw [card_subtype,filter_true_of_mem (hi i)]
    exact (mul_le_mul (ha' i (mem_univ i)) hs (abs_nonneg _) (hr i).le).trans (hF i)
  intro k hk
  obtain ⟨hk',hk''⟩ := hbox i k (mem_subtype.mp hk)
  constructor
  · rw [short,marker_eq] at hk'
    exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp hk'])
  have h₀ : display (high x L) Z t k = (position x k-L*Z)/(L*t) := by
    rw [display,high,div_mul_eq_div_div,sub_div _ _ L,mul_div_cancel_left₀ _ hL.ne']
  rw [h₀]
  linarith only [hd,hk'']

end Drawing
end Directions.BandGap.Lift.Rank.Wild
