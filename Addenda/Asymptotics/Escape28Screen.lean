module

public import Addenda.Asymptotics.Escape28Grid

/-!
# The full rectangular screen for the quadratic disk

The estimate holds for arbitrary measurable sets with the cross-direction
condition. The sets need not be rational bands or separated in the horizontal
coordinate.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Real
open scoped ENNReal Classical

namespace Directions.BandGap.Escape28.Radial

open Slab Trace

variable {q k : ℕ} {a s w l r D m n : ℝ} {A U V : Set Plane}

theorem index_cap (hk : 0 < k) (hl : l < r) (hm : 0 ≤ m)
    (hk' : 288*D*q ≤ k)
    (hc : angles.real (Ioc l r) ≤ D*q*m) :
    2/π*((r-l)⁻¹*(spanWidth l r r/k*(spanWidth l r l/k))) ≤ m/(4*k) := by
  have h₁ := side_pos l
  have h₂ := side_pos r
  have h₃ := sub_pos.mpr hl
  have h₄ : 0 < (k:ℝ) := by exact_mod_cast hk
  have hu : 1/π*((r-l)/(side l*side r)) ≤ D*q*m := by
    refine le_trans (b := budget/π*((r-l)/(side l*side r))) ?_ ((span_le hl).trans hc)
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num [budget]) pi_pos.le) (by positivity)
  have he : 2/π*((r-l)⁻¹*(spanWidth l r r/k*(spanWidth l r l/k))) =
      72*(1/π*((r-l)/(side l*side r)))/(k:ℝ)^2 := by
    unfold spanWidth
    field_simp
    ring
  rw [he,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu h₄.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk' hm) h₄.le]

theorem internal (ha : MeasurableSet A) (hd : A ⊆ disk a)
    (hw : 0 < w) (hk : 0 < k) (hk' : 288*D*q ≤ k)
    {o : Plane} (ho : o ∈ disk a)
    (hs : ∀ p ∈ A, (p,o) ∈ stripDirections s w)
    (hc : angles.real (Ioc (s-2*w) (s+2*w)) ≤ D*q*(plane a).real A) :
    ((plane a).real A)^2 ≤ 4*k*((plane a).prod (plane a)).real ((A ×ˢ A) ∩ stripDirections s w) := by
  obtain ⟨l,r,h₁,h₂,hl,_,hh⟩ := window hw s
  have hg (p : Plane) (hp : p ∈ A) : InGrid l r o p := inside_grid (hd hp) ho hl (hh p o (hs p hp))
  refine diagonal ha (grid_meas l r o k) hk ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_product.mpr ⟨index_mem (spanWidth_pos hl _) hk (hg _ hp).1,
      index_mem (spanWidth_pos hl _) hk (hg _ hp).2⟩
  · intro i _
    refine (grid_cap a hk hl hg i).trans (index_cap hk hl measureReal_nonneg hk' ?_)
    exact (measureReal_mono (Ioc_subset_Ioc (by linarith : s-2*w ≤ l) (by linarith : r ≤ s+2*w))).trans hc
  intro p _ y _ hi hn
  exact (strip_iff hw).mpr (crosses_mono h₁ h₂ hl (grid_cross hl hi hn))

theorem disk_cut (a : ℝ) (U : Set Plane) : (plane a).real (U ∩ disk a) = (plane a).real U := by
  apply measureReal_congr
  filter_upwards [on_disk a] with p hp
  exact and_iff_left hp

theorem balance (hq : 0 < q) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (he : (m+n)^2/q < m*n) : 0 < n ∧ m+n ≤ q*m := by
  have h₀ : 0 < (q:ℝ) := by exact_mod_cast hq
  have hp := pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) he) hm
  refine ⟨hp,le_of_mul_le_mul_right ?_ hp⟩
  linarith only [(div_lt_iff₀ h₀).mp he,mul_nonneg hm (add_nonneg hm hn)]

theorem rectangle (hu : MeasurableSet U) (hw : 0 < w) (hD : 0 < D)
    (hq : 0 < q) (hk : 0 < k) (hk' : 288*D*q ≤ k)
    (hs : U ×ˢ V ⊆ stripDirections s w)
    (hc : angles.real (Ioc (s-2*w) (s+2*w)) ≤ D*((plane a).real U+(plane a).real V)) :
    (plane a).real U*(plane a).real V ≤
      ((plane a).real U+(plane a).real V)^2/q +
      (4*k*q)*((plane a).prod (plane a)).real ((U ×ˢ U) ∩ stripDirections s w) := by
  rcases le_or_gt ((plane a).real U*(plane a).real V)
    (((plane a).real U+(plane a).real V)^2/q) with h|h
  · exact h.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) measureReal_nonneg))
  obtain ⟨hn,hh⟩ := balance hq measureReal_nonneg measureReal_nonneg h
  have hn' : 0 < (plane a).real (V ∩ disk a) := by rwa [disk_cut]
  have hv : (V ∩ disk a).Nonempty := by
    by_contra! he
    simp [he] at hn'
  obtain ⟨o,ho,hp⟩ := hv
  have hc' : angles.real (Ioc (s-2*w) (s+2*w)) ≤ D*q*(plane a).real (U ∩ disk a) := by
    rw [disk_cut,mul_assoc]
    exact hc.trans (mul_le_mul_of_nonneg_left hh hD.le)
  have hi := internal (hu.inter (disk_meas a)) inter_subset_right hw hk hk' hp
    (fun p h => hs ⟨h.1,ho⟩) hc'
  rw [disk_cut] at hi
  have hsub : ((U ∩ disk a) ×ˢ (U ∩ disk a)) ∩ stripDirections s w ⊆ (U ×ˢ U) ∩ stripDirections s w :=
    fun _ h => ⟨⟨h.1.1.1,h.1.2.1⟩,h.2⟩
  have hi' := hi.trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity))
  have hu' : 0 ≤ (plane a).real U := measureReal_nonneg
  apply le_add_of_nonneg_of_le (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg q),
    mul_le_mul_of_nonneg_left hh hu',sq_nonneg ((plane a).real U)]

theorem screen (a : ℝ) : PlaneScreen (plane a) angles := by
  intro D hD q hq
  obtain ⟨k,hk⟩ := exists_nat_gt (288*D*q)
  have hh : 0 < k := by exact_mod_cast (show (0:ℝ) < k by exact lt_trans (by positivity) hk)
  refine ⟨4*k*q,by positivity,?_⟩
  intro s b h w X Y _ hw hx _ _ hs hc
  exact rectangle (band_measurable hx.meas) hw hD hq hh hk.le hs hc

end Directions.BandGap.Escape28.Radial
