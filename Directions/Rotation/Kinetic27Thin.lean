module

public import Directions.Rotation.Kinetic27Anchor

/-!
# Local diffuseness from paired windows and rectangle tests
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology


variable {ρ : Measure Plane} [IsFiniteMeasure ρ] {Λ : Measure ℝ} [IsFiniteMeasure Λ]
    {s b K l m M ε D B : ℝ} {X Y : Set ℝ} {q : ℕ}

theorem paired_estimate (ho : ObservationBound ρ Λ)
    (hs : ScreenFor ρ Λ (labelFactor K l m) q B) (hb : 0 ≤ B)
    (hl : DensityAt Λ s l) (hk : 0 < K) (hd : 0 < D) (hm : 0 < m)
    (hx : Horizon X) (hy : Horizon Y) (hg : gapAcross (2/K) X Y)
    (ht : ∀ x ∈ X, ∀ y ∈ X, |x-y| ≤ D)
    (hp : ∀ᶠ h : ℝ in 𝓝[>] 0, m ≤ bandMass ρ s b Y h ∧ bandMass ρ s b Y h ≤ M) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      bandMass ρ s b X h * m ≤ (farBound K l + M)^2/q +
        B * farBound K l * (innerBound K l * D) := by
  have hn := hp.mono (fun _ h => hm.trans_le h.1)
  have hu := hp.mono (fun _ h => (show m/2 ≤ m by linarith).trans h.1)
  filter_upwards [far_mass ho hl hk hg hn, far_internal ho hl hk hd hx hg ht hn,
    label_budget hl le_rfl hk hm hu X, hp, eventually_mem_nhdsWithin]
    with h hupper hint hbudget hw hh
  change 0 < h at hh
  have ht' := scale_screen (by positivity) hb hint
    (hs s b h (K*h) X Y hh (by positivity) hx hy ⟨2/K,by positivity,hg⟩
      (cross_band hh hk hg) hbudget)
  have hxn := bandMass_nn ρ s b X hh
  have hyn := bandMass_nn ρ s b Y hh
  refine (mul_le_mul_of_nonneg_left hw.1 hxn).trans (ht'.trans ?_)
  apply add_le_add
  · exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (add_nonneg hxn hyn) (add_le_add hupper hw.2) 2) (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hupper hb)
    (mul_pos (innerBound_pos hk l) hd).le

theorem paired_size (ho : ObservationBound ρ Λ) (hs : PlaneScreen ρ Λ)
    (hl : DensityAt Λ s l) (hk : 0 < K) (hm : 0 < m)
    (hy : Horizon Y)
    (hp : ∀ᶠ h : ℝ in 𝓝[>] 0, m ≤ bandMass ρ s b Y h ∧ bandMass ρ s b Y h ≤ M)
    (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ X, Horizon X → gapAcross (2/K) X Y →
      (∀ x ∈ X, ∀ y ∈ X, |x-y| ≤ D) → ∀ᶠ h : ℝ in 𝓝[>] 0, bandMass ρ s b X h ≤ ε := by
  let U := (farBound K l + M)^2
  have hu : 0 ≤ U := sq_nonneg _
  have hw : 0 < ε*m/2 := by positivity
  obtain ⟨q,hq⟩ := exists_nat_gt (U / (ε*m/2))
  have hq' : 0 < (q:ℝ) := (div_nonneg hu hw.le).trans_lt hq
  have h₁ : U/q < ε*m/2 := (div_lt_iff₀ hq').mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hw).mp hq)
  obtain ⟨B,hb,hb'⟩ := hs _ (labelFactor_pos hk hm l) q (by exact_mod_cast hq')
  have hf := farBound_pos hk l
  have hi := innerBound_pos hk l
  obtain ⟨t,ht₀,_,h₂⟩ := rational_small one_pos hw
    (show 0 ≤ B*farBound K l*innerBound K l by positivity)
  refine ⟨t,ht₀,fun X hx hg ht => ?_⟩
  filter_upwards [paired_estimate ho hb' hb hl hk ht₀ hm hx hy hg ht hp] with h hh
  apply le_of_mul_le_mul_right _ hm
  apply hh.trans
  unfold U at h₁
  linarith only [h₁,h₂]

/-- Near each real abscissa there are rational windows carrying arbitrarily
small upper transverse density, uniformly at all sufficiently small scales. -/
def ThinWindows (ρ : Measure Plane) (s b : ℝ) : Prop :=
  ∀ x ε : ℝ, 0 < ε → ∃ u v : ℚ, (u:ℝ) < x ∧ x < v ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, bandMass ρ s b (Ioc (u:ℝ) v) h ≤ ε

theorem paired_thin (ho : ObservationBound ρ Λ) (hs : PlaneScreen ρ Λ)
    (hl : DensityAt Λ s l) (hk : 0 < K) (hm : 0 < m)
    (hy : Horizon Y)
    (hp : ∀ᶠ h : ℝ in 𝓝[>] 0, m ≤ bandMass ρ s b Y h ∧ bandMass ρ s b Y h ≤ M)
    {x : ℝ} (hg : ∀ y ∈ Y, 4/K ≤ |x-y|) (he : 0 < ε) :
    ∃ u v : ℚ, (u:ℝ) < x ∧ x < v ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, bandMass ρ s b (Ioc (u:ℝ) v) h ≤ ε := by
  obtain ⟨D,hD,hU⟩ := paired_size ho hs hl hk hm hy hp he
  let w := min (2/K) (D/2)
  have hw : 0 < w := by dsimp [w]; positivity
  obtain ⟨u,hu,hu'⟩ := exists_rat_btwn (sub_lt_self x hw)
  obtain ⟨v,hv,hv'⟩ := exists_rat_btwn (lt_add_of_pos_right x hw)
  have ht (z : ℝ) (hz : z ∈ Ioc (u:ℝ) v) : |x-z| ≤ w := by
    rw [abs_le]; constructor <;> linarith only [hu,hv',hz.1,hz.2]
  refine ⟨u,v,hu',hv,hU _ (.inr (.inl ⟨u,v,rfl⟩)) ?_ ?_⟩
  · intro z hz y hy
    have h₁ := (ht z hz).trans (min_le_left _ _)
    have h₂ := abs_sub_le x z y
    linarith only [h₁,h₂,hg y hy,show 4/K = 2*(2/K) by ring]
  intro z hz y hy
  have h₁ := (ht z hz).trans (min_le_right _ _)
  rw [abs_sub_comm] at h₁
  linarith only [h₁,(ht y hy).trans (min_le_right _ _),abs_sub_le z x y]


theorem Twins.thin (h : Twins ρ s b) (ho : ObservationBound ρ Λ) (hs : PlaneScreen ρ Λ)
    (hl : DensityAt Λ s l) : ThinWindows ρ s b := by
  obtain ⟨u,v,m,huv,hm,ht⟩ := h
  let K := 8/((v:ℝ)-u)
  have hk : 0 < K := div_pos (by norm_num) (sub_pos.mpr huv)
  have h₁ : 2/K = ((v:ℝ)-u)/4 := by rw [show K = _ from rfl,div_div_eq_mul_div]; ring
  have h₂ : 4/K = ((v:ℝ)-u)/2 := by rw [show K = _ from rfl,div_div_eq_mul_div]; ring
  have hg : gapAcross (2/K) (Iic (u:ℝ)) (Ioi (v:ℝ)) := by
    intro x hx y hy
    rw [h₁]
    exact le_trans (by linarith only [huv,mem_Iic.mp hx,mem_Ioi.mp hy] : _ ≤ -(x-y))
      (neg_le_abs _)
  have hg' : gapAcross (2/K) (Ioi (v:ℝ)) (Iic (u:ℝ)) := by
    intro y hy x hx
    rw [abs_sub_comm]
    exact hg x hx y hy
  intro x ε he
  rcases le_total x (((u:ℝ)+v)/2) with hx|hx
  · have hY := far_mass ho hl hk hg' (ht.mono (fun _ h => hm.trans_le h.1))
    refine paired_thin ho hs hl hk hm (.inr (.inr (.inr ⟨v,rfl⟩)))
      ((ht.mono (fun _ h => h.2)).and hY) ?_ he
    intro y hy
    rw [h₂]
    exact le_trans (by linarith only [hx,mem_Ioi.mp hy] : _ ≤ -(x-y)) (neg_le_abs _)
  have hY := far_mass ho hl hk hg (ht.mono (fun _ h => hm.trans_le h.2))
  refine paired_thin ho hs hl hk hm (.inr (.inr (.inl ⟨u,rfl⟩)))
    ((ht.mono (fun _ h => h.1)).and hY) ?_ he
  intro y hy
  rw [h₂]
  exact le_trans (by linarith only [hx,mem_Iic.mp hy] : _ ≤ x-y) (le_abs_self _)

end Directions.Kinetic
