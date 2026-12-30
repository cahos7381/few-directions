module

public import Lift30.Flows.MeasuredCenters

/-! # Many particles near a chosen speed in every macroscopic spatial interval -/

@[expose] public section
noncomputable section
open Filter Finset Topology MeasureTheory
namespace Lift30.Row

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {v u : ℤ → ℝ} {d w : ℝ}

theorem Trend.increment_uniform {f : ℤ → ℝ} {a ε : ℝ} (hf : Trend f a)
    (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ r ∈ axis (22*m), ∀ L ≤ m,
      |f (r+L)-f r-(L:ℝ)*a| ≤ ε*m := by
  filter_upwards [hf.uniform tendsto_id 23 (half_pos hε)] with m hm
  intro r hr L hL
  have hr₁ : r ∈ axis (23*id m) := by simp only [axis,mem_Icc,id_eq] at hr ⊢;omega
  have hr₂ : r+(L:ℤ) ∈ axis (23*id m) := by simp only [axis,mem_Icc,id_eq] at hr ⊢;omega
  have h₁ := hm r hr₁
  have h₂ := hm (r+L) hr₂
  rw [Int.cast_add,Int.cast_natCast,id_eq] at h₂
  rw [id_eq] at h₁
  rw [show f (r+L)-f r-(L:ℝ)*a =
    (f (r+L)-((r:ℝ)+L)*a)-(f r-(r:ℝ)*a) by ring]
  exact (abs_sub _ _).trans (by linarith)

theorem Spatial.short_intervals (V : Spatial v Y) (hw : w ∈ V.ξ.support) (hd : 0 < d) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ m : ℕ in atTop, ∀ r ∈ axis (22*m), ∀ L ≤ m,
      d*m/16 ≤ L → ∃ F : Finset ℤ, ρ*m ≤ (F.card:ℝ) ∧
        ∀ i ∈ F, |v i-w| ≤ d ∧ ∃ s : ℕ, s < L ∧ i = r+s := by
  classical
  let g := V.bump w d
  let a := ∫ y, g y ∂(V.μ:Measure Y)
  have ha : 0 < a := V.bump_pos hw hd
  let ρ := d*a/32
  have hρ : 0 < ρ := by unfold ρ; positivity
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [(V.law.trend g).increment_uniform hρ] with m hm
  intro r hr L hL hsize
  have h := hm r hr L hL
  rw [← primitive_forward] at h
  change |(∑ s ∈ range L, g (V.mark (r+s)))-(L:ℝ)*a| ≤ ρ*m at h
  have hlower : ρ*m ≤ ∑ s ∈ range L, g (V.mark (r+s)) := by
    have hl := mul_le_mul_of_nonneg_right hsize ha.le
    have h₁ := (abs_le.mp h).1
    unfold ρ at h₁ ⊢
    linarith only [hl,h₁]
  let F := (range L).filter (fun s : ℕ => |v (r+s)-w| ≤ d)
  have heq : (∑ s ∈ F, g (V.mark (r+s))) = ∑ s ∈ range L, g (V.mark (r+s)) := by
    apply sum_subset (filter_subset _ _)
    intro s hs hno
    exact V.bump_zero hd (fun he => hno (mem_filter.mpr ⟨hs,he⟩))
  refine ⟨F.image (fun s : ℕ => r+s),?_,?_⟩
  · have hin : Function.Injective (fun s : ℕ => r+(s:ℤ)) := by
      intro i j hij
      exact Int.ofNat_injective (add_left_cancel hij)
    rw [card_image_of_injective F hin]
    have hs := sum_le_card_nsmul F (fun s : ℕ => g (V.mark (r+s))) 1
      (fun s _ => V.bump_le hd _)
    rw [heq,nsmul_eq_mul,mul_one] at hs
    exact hlower.trans hs
  · intro i hi
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    exact ⟨(mem_filter.mp hs).2,s,mem_range.mp (mem_filter.mp hs).1,rfl⟩

/-- A box may translate by a fixed multiple of its scale and the scale
may have either sign. -/
theorem Spatial.rectangles (V : Spatial v Y) (hu : Trend u 1)
    (hw : w ∈ V.ξ.support) (hd : 0 < d) (hd' : d ≤ 1) (b : ℝ) (hb : |b| ≤ 13) :
    ∃ ρ M : ℝ, 0 < ρ ∧ 0 ≤ M ∧ ∀ Z t, M < |t| → |Z| ≤ 8*|t| →
      ∃ F : Finset ℤ, ρ*|t| ≤ (F.card:ℝ) ∧
        ∀ i ∈ F, |v i-w| ≤ d ∧ |(u i-Z)/t-b| ≤ d := by
  obtain ⟨ρ,hρ,hstep⟩ := V.short_intervals hw hd
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (hstep.and (hu.uniform tendsto_id 23 (show 0 < d/8 by positivity)))
  refine ⟨ρ,max M (16/d),hρ,le_trans (Nat.cast_nonneg _) (le_max_left _ _),?_⟩
  intro Z t ht hZ
  let m := ⌈|t|⌉₊
  have hm : |t| ≤ m := Nat.le_ceil _
  have hm' : (m:ℝ) < |t|+1 := Nat.ceil_lt_add_one (abs_nonneg _)
  have ht' := (max_lt_iff.mp ht).2
  have ht₀ : 0 < |t| := lt_trans (by positivity : 0 < 16/d) ht'
  have hdt : 16 < d*|t| := by rw [mul_comm];exact (div_lt_iff₀ hd).mp ht'
  have hdm : 16 ≤ d*m := hdt.le.trans (mul_le_mul_of_nonneg_left hm hd.le)
  have hm₀ : 1 ≤ (m:ℝ) := by linarith [mul_le_of_le_one_left (Nat.cast_nonneg m) hd']
  have hMm : M ≤ m := Nat.cast_le.mp ((max_lt_iff.mp ht).1.le.trans hm)
  obtain ⟨hin,hu'⟩ := hM m hMm
  let r := ⌊Z+t*b⌋
  have hr₁ : (r:ℝ) ≤ Z+t*b := Int.floor_le _
  have hr₂ : Z+t*b < (r:ℝ)+1 := Int.lt_floor_add_one _
  have htb : |t*b| ≤ 13*|t| := by
    rw [abs_mul,mul_comm 13]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have hr : r ∈ axis (22*m) := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hZ
    obtain ⟨h₃,h₄⟩ := abs_le.mp htb
    have h₅ : -(22*(m:ℝ)) ≤ (r:ℝ) := by linarith
    have h₆ : (r:ℝ) ≤ 22*(m:ℝ) := by linarith
    exact mem_Icc.mpr ⟨by exact_mod_cast h₅,by exact_mod_cast h₆⟩
  let L := ⌊d*m/8⌋₊
  have hL : (L:ℝ) ≤ d*m/8 := Nat.floor_le (by positivity)
  have hL' : d*m/16 ≤ L := by
    have h₁ : d*m/8 < (L:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hLm : L ≤ m := Nat.cast_le.mp (show (L:ℝ) ≤ m by
    linarith [mul_le_of_le_one_left (Nat.cast_nonneg m) hd'])
  obtain ⟨F,hF,hbox⟩ := hin r hr L hLm hL'
  refine ⟨F,(mul_le_mul_of_nonneg_left hm hρ.le).trans hF,?_⟩
  intro i hi
  obtain ⟨hv,s,hs,rfl⟩ := hbox i hi
  refine ⟨hv,?_⟩
  have hi' : r+(s:ℤ) ∈ axis (23*id m) := by simp only [axis,mem_Icc,id_eq] at hr ⊢;omega
  have h := hu' _ hi'
  rw [Int.cast_add,Int.cast_natCast,mul_one,id_eq] at h
  obtain ⟨hl,hh⟩ := abs_le.mp h
  have hs' : (s:ℝ) ≤ L := Nat.cast_le.mpr hs.le
  have hbound := mul_le_mul_of_nonneg_left hm'.le hd.le
  rw [div_sub' (abs_pos.mp ht₀),abs_div,div_le_iff₀ ht₀,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) s]

end Lift30.Row
