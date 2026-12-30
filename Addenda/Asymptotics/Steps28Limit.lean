module

public import Addenda.Asymptotics.Steps28NoStrip
public import Lift30.Background.Rigidity.Escape28Prototype

/-!
# A simultaneous limit for a varying, possibly unbounded list of generators

Take the limit functional on all linear combinations which converge along
one ultrafilter. Extending that functional gives a single new list, even
if none of the original coordinates stays bounded. Only the integer
coefficients in each bounded observation have to stay bounded.
-/

@[expose] public section
noncomputable section

open Finset Filter

namespace Directions.BandGap.Escape28.Clock.Steps

open scoped Topology

variable {α : Type} [Fintype α] {l : ℕ → ℕ} {t : ℕ → ℝ} {r : ℝ}

def Near (g : α → ℝ) (n : ℕ) (r : ℝ) : Prop :=
  ∃ m : α → ℤ, |r-word g m| ≤ 1/((n:ℝ)+1) ∧ ∀ i, |(m i:ℝ)| ≤ |word g m|

def pairing (g v : α → ℝ) : ℝ := ∑ i, v i * g i

theorem realize (G : ℕ → α → ℝ) (F : Filter ℕ) [F.NeBot] :
    ∃ g : α → ℝ, ∀ (m : α → ℤ) (r : ℝ),
      Tendsto (fun t => word (G t) m) F (𝓝 r) → word g m = r := by
  classical
  have ha (v w : α → ℝ) (a b : ℝ)
      (h : Tendsto (fun t => pairing (G t) v) F (𝓝 a))
      (k : Tendsto (fun t => pairing (G t) w) F (𝓝 b)) :
      Tendsto (fun t => pairing (G t) (v+w)) F (𝓝 (a+b)) := by
    simpa only [pairing,Pi.add_apply,add_mul,sum_add_distrib] using h.add k
  have hm (c : ℝ) (v : α → ℝ) (a : ℝ)
      (h : Tendsto (fun t => pairing (G t) v) F (𝓝 a)) :
      Tendsto (fun t => pairing (G t) (c • v)) F (𝓝 (c • a)) := by
    simpa only [pairing,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum] using h.const_mul c
  let S : Submodule ℝ (α → ℝ) :=
    { carrier := {v | ∃ a, Tendsto (fun t => pairing (G t) v) F (𝓝 a)}
      zero_mem' := ⟨0,by simp [pairing]⟩
      add_mem' := by
        rintro v w ⟨a,h⟩ ⟨b,k⟩
        exact ⟨_,ha v w a b h k⟩
      smul_mem' := by
        rintro c v ⟨a,h⟩
        exact ⟨_,hm c v a h⟩ }
  have hs (v : S) : ∃ a, Tendsto (fun t => pairing (G t) v.val) F (𝓝 a) := v.property
  choose f hf using hs
  let L : S →ₗ[ℝ] ℝ :=
    { toFun := f
      map_add' := fun v w => tendsto_nhds_unique (hf (v+w)) (ha _ _ _ _ (hf v) (hf w))
      map_smul' := fun c v => tendsto_nhds_unique (hf (c • v)) (hm c _ _ (hf v)) }
  obtain ⟨H,hH⟩ := L.exists_extend
  refine ⟨fun i => H (Pi.single i 1),?_⟩
  intro m r hr
  let v : α → ℝ := fun i => m i
  have ht : Tendsto (fun t => pairing (G t) v) F (𝓝 r) := by
    simpa only [word,zsmul_eq_mul,pairing,v] using hr
  let w : S := ⟨v,r,ht⟩
  have hv : ∑ i, v i • (Pi.single i (1:ℝ) : α → ℝ) = v := by
    ext j
    simp [Pi.single_apply]
  calc
    _ = H (∑ i, v i • (Pi.single i (1:ℝ) : α → ℝ)) := by
      simp only [word,zsmul_eq_mul,map_sum,map_smul,smul_eq_mul,v]
    _ = H v := by rw [hv]
    _ = f w := DFunLike.congr_fun hH w
    _ = r := tendsto_nhds_unique (hf w) ht

theorem simultaneous (G : ℕ → α → ℝ) :
    ∃ g : α → ℝ, ∀ (l : ℕ → ℕ) (t : ℕ → ℝ) (r : ℝ),
      Tendsto l atTop atTop → Tendsto t atTop (𝓝 r) →
      (∀ᶠ i in atTop, Near (G i) (l i) (t i)) → Short g r := by
  classical
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨g,hg⟩ := realize G (U : Filter ℕ)
  refine ⟨g,?_⟩
  intro l t r hl ht hn
  obtain ⟨B,hB⟩ := exists_int_gt (|r|+2)
  let S : Finset (α → ℤ) := Fintype.piFinset fun _ => Icc (-B) B
  let P (m : α → ℤ) (i : ℕ) :=
    |t i-word (G i) m| ≤ 1/((l i:ℝ)+1) ∧ ∀ a, |(m a:ℝ)| ≤ |word (G i) m|
  have h : ∀ᶠ i in (U : Filter ℕ), ∃ m ∈ (S:Set (α → ℤ)), P m i := by
    apply Eventually.filter_mono hU
    filter_upwards [hn,ht.abs.eventually_le_const (lt_add_one _)] with i hi hti
    obtain ⟨m,hm,hc⟩ := hi
    refine ⟨m,Fintype.mem_piFinset.mpr ?_,hm,hc⟩
    intro a
    have h₁ : 1/((l i:ℝ)+1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      simp
    have h₂ := abs_sub_abs_le_abs_sub (word (G i) m) (t i)
    rw [abs_sub_comm] at h₂
    have hz : |(m a:ℝ)| ≤ (B:ℝ) := by linarith only [hB,hti,hm,hc a,h₁,h₂]
    exact mem_Icc.mpr (abs_le.mp (show |m a| ≤ B by exact_mod_cast hz))
  obtain ⟨m,_,hm⟩ := (Ultrafilter.eventually_exists_mem_iff S.finite_toSet).mp h
  have he : Tendsto (fun i => 1/((l i:ℝ)+1)) (U:Filter ℕ) (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hl).mono_left hU
  have hf : Tendsto (fun i => word (G i) m) (U:Filter ℕ) (𝓝 r) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using (ht.mono_left hU).sub he)
      (by simpa only [add_zero] using (ht.mono_left hU).add he)
    · filter_upwards [hm] with i hi
      linarith only [(abs_le.mp hi.1).2]
    filter_upwards [hm] with i hi
    linarith only [(abs_le.mp hi.1).1]
  exact ⟨m,hg m r hf,fun a => ge_of_tendsto hf.abs (hm.mono fun i hi => hi.2 a)⟩

end Directions.BandGap.Escape28.Clock.Steps
