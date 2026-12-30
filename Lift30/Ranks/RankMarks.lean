/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankFrame

/-!
# Calibration of the physical marks with the rank drift
-/

@[expose] public section
open Filter Function
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

variable {d : Diagram} {t X U : Clock} {s : Scale} {x u τ v : ℤ → ℝ}

/-- The finite horizontal marks increase across a pair just before it exchanges. -/
def Ranked (d : Diagram) (X : Clock) : Prop :=
  ∀ i k, d.rank (d.hit i k) i < d.rank (d.hit i k) k →
    ∀ᶠ n in atTop, X n i < X n k

def Opposite (x v : ℤ → ℝ) : Prop :=
  ∀ ⦃i k⦄, v k < v i → x i < x k

theorem Ranked.opposite (h : Ranked d X) (hd : d.Drifts v)
    (hx : ∀ i, Tendsto (fun n => X n i) atTop (𝓝 (x i))) (hi : Injective x) :
    Opposite x v := by
  intro i k hv
  have hne : i ≠ k := ne_of_apply_ne v hv.ne'
  have hr : d.rank (d.hit i k) i < d.rank (d.hit i k) k := by
    rcases lt_or_gt_of_ne ((d.bij (d.hit i k)).1.ne hne) with hl|hl
    · exact hl
    have hh := hd.past hl hv
    rw [d.hit_symm hne] at hh
    exact (lt_irrefl _ hh).elim
  exact lt_of_le_of_ne (le_of_tendsto_of_tendsto (hx i) (hx k)
    ((h i k hr).mono fun _ h' => h'.le)) (hi.ne hne)

theorem Opposite.injective (ho : Opposite x v) (hv : Injective v) : Injective x := by
  intro i k h
  by_contra hn
  rcases lt_or_gt_of_ne (hv.ne hn) with hl|hl
  · exact (ho hl).ne h.symm
  exact (ho hl).ne h

theorem Intercepts.mono (he : Intercepts d x u τ) (hd : d.Drifts v) (hi : Injective v)
    (ho : Opposite x v) (hr : ∀ i, d.rank 0 i = i) (ht : Monotone τ) (hz : τ 0 = 0) :
    Monotone u := by
  intro i k hik
  rcases hik.eq_or_lt with rfl|hik
  · exact le_rfl
  have hlt : d.rank 0 i < d.rank 0 k := by rw [hr,hr]; exact hik
  rw [← sub_nonpos,he]
  rcases lt_or_gt_of_ne (hi.ne hik.ne) with h|h
  · have hh := ht (hd.past hlt h).le
    rw [hz] at hh
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (ho h).le) hh
  have hh := ht (hd.future hlt h)
  rw [hz] at hh
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ho h).le) hh

theorem Diagram.Drifts.spread (hd : d.Drifts v) (hp : d.Proper) (hv : Interleaved v)
    (l : ℤ) : (∃ i k, i ≠ k ∧ d.hit i k < l) ∧ ∃ i k, i ≠ k ∧ l ≤ d.hit i k := by
  obtain ⟨a,b,hl,hm,hu⟩ := hv
  obtain ⟨x,hx,hx'⟩ := hm.exists
  obtain ⟨y,hy,hxy⟩ := (hu.and_eventually ((hp l).eventually (eventually_gt_atTop (d.rank l x)))).exists
  obtain ⟨z,hz,hxz⟩ := (hl.and_eventually ((hp l).eventually (eventually_gt_atTop (d.rank l x)))).exists
  exact ⟨⟨x,y,ne_of_apply_ne _ hxy.ne,hd.past hxy (hx'.trans hy)⟩,
    ⟨x,z,ne_of_apply_ne _ hxz.ne,hd.future hxz (hz.trans hx)⟩⟩

theorem Intercepts.nonflat (he : Intercepts d x u τ) (hd : d.Drifts v) (hi : Injective x)
    (hp : d.Proper) (hv : Interleaved v) (ht : Monotone τ)
    {h : ℤ} (hh : τ (h+1)-τ h = 1) : ∃ i k, u i ≠ u k := by
  by_contra! hf
  have hm (i k) (hik : i ≠ k) : τ (d.hit i k) = 0 := by
    have h' := he i k
    rw [hf i k,sub_self] at h'
    exact (mul_eq_zero.mp h'.symm).resolve_left (sub_ne_zero.mpr (hi.ne hik))
  obtain ⟨⟨i,k,hik,hl⟩,⟨a,b,hab,hr⟩⟩ := hd.spread hp hv (h+1)
  have h₁ := ht (show d.hit i k ≤ h by omega)
  have h₂ := ht hr
  linarith only [hh,h₁,h₂,hm i k hik,hm a b hab]

structure Physical (d : Diagram) (x u τ v : ℤ → ℝ) : Prop where
  drifts : d.Drifts v
  distinct : Injective v
  opposite : Opposite x v
  initial : ∀ i, d.rank 0 i = i
  seconds : Monotone τ
  origin : τ 0 = 0
  position : Monotone u
  crossing : Intercepts d x u τ
  nonflat : ∃ i k, u i ≠ u k

theorem physical_of_maximum (he : Realizes d t X U) (hr : Reads s t)
    (hm : Ranked d X) (hd : d.Drifts v) (hv : Injective v)
    (hx : ∀ i, Tendsto (fun n => X n i) atTop (𝓝 (x i))) (hi : Injective x)
    (hp : d.Proper) (hf : Interleaved v) (h₀ : ∀ i, d.rank 0 i = i)
    {h : ℤ} (hh : ∀ e, s.le e h) :
    ∃ τ u : ℤ → ℝ, Physical d x u τ v ∧
      ChartLimit (Frame.calibrate t X U h) t X U τ x u ∧
      u 0 = 0 ∧ τ (h+1) - τ h = 1 := by
  obtain ⟨τ,hc⟩ := hr.calibrate hh
  have ho := hm.opposite hd hx hi
  have hu := he.intercepts hx hc
  have ht := hc.mono hr
  exact ⟨τ,_,⟨hd,hv,ho,h₀,ht,hc.zero,hu.mono hd hv ho h₀ ht hc.zero,hu,
    hu.nonflat hd hi hp hf ht (hc.unit hr)⟩,he.chart hr hx hc,by simp [reference],hc.unit hr⟩

end Directions.BandGap.Lift.Rank
